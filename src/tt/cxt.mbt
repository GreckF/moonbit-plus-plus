///|
pub suberror ElabError {
  ElabError(Pos, String)
}

///|
/// After `let y = f(x)`, where `f` may raise, `f(x)` has a value: that of the
/// variable `y`. A call that cannot be computed yet is given a name too: a
/// program that needs its value (for an implicit argument) then uses `y`, and
/// does not call `f` again. `call` is `f(x)`, a term over the variables below `at`.
pub(all) struct KnownCall {
  lvl : Int32
  at : Int32
  call : Tm
}

///|
/// A handler around the code being checked: the effect that it handles, the
/// level of its capability (`None` for a `resume`), and whether it leaves some
/// of the operations to the handler around it.
pub(all) struct Handled {
  ty : Val
  cap : Int32?
  partial : Bool
}

///|
/// Elaboration context. Variables are either bound (`bound[l]`, the value
/// is the variable itself) or defined (by `let` or by pattern refinement,
/// the value is their definition, which only mentions bound variables).
pub(all) struct Cxt {
  env : Env
  names : Array[String]
  types : Array[Val]
  bound : Array[Bool]
  muts : Array[Bool]
  /// The variables that `let` binds to a value that is only known when the
  /// program runs (see kernel_purity.mbt).
  loose : Array[Int32]
  /// The variables that have the values of calls that may raise.
  known : Array[KnownCall]
  /// The variables that may be errors: those for the indices of the type of
  /// what a `match` with a `return` clause looks at. (Others have values.)
  maybe : Array[Int32]
  /// The variables whose values have lambdas that do what their types do not
  /// say (see pure_proofs.mbt).
  acting : Array[Int32]
  lvl : Int32
  pos : Pos
  can_raise : Bool
  /// Which errors the code may raise, if it may: the type that the function
  /// declares, or, in a `try`, any error, which is noted (see `note_error`).
  err_ty : Val?
  raised : Array[Val]?
  /// In an async function: async functions can be called.
  can_async : Bool
  ret_ty : Val?
  in_loop : Bool
  /// In a type: calls that raise and `raise e` stand for their values (see
  /// raise.mbt), since a type is not run.
  in_type : Bool
  /// In a type, in the body of a function (or in code): its value is what the
  /// function gives, so its errors have to be those that its type says.
  in_fun : Bool
  /// The effects the code may perform (see effects.mbt): the row of the
  /// enclosing function, and the effects handled by the enclosing `try`s of
  /// the same function.
  eff_row : Val
  handled : Array[Handled]
  /// The lambdas being checked are handler arms: they perform their effects
  /// where the handler is, and keep its effects.
  arm_lams : Bool
  /// In the arm of a tail-resumptive operation: no `ctl` operation.
  in_fun_arm : Bool
  /// The expression is an item of a row of effects.
  in_row : Bool
  /// The levels of the capabilities bound by `try`s (the others are
  /// parameters of functions).
  try_caps : Array[Int32]
  /// The stage of the code being checked (see staging.mbt): `code { }`
  /// raises it, `${ }` lowers it; a declaration is at stage 0.
  stage : Int32
  /// Where the stage changed: the variables from level `l` on (up to the
  /// next mark) are bound at stage `s`, for each `(l, s)`.
  stage_marks : Array[(Int32, Int32)]
  /// In `code { }`: the context where the innermost one is written (its
  /// splices that do not depend on the code are run there).
  quote_cxt : Cxt?
  /// In a splice that cannot have effects: why (a hint for the errors about
  /// effects).
  splice_note : String
}

///|
pub fn empty_cxt(pos : Pos) -> Cxt {
  {
    env: [],
    names: [],
    loose: [],
    known: [],
    maybe: [],
    acting: [],
    types: [],
    bound: [],
    muts: [],
    lvl: 0,
    pos,
    can_raise: false,
    err_ty: None,
    raised: None,
    can_async: false,
    ret_ty: None,
    in_loop: false,
    in_type: false,
    in_fun: false,
    eff_row: VData("%RowNil", []),
    handled: [],
    arm_lams: false,
    in_fun_arm: false,
    in_row: false,
    try_caps: [],
    stage: 0,
    stage_marks: [],
    quote_cxt: None,
    splice_note: "",
  }
}

///|
fn[T] push1(xs : Array[T], x : T) -> Array[T] {
  let r = xs.copy()
  r.push(x)
  r
}

///|
pub fn Cxt::bind(self : Cxt, x : String, ty : Val) -> Cxt {
  {
    ..self,
    env: push1(self.env, v_var(self.lvl)),
    names: push1(self.names, x),
    types: push1(self.types, ty),
    bound: push1(self.bound, true),
    muts: push1(self.muts, false),
    lvl: self.lvl + 1,
  }
}

///|
pub fn Cxt::bind_mut(self : Cxt, x : String, ty : Val) -> Cxt {
  let c = self.bind(x, ty)
  let muts = c.muts.copy()
  muts[c.lvl - 1] = true
  { ..c, muts, }
}

///|
/// The closures in the variables from level `l` on may give another value at
/// each call.
fn Cxt::loose_from(self : Cxt, l : Int32) -> Cxt {
  { ..self, loose: concat(self.loose, Array::makei(self.lvl - l, k => l + k)), }
}

///|
/// Bind `x`, a variable for the index `v` of a type.
fn Cxt::bind_index(self : Cxt, x : String, ty : Val, v : Val) -> Cxt {
  let c = self.bind(x, ty)
  if may_raise(v) {
    { ..c, maybe: push1(self.maybe, self.lvl), }
  } else {
    c
  }
}

///|
/// Could `v` be an error because of a variable that may be one?
fn Cxt::maybe_error(self : Cxt, v : Val) -> Bool {
  !self.maybe.is_empty() &&
  tm_uses(self.quote(v), self.lvl, l => self.maybe.contains(l))
}

///|
/// Bind `x` to a value that is only known when the program runs.
fn Cxt::bind_loose(self : Cxt, x : String, ty : Val) -> Cxt {
  { ..self.bind(x, ty), loose: push1(self.loose, self.lvl), }
}

///|
pub fn Cxt::define_local(self : Cxt, x : String, ty : Val, v : Val) -> Cxt {
  {
    ..self,
    env: push1(self.env, v),
    names: push1(self.names, x),
    types: push1(self.types, ty),
    bound: push1(self.bound, false),
    muts: push1(self.muts, false),
    lvl: self.lvl + 1,
  }
}

///|
/// `let x : ty = v`. If `v` is a call that may raise, or that cannot be computed
/// yet, or an expression with a large value or one that reads an array, `x` is
/// a variable; see `KnownCall`.
fn Cxt::define_value(self : Cxt, x : String, ty : Val, v : Val) -> Cxt {
  if may_raise(v) ||
    (
      (
        is_stuck_call(v) ||
        is_large(v, self.lvl) ||
        (v is (VPrim(_, _, ..) | VArrLit(_)) && tm_reads(self.quote(v)))
      ) &&
      !(force(ty) is (VU(_) | VProp))
    ) {
    self.bind(x, ty).know(self.lvl, v)
  } else {
    self.define_local(x, ty, v)
  }
}

///|
/// Is `v` a call (or a match) whose value depends on what is not known?
fn is_stuck_call(v : Val) -> Bool {
  match force(v) {
    v if is_unknown_value(v) => true
    VRigid(_, sp) | VGlobal(_, sp, ..) => sp.iter().any(a => a.1 == Expl)
    VPrim(n, sp, ..) if !is_cubical_prim(n) => sp.iter().any(a => a.1 == Expl)
    VMatch(_, _, _, _, ..) => true
    _ => false
  }
}

///|
/// Is `v`, under `lvl` variables, the value of an expression that would double
/// with each `let x2 = x1 * x1 + 1`?
fn is_large(v : Val, lvl : Int32) -> Bool {
  v is (VPrim(_, _, ..) | VGlobal(_, _, ..) | VCon(_, _)) &&
  type_size(v, lvl, 0) > 1000 &&
  tm_uses(quote(lvl, v), lvl, l => l < lvl)
}

///|
/// The variable `lvl` has the value of `v`.
fn Cxt::know(self : Cxt, lvl : Int32, v : Val) -> Cxt {
  let known = { lvl, at: self.lvl, call: self.quote(v), }
  { ..self, known: push1(self.known, known), }
}

///|
/// `v`, with the variables of `self.known` for the calls that have their
/// values; `None` if there are none in it. With `open`, the calls are looked for
/// in the definitions of the functions of `v` too.
fn Cxt::name_known(self : Cxt, v : Val, open~ : Bool = false) -> Val? {
  let t = if open { quote_open(self.lvl, v, 1) } else { self.quote(v) }
  if !has_named_call(t) {
    return None
  }
  let names : Array[(Tm, Tm)] = []
  let mut found = false
  letrec go = (t : Tm, d : Int32) => {
    let t = tm_map_d(t, d, go)
    let head = tm_head(t)
    for p in names {
      let other = tm_head(p.0)
      if !(head is Global(x) && other is Global(y) && x != y) &&
        !(head is Var(_) && other is Global(_)) &&
        tm_eq(t, shift_tm(p.0, d, 0)) {
        found = true
        return shift_tm(p.1, d, 0)
      }
    }
    t
  }
  // (a call may be part of another one: with and without its name)
  let calls = self.known.map(k => {
    let call = self.quote(self.eval(shift_tm(k.call, self.lvl - k.at, 0)))
    (call, self.quote(self.env[k.lvl]))
  })
  for p in calls {
    names.push((go(p.0, 0), p.1))
  }
  for k, p in calls {
    let own = names[k]
    names[k] = (Global("?"), own.1)
    let call = go(p.0, 0)
    names[k] = own
    if !tm_eq(call, own.0) {
      names.push((call, p.1))
    }
  }
  found = false
  let t = go(t, 0)
  if found {
    Some(self.eval(t))
  } else {
    None
  }
}

///|
/// What is applied in `t`.
fn tm_head(t : Tm) -> Tm {
  match t {
    App(f, _, _) => tm_head(f)
    _ => t
  }
}

///|
fn is_data(n : String) -> Bool {
  globals.get(n) is Some({ kind: GData(_), .. })
}

///|
/// Could a part of `t` be a call of `Cxt::known`?
fn has_named_call(t : Tm) -> Bool {
  tm_has(t, x => {
    match x {
      // (the arguments of `Array[A]`, and of what is not known yet, are
      // looked at)
      App(_, _, Expl) if (match tm_head(x) {
          Global(n) => is_data(n)
          Meta(_) => true
          _ => false
        }) => None
      App(_, _, Expl) | Match(_, _) => Some(true)
      Global(n) if kunknown.contains(n) => Some(true)
      _ => None
    }
  })
}

///|
/// `v`, with the calls of `self.known` for the variables that have their
/// values; `None` if there are none in it.
fn Cxt::expand_known(self : Cxt, v : Val) -> Val? {
  let t = self.quote(v)
  if !self.known
    .iter()
    .any(k => {
      self.env[k.lvl] is VRigid(l, []) &&
      l == k.lvl &&
      var_exists(t, 0, ix => ix == self.lvl - 1 - k.lvl)
    }) {
    return None
  }
  let mut env = self.env
  for k in self.known {
    // (not those that a match has given another value)
    if self.env[k.lvl] is VRigid(l, []) && l == k.lvl {
      let call = eval(env, shift_tm(k.call, self.lvl - k.at, 0))
      // (values keep the environments that they were made in)
      env = env.copy()
      env[k.lvl] = call
    }
  }
  Some(eval(env, t))
}

///|
/// `v`, or its constructor, if it is a call whose variable has one now.
fn Cxt::known_value(self : Cxt, v : Val) -> Val {
  if !self.known.is_empty() &&
    is_stuck_call(v) &&
    self.name_known(v) is Some(w) &&
    force(w) is (VCon(_, _) | VLit(_) as w) {
    w
  } else {
    v
  }
}

///|
/// `unify`, also with the names of `self.known`.
fn Cxt::unify_known(self : Cxt, a : Val, b : Val) -> Unit raise UnifyError {
  let snap = snapshot_metas()
  let err = try unify(self.ltypes(), a, b) catch {
    e => e
  } noraise {
    _ => return
  }
  if !self.known.is_empty() {
    let changes : Array[(Cxt, Val) -> Val?] = [
      (c, v) => c.name_known(v),
      Cxt::expand_known,
      (c, v) => c.name_known(v, open=true),
    ]
    for change in changes {
      restore_metas(snap)
      let (a2, b2) = (change(self, a), change(self, b))
      if a2 is None && b2 is None {
        continue
      }
      try unify(self.ltypes(), a2.unwrap_or(a), b2.unwrap_or(b)) catch {
        _ => ()
      } noraise {
        _ => return
      }
    }
  }
  raise err
}

///|
pub fn Cxt::at(self : Cxt, pos : Pos) -> Cxt {
  { ..self, pos, }
}

///|
pub fn Cxt::ltypes(self : Cxt) -> LTypes {
  self.types.map(t => Some(t))
}

///|
pub fn Cxt::eval(self : Cxt, t : Tm) -> Val {
  eval(self.env, t)
}

///|
pub fn Cxt::quote(self : Cxt, v : Val) -> Tm {
  quote(self.lvl, v)
}

///|
/// Re-evaluate a value in this context (after refinement).
pub fn Cxt::subst(self : Cxt, v : Val) -> Val {
  eval(self.env, quote(self.lvl, v))
}

///|
pub fn Cxt::lookup(self : Cxt, x : String) -> Int32? {
  for l = self.lvl - 1; l >= 0; l = l - 1 {
    if self.names[l] == x {
      return Some(l)
    }
  }
  None
}

///|
pub fn[T] Cxt::fail(self : Cxt, msg : String) -> T raise ElabError {
  raise ElabError(self.pos, msg)
}

///|
pub fn Cxt::fresh_meta(self : Cxt) -> Tm {
  InsertedMeta(new_meta(), self.bound.copy())
}

///|
pub fn Cxt::show(self : Cxt, v : Val) -> String {
  show_tm(self.names, self.quote(v))
}

///|
pub fn Cxt::unify(
  self : Cxt,
  expected : Val,
  actual : Val,
) -> Unit raise ElabError {
  // the hint about opaque functions is about the failing unification
  clear_blocked()
  // an instance that was not known when it was needed may be known now
  if !st.pending.is_empty() {
    if self.try_unify(expected, actual) {
      return
    }
    solve_pending(false) catch {
      _ => ()
    }
    clear_blocked()
  }
  self.unify_known(expected, actual) catch {
    UnifyError(why) =>
      self.fail(
        "type mismatch\n  expected: " +
        self.show(expected) +
        "\n  actual:   " +
        self.show(actual) +
        (if why == argument_may_raise { "\nhint: " + why } else { "" }) +
        self.loose_hint([expected, actual]),
      )
  }
  clear_blocked()
}

///|
/// A hint about the variables in `vs` that stand for what a program computes.
fn Cxt::loose_hint(self : Cxt, vs : Array[Val]) -> String {
  let ts = vs.map(v => self.quote(v))
  let names : Array[String] = []
  for l in self.loose {
    if self.bound[l] &&
      self.names[l] != "_" &&
      ts.iter().any(t => tm_occurs(t, self.lvl - 1 - l)) {
      names.push("`" + self.names[l] + "`")
    }
  }
  if names.is_empty() {
    ""
  } else {
    "\nhint: " +
    names.join(", ") +
    (if names.length() == 1 { " is" } else { " are" }) +
    " only known when the program runs, so types have no equation about " +
    (if names.length() == 1 { "it" } else { "them" })
  }
}

///|
pub fn Cxt::try_unify(self : Cxt, a : Val, b : Val) -> Bool {
  let snap = snapshot_metas()
  try {
    self.unify_known(a, b)
    true
  } catch {
    _ => {
      restore_metas(snap)
      false
    }
  }
}

///|
/// Define a bound variable (pattern refinement) and re-substitute the
/// context.
pub fn Cxt::define_var(self : Cxt, x : Int32, v : Val) -> Cxt {
  let env = self.env.copy()
  env[x] = v
  let lvl = self.lvl
  let env2 = env.map(e => eval(env, quote(lvl, e)))
  let bound = self.bound.copy()
  bound[x] = false
  let types = self.types.map(t => eval(env2, quote(lvl, t)))
  { ..self, env: env2, bound, types, }
}

///|
fn occurs(lvl : Int32, x : Int32, v : Val) -> Bool {
  fn sp_occ(sp : Spine) -> Bool {
    sp.iter().any(a => occurs(lvl, x, a.0))
  }

  match force_meta(v) {
    VRigid(y, sp) => y == x || sp_occ(sp)
    VFlex(_, sp)
    | VGlobal(_, sp, ..)
    | VData(_, sp)
    | VCon(_, sp)
    | VPrim(_, sp, ..) => sp_occ(sp)
    VStuck(_, _, _) as w => tm_occurs(quote(lvl, w), lvl - 1 - x)
    VArrLit(vs) => vs.iter().any(a => occurs(lvl, x, a))
    VLam(_, _, _, cl) => occurs(lvl + 1, x, inst(cl, v_var(lvl)))
    VPi(_, _, _, a, cl) =>
      occurs(lvl, x, a) || occurs(lvl + 1, x, inst(cl, v_var(lvl)))
    VMatch(env, vs, cls, sp, ..) =>
      vs.iter().any(a => occurs(lvl, x, a)) ||
      sp_occ(sp) ||
      cls
      .iter()
      .any(cl => {
        let k = lvl + pats_slots(cl.pats)
        occurs(k, x, clause_body_val(env, lvl, cl)) ||
        clause_guard_val(env, lvl, cl)
        .map(g => occurs(k, x, g))
        .unwrap_or(false)
      })
    VRaises(a, b) => occurs(lvl, x, a) || occurs(lvl, x, b)
    VU(_) | VProp | VLit(_) => false
  }
}

///|
fn con_data(c : String) -> String {
  con_info(c).map(ci => k_base(ci.data)).unwrap_or("")
}

///|
/// Are the values of the constructor `c` different from those of the other
/// constructors, and made of different things if they are different? Not for
/// proofs (they are equal, or, in cubical type theory, may be of any
/// proposition: an injective `C(P : Prop)` would be a copy of `Prop` in a
/// proposition), nor for higher inductive types, which have paths between
/// them.
fn free_con(c : String) -> Bool {
  !(con_data_info(c) is Some({ is_prop: true, .. })) && !is_hit(con_data(c))
}

///|
/// The datatype of the constructor `c` (at the levels of `c`).
fn con_data_info(c : String) -> DataInfo? {
  match con_info(c) {
    Some(ci) => data_info(ci.data)
    None => None
  }
}

///|
/// Is the variable `x` part of the value `v`, which is then not `x`: below
/// constructors only? (`x === S(pred(x))` has solutions.)
fn rigid_below(x : Int32, v : Val) -> Bool {
  match force(v) {
    VRigid(y, []) => x == y
    VCon(c, sp) if free_con(c) =>
      sp[nparams_of(c):].iter().any(a => rigid_below(x, a.0))
    _ => false
  }
}

///|
/// Does the type of a variable of `v` mention the variable `x` (or a variable
/// whose type does)? Then `x` cannot be defined to be `v`: for `y : B(x)`,
/// the type of `y` in `x := f(y)` would be `B(f(y))`.
fn Cxt::type_mentions(self : Cxt, x : Int32, v : Val) -> Bool {
  let seen : Map[Int32, Bool] = Map([])
  let todo : Array[Int32] = []
  let mut found = false
  let look = (v : Val) => {
    ignore(
      tm_uses(self.quote(self.subst(v)), self.lvl, l => {
        if l >= 0 && l < self.lvl && !seen.contains(l) {
          seen.set(l, true)
          todo.push(l)
        }
        false
      }),
    )
  }
  look(v)
  while !found && todo.pop() is Some(y) {
    look(self.types[y])
    found = seen.contains(x)
  }
  found
}

///|
pub(all) enum Refined {
  ROk(Cxt)
  RConflict
  RStuck(String)
}

///|
/// Solve equations between values by refining bound variables (dependent
/// pattern matching unification).
pub fn Cxt::refine(self : Cxt, eqs0 : Array[(Val, Val)]) -> Refined {
  let eqs = eqs0.copy()
  let mut cur = self
  // (a value may mention the call that it is the value of)
  let mut fuel = 100
  while eqs.length() > 0 {
    let (a0, b0) = eqs.remove(0)
    let a = force(cur.subst(a0))
    let b = force(cur.subst(b0))
    match (a, b) {
      (VRigid(x, []), VRigid(y, [])) if x == y => continue
      (VRigid(x, []), VRigid(y, [])) if cur.bound[x] && cur.bound[y] =>
        // (what is said of a value is not said of an error)
        cur = if cur.maybe.contains(x) == cur.maybe.contains(y) {
          if x > y {
            cur.define_var(x, b)
          } else {
            cur.define_var(y, a)
          }
        } else if cur.maybe.contains(x) {
          cur.define_var(x, b)
        } else {
          cur.define_var(y, a)
        }
      (VRigid(x, []), other) | (other, VRigid(x, [])) if cur.bound[x] =>
        if occurs(cur.lvl, x, other) {
          if other is VCon(_, _) &&
            rigid_below(x, other) &&
            !cur.maybe.contains(x) {
            return RConflict
          }
          // (proofs are equal, whatever they are)
          if !cubical() && is_proof(cur.ltypes(), other) {
            continue
          }
          return RStuck("cyclic equation")
        } else if is_raise(other) && !cur.maybe.contains(x) {
          // a variable has a value
          return RConflict
        } else if is_unknown_value(other) ||
          (!cubical() && may_raise(other) && !is_raise(other)) {
          cur = cur.know(x, other)
        } else if cur.type_mentions(x, other) {
          // the types of the variables of `other` would mention what they
          // are part of
          return RStuck(cur.show(a) + " = " + cur.show(b))
        } else {
          cur = cur.define_var(x, other)
        }
      (VCon(c1, sp1), VCon(c2, sp2)) if !(free_con(c1) && free_con(c2)) => {
        // constructors that are neither different nor injective
        if !cubical() {
          // proofs, which are equal
          continue
        }
        if cur.try_unify(a, b) {
          continue
        }
        // what proofs are made of can be compared if it is proofs too
        let ts = cur.ltypes()
        if is_hit(con_data(c1)) ||
          !same_con(c1, c2) ||
          sp1.length() != sp2.length() ||
          !sp1
          .iter()
          .zip(sp2.iter())
          .all(p => {
            let (x, y) = p
            cur.try_unify(x.0, y.0) || (is_proof(ts, x.0) && is_proof(ts, y.0))
          }) {
          return RStuck(cur.show(a) + " = " + cur.show(b))
        }
        for k = 0; k < sp1.length(); k = k + 1 {
          eqs.push((sp1[k].0, sp2[k].0))
        }
      }
      (VCon(c1, sp1), VCon(c2, sp2)) => {
        if !same_con(c1, c2) {
          return RConflict
        }
        if sp1.length() != sp2.length() {
          return RStuck("constructor arity")
        }
        for k = 0; k < sp1.length(); k = k + 1 {
          eqs.push((sp1[k].0, sp2[k].0))
        }
      }
      (VLit(l1), VLit(l2)) => if !lit_same(l1, l2) { return RConflict }
      (VLit(_), VCon(_, _)) | (VCon(_, _), VLit(_)) => return RConflict
      // an error is not a value, and errors are equal when they are the same
      // error (see raise.mbt)
      (VPrim("%raise", [(e1, _), ..], ..), VPrim("%raise", [(e2, _), ..], ..)) =>
        eqs.push((e1, e2))
      (VPrim("%raise", _, ..), VLit(_) | VCon(_, _))
      | (VLit(_) | VCon(_, _), VPrim("%raise", _, ..)) =>
        if cur.maybe_error(a) || cur.maybe_error(b) {
          return RStuck(cur.show(a) + " = " + cur.show(b))
        } else {
          return RConflict
        }
      _ =>
        if !cur.try_unify(a, b) {
          // a variable for one of the calls may have a value now
          match (cur.name_known(a), cur.name_known(b)) {
            (a2, b2) if fuel > 0 && (a2 is Some(_) || b2 is Some(_)) => {
              fuel = fuel - 1
              eqs.push((a2.unwrap_or(a), b2.unwrap_or(b)))
            }
            _ => return RStuck(cur.show(a) + " = " + cur.show(b))
          }
        }
    }
  }
  ROk(cur)
}

///|
/// The type `ty` of a term of `inner` (more variables than those of `self`)
/// that is used in `self`: it cannot mention the other variables.
fn Cxt::leave(self : Cxt, inner : Cxt, ty : Val) -> Val raise ElabError {
  let t = inner.quote(ty)
  if !var_exists(t, 0, ix => ix < inner.lvl - self.lvl) {
    return ty
  }
  let ren = Map([])
  for l in 0..<self.lvl {
    ren.set(l, l)
  }
  let p : PRen = { occ: -1, dom: self.lvl, cod: inner.lvl, ren, }
  self.eval(rename(p, ty)) catch {
    UnifyError(_) =>
      self.fail(
        "the type of this block depends on its local variables: " +
        show_tm(inner.names, t),
      )
  }
}

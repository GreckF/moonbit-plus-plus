///|
/// Which values are only known when the program runs, and which functions make
/// closures that depend on its state (doc/mbtpp/safe.md, 纯粹性): the questions
/// that the elaborator and the kernel both ask, and then the elaborator's own
/// answer, for a whole term. The kernel finds the same as it checks a term
/// (kernel_purity.mbt), and is the one that is relied on.

///|
/// May a value of the type `ty` contain a function, of a type that `fun` says
/// yes to, or something else that `data` says yes to (the name of its type)?
/// `param` is the answer for a type parameter (`type_param`), `unknown` for
/// other types that are not known, and `hides` for a type whose definition is
/// not seen.
fn type_holds(
  ty : Val,
  fun : (Val) -> Bool,
  data : (String) -> Bool,
  param~ : Bool,
  unknown~ : Bool = true,
  hides~ : (String) -> Bool = hides_closure,
) -> Bool {
  let seen : Array[Tm] = []
  // (no variable is at these levels)
  let mut lvl = 1000000
  letrec go = (ty : Val) => {
    match force(strip_raises(ty)) {
      // (a path is a function of the interval)
      VPi(_, _, _, _, _) | VData("%PathP", _) as t => fun(t)
      VData(d, sp) as t => {
        if says_nothing(d) {
          return false
        }
        if data(d) || hides(d) {
          return true
        }
        // (a type whose parameters grow)
        if seen.length() > 60 || type_size(t, lvl, 0) > 1000 {
          return unknown
        }
        // (always at the same level: the variables have the same indices)
        let key = quote(2 * type_params, t)
        if seen.iter().any(t => tm_eq(t, key)) {
          return false
        }
        seen.push(key)
        let mut dty = globals.get(d).map(g => force(g.vty))
        for a in sp {
          // (an argument that is a value, of a type of data, is not a type)
          let is_value = match dty {
            Some(VPi(_, _, _, dom, cl)) => {
              dty = Some(force(inst(cl, a.0)))
              force(dom) is VData(p, _) && !p.has_prefix("%")
            }
            _ => {
              dty = None
              false
            }
          }
          if !is_value && go(a.0) {
            return true
          }
        }
        guard data_info(d) is Some(di) else { return true }
        for c in di.cons {
          guard globals.get(c) is Some(g) else { continue }
          let mut cty = force(g.vty)
          let mut k = 0
          while cty is VPi(_, _, _, a, cl) {
            if k < di.nparams && k < sp.length() {
              cty = force(inst(cl, sp[k].0))
            } else {
              if go(a) {
                return true
              }
              lvl = lvl + 1
              cty = force(inst(cl, v_var(lvl - 1)))
            }
            k = k + 1
          }
        }
        false
      }
      // (a value that is a parameter or an index of a type is not in it)
      VU(_) | VProp | VLit(_) | VCon(_, _) => false
      VRigid(l, []) if l >= type_params => param
      // not computed: a type variable (an equation may say that it is a type of
      // functions), a `match`, a function that gives a type, ..
      _ => unknown
    }
  }
  go(ty)
}

///|
/// `n` and the size of the type `ty`, as it would be printed; no more is
/// counted when it is over 1000.
fn type_size(ty : Val, lvl : Int32, n : Int32) -> Int32 {
  if n > 1000 {
    return n
  }
  let all = (sp : Spine) => {
    sp.iter().fold(init=n + 1, (n, a) => type_size(a.0, lvl, n))
  }
  match force(ty) {
    VPi(_, _, _, a, cl) =>
      type_size(inst(cl, v_var(lvl)), lvl + 1, type_size(a, lvl, n + 1))
    VLam(_, _, _, cl) => type_size(inst(cl, v_var(lvl)), lvl + 1, n + 1)
    VRaises(a, e) => type_size(e, lvl, type_size(a, lvl, n + 1))
    VData(_, sp)
    | VCon(_, sp)
    | VRigid(_, sp)
    | VFlex(_, sp)
    | VGlobal(_, sp, ..)
    | VPrim(_, sp, ..) => all(sp)
    _ => n + 1
  }
}

///|
/// Is `d` a proposition whose proofs are all the same? With `cubical`, a value
/// depends on the proof of an equation that it is cast along.
fn says_nothing(d : String) -> Bool {
  (!cubical() || xtt()) && data_info(d) is Some({ is_prop: true, .. })
}

///|
/// Is `d` a type whose definition is not seen, and which may have closures in
/// it (apart from those in the values of its parameters)? `Error` contains any
/// type; code runs each time that it is asked to.
fn hides_closure(d : String) -> Bool {
  let d = k_base(d)
  d == "Error" ||
  d == "Code" ||
  (
    data_info(d) is Some({ builtin: true, .. }) &&
    is_foreign(d) &&
    !(foreign.get(d) is Some({ contents: { closures: false, .. }, .. }))
  )
}

///|
/// The levels of the variables for the type parameters of a definition, whose
/// values are looked at where it is used (`type_param`).
let type_params : Int32 = 9000000

///|
/// A variable for the parameter `k` of a definition, of the type `ty`: if it is
/// a type or a row, what is said of the definition leaves out the values of
/// this type.
fn type_param(ty : Val, k : Int32) -> Val? {
  if force(ty) is (VU(_) | VData("%Row", _)) {
    Some(v_var(type_params + k))
  } else {
    None
  }
}

///|
/// May a value of the type `ty` contain a function whose calls give different
/// values (apart from the values of the types `type_param`)?
fn holds_closure(ty : Val) -> Bool {
  type_holds(ty, t => says_something(t, 3000000), _ => false, param=false)
}

///|
/// May a value of the type `ty` contain a function that performs operations of
/// a handler around the code that has it? Its calls may give different values,
/// also those that are made by a function whose type does not say so, as it
/// handles the effect itself (for what is performed in its own `try`). Not of
/// a type that is not known: a function that gets a value of such a type can
/// only give it to others.
fn holds_performer(ty : Val) -> Bool {
  letrec performer = (ty : Val, lvl : Int32) => {
    match force(ty) {
      VPi(_, _, _, _, cl) => performer(inst(cl, v_var(lvl)), lvl + 1)
      VRaises(r, _) as t => performs(t) || performer(r, lvl)
      _ => false
    }
  }
  !effect_ops.is_empty() &&
  reaches_name(quote(2 * type_params, ty), n => n is ("%Row" | "%Effs")) &&
  type_holds(
    ty,
    t => performer(t, 3000000),
    _ => false,
    param=false,
    unknown=false,
  )
}

///|
/// Can a function change a value of the type `d`?
fn can_write(d : String) -> Bool {
  d == "Array" ||
  (
    data_info(d) is Some(di) &&
    (
      (di.builtin && is_foreign(d)) ||
      di.fields.unwrap_or([]).any(f => foreign_muts.contains(d + "::" + f))
    )
  )
}

///|
/// Can a call of a function of the type `ty` tell something about the state
/// of the program? Not if it gives a type, a proof or `()`, and has no other
/// way: an effect, a function that it is given, or data that it can write.
fn says_something(ty : Val, lvl : Int32) -> Bool {
  match force(ty) {
    VPi(_, _, _, a, cl) =>
      type_holds(a, param=true, _ => true, d => {
        can_write(d) ||
        data_info(d) is (None | Some({ builtin: false, cons: [], .. }))
      }) ||
      says_something(inst(cl, v_var(lvl)), lvl + 1)
    VRaises(r, _) as t =>
      !(row_flat(codomain_row(t)) is ([], VData("%RowNil", _))) ||
      says_something(r, lvl)
    // (what is cast along a line of types depends on them)
    VU(_) | VProp => cubical()
    VData("Unit", _) => false
    VData(d, _) => !says_nothing(d)
    _ => true
  }
}

///|
/// May a closure come out of the calls of the function `n`: in the last
/// result, in an error, or as the argument of an operation? With `apart`, those
/// that its type parameters stand for do not count (`type_param`).
fn gives_closure(n : String, apart~ : Bool = false) -> Bool {
  guard globals.get(n) is Some(g) else { return true }
  let mut ty = force(g.vty)
  let mut lvl = 2000000
  for k in 0..<k_arity(n) {
    guard ty is VPi(_, _, _, a, cl) else { break }
    let r = force(
      inst(
        cl,
        match type_param(a, k) {
          Some(p) if apart => p
          _ => v_var(lvl)
        },
      ),
    )
    if effects_hold_closure(r) {
      return true
    }
    ty = force(strip_raises(r))
    lvl = lvl + 1
  }
  holds_closure(ty)
}

///|
/// May the errors and the arguments of the operations of a call of the type
/// `ty` contain closures?
fn effects_hold_closure(ty : Val) -> Bool {
  guard ty is VRaises(_, _) else { return false }
  let (items, rest) = row_flat(codomain_row(ty))
  !(rest is VData("%RowNil", _) || (rest is VRigid(l, []) && l >= type_params)) ||
  items
  .iter()
  .any(i => {
    match force(i) {
      VData("%Exn", [(e, _), ..]) => holds_closure(e)
      VData("%AsyncE", _) => false
      VData(eff, params) => {
        guard globals.get(eff + "::mk") is Some(g) else { return true }
        let mut handler = force(g.vty)
        for p in params {
          guard handler is VPi(_, _, _, _, cl) else { return true }
          handler = force(inst(cl, p.0))
        }
        arguments(handler)
        .iter()
        .any(op => arguments(op).iter().any(holds_closure))
      }
      _ => true
    }
  })
}

///|
/// The types of the arguments of a function of the type `ty`.
fn arguments(ty : Val) -> Array[Val] {
  let out = []
  let mut ty = force(strip_raises(ty))
  while ty is VPi(_, _, _, a, cl) {
    out.push(a)
    ty = force(strip_raises(inst(cl, v_var(2500000 + out.length()))))
  }
  out
}

///|
fn k_arity(n : String) -> Int32 {
  if !kernel_on.val {
    return run_arity(n)
  }
  match elab_globals.get(k_base(n)) {
    Some({ kind: GFunc(_, _, k) | GPrim(_, k), .. }) => k
    _ => 1
  }
}

///|
/// Is `n` an operation of an effect (or the constructor of its handlers)?
fn is_operation(n : String) -> Bool {
  n.rev_find("::") is Some(i) && is_effect(n.unsafe_substring(start=0, end=i))
}

///|
/// Are the functions among the arguments of `n` the arms of a handler? Only
/// the operations of the effect call them, so they are not closures.
fn takes_arms(n : String) -> Bool {
  n == "%handle" || (is_operation(n) && con_info(n) is Some(_))
}

///|
/// Does the row of the type `ty` of a call have effects (other than
/// errors)?
fn performs(ty : Val) -> Bool {
  match force(ty) {
    VRaises(_, _) as t => {
      let (items, rest) = row_flat(codomain_row(t))
      !(rest is VData("%RowNil", _)) ||
      items.iter().any(i => !(force(i) is VData("%Exn", _)))
    }
    _ => false
  }
}

///|
priv struct StateUse {
  /// Does it use mutable data that it did not make?
  reads : Bool
  /// The constants with closures in them that it uses: the answer depends on
  /// what is known of these (`purity_of`).
  constants : Array[String]
}

///|
/// What is known of the functions until now.
let kstate : Map[String, StateUse] = @percheck.names()

///|
/// May a call of `n` give different values? It is so if it uses arrays,
/// mutable fields, or foreign functions.
fn reads_state(n : String) -> Bool {
  let n = k_base(n)
  if kstate.get(n) is Some(use_) {
    for m in use_.constants {
      // (what is being checked now depends on them, too)
      ignore(purity_of(m))
    }
    return use_.reads
  }
  let table = if kernel_on.val { elab_globals } else { globals }
  let seen : Map[String, Bool] = Map([(n, true)])
  let todo = [n]
  let constants = []
  let mut found = false
  // (a function that is not defined yet has no body)
  let mut known = true
  while !found && todo.pop() is Some(m) {
    if mut_fields.contains(m) || foreign_muts.contains(m) {
      found = true
      break
    }
    match table.get(m) {
      Some({ kind: GPrim(p, _), .. }) =>
        found = p
          is ("%array_get"
          | "%array_length"
          | "%physical_equal"
          | "%ptr_deq"
          | "%error_to_string") ||
          (
            p.has_prefix("@mbt:") &&
            !(global_files.get(m) is Some("<prelude>")) &&
            !(foreign.get(m) is Some({ effects: { reads: false, .. }, .. }))
          )
      Some({ kind: GFunc(b, _, k), .. }) => {
        // (another constant is computed once)
        if k == 0 {
          if !gives_closure(m) {
            continue
          }
          constants.push(m)
          // a closure with its own `let mut` variable
          if purity_of(m).captures || shares_variable(m) {
            found = true
            break
          }
        }
        guard b is Some(b) else {
          known = false
          continue
        }
        let used : Map[String, Bool] = Map([])
        collect_globals(b, used)
        for k in used.keys() {
          if !seen.contains(k) {
            seen.set(k, true)
            todo.push(k)
          }
        }
      }
      _ => ()
    }
  }
  if found || known || kernel_on.val {
    kstate.set(n, { reads: found, constants, })
  }
  found
}

///|
/// Is `t` a splice `${ c }` or a `c.run()` whose code is not known? The code
/// may read arrays, so each one may give another value.
fn runs_unknown_code(c : Cxt, t : Tm) -> Bool {
  if !checks.val.purity ||
    !(flatten_app(t).0 is Global(n) && splice_arity(n) is Some(_)) {
    return false
  }
  // also a part of it: the code may have splices of unknown code
  letrec unknown = (t : Tm, k : Int32) => {
    guard flatten_app(t).0 is Global(n) && splice_arity(n) is Some(_) else {
      return tm_any(t, k, types=false, unknown)
    }
    let env = c.env.copy()
    for l in 0..<k {
      env.push(v_var(c.lvl + l))
    }
    let v = force(eval(env, t))
    // (blocked, if it has all its arguments)
    if v is VPrim(n, sp, ..) && splice_arity(n) is Some(arity) {
      return sp.length() >= arity
    }
    unknown(quote(c.lvl + k, v), k)
  }
  unknown(t, 0)
}

///|
/// What is known of an instance.
priv enum InstState {
  Known
  /// It depends on those that the definition being checked is given (its trait
  /// bounds): who uses the definition knows them.
  Own
  Unknown
}

///|
fn InstState::worse(self : InstState, other : InstState) -> InstState {
  match (self, other) {
    (Unknown, _) | (_, Unknown) => Unknown
    (Own, _) | (_, Own) => Own
    _ => Known
  }
}

///|
/// Is the instance `v` known, or a trait bound of the function being checked,
/// or that of a trait object? Its methods may read arrays, or share variables.
/// (In the elaborator, an instance still to be found is taken to be known: the
/// kernel looks again.)
fn instance_state(v : Val) -> InstState {
  // (the instances of a trait object use the one inside)
  if force_meta(v) is VGlobal(n, _, ..) && n.contains("$&") {
    return Unknown
  }
  let given = (sp : Array[(Val, Icit)]) => {
    sp
    .iter()
    .filter(a => a.1 == Inst)
    .fold(init=InstState::Known, (s, a) => s.worse(instance_state(a.0)))
  }
  match force(v) {
    // (its parameters are the first variables)
    VRigid(l, _) =>
      if kernel_on.val && is_given_instance(kcurrent.val, l) {
        Own
      } else {
        Unknown
      }
    VMatch(_, _, _, _, ..) | VStuck(_, _, _) => Unknown
    VGlobal(n, sp, ..) =>
      if n.has_suffix("::%inst") {
        Unknown
      } else {
        given(sp)
      }
    VCon(_, sp) => given(sp)
    _ => Known
  }
}

///|
/// Is the parameter `k` of the definition `n` an instance, which who uses `n`
/// gives?
fn is_given_instance(n : String, k : Int32) -> Bool {
  guard k < k_arity(n) && elab_globals.get(k_base(n)) is Some(g) else {
    return false
  }
  tm_result(g.ty, k) is Some(Pi(_, Inst, _, _, _))
}

///|
/// What is known of the instances among `args`? `value` gives their values.
fn instances_state(args : Array[(Tm, Icit)], value : (Tm) -> Val) -> InstState {
  args
  .iter()
  .filter(a => a.1 == Inst)
  .fold(init=InstState::Known, (s, a) => s.worse(instance_state(value(a.0))))
}

///|
/// `n`, applied to `args`, is a function that uses the methods of the instances
/// that it is given (`T::f`, without the argument of `f`), or a constructor that
/// has them in it: what is known of these. (Of a call, `calls_open_instance`
/// says it.)
fn kept_instances(
  n : String,
  args : Array[(Tm, Icit)],
  value : (Tm) -> Val,
) -> InstState {
  guard args.rev_iter().take_while(a => a.1 != Expl).any(a => a.1 == Inst) ||
    (
      defined(n) is Some({ kind: GCon(_), .. }) &&
      args.iter().any(a => a.1 == Inst)
    ) else {
    return Known
  }
  if defined(n) is Some({ kind: GData(_), .. }) {
    return Known
  }
  instances_state(args, value)
}

///|
/// The definition `n`, as the elaborator knows it: the kernel has other names
/// for the instances of one with universe levels.
fn defined(n : String) -> GEntry? {
  if kernel_on.val {
    elab_globals.get(k_base(n))
  } else {
    globals.get(n)
  }
}

///|
/// Is it a call, of something that runs, that uses the methods of an unknown
/// instance? `value` gives the values of the arguments.
fn calls_open_instance(
  n : String,
  args : Array[(Tm, Icit)],
  value : (Tm) -> Val,
) -> Bool {
  let mut open = false
  let mut call = false
  for a in args {
    match a.1 {
      Inst => open = open || !(instance_state(value(a.0)) is Known)
      Expl => call = call || open
      Impl => ()
    }
  }
  // (types and constructors do not call them)
  call &&
  defined(n) is Some({ kind: GFunc(_, _, _) | GPrim(_, _), .. } as g) &&
  ({
    let mut ty = force(strip_raises(g.vty))
    let mut lvl = 2000000
    while ty is VPi(_, _, _, _, cl) {
      ty = force(strip_raises(inst(cl, v_var(lvl))))
      lvl = lvl + 1
    }
    !(ty is (VU(_) | VProp))
  })
}

// ---------------------------------------------------------------------------
// The elaborator

///|
/// The values of the terms under `d` more binders than `cxt`.
fn values_under(cxt : Cxt, d : Int32) -> (Tm) -> Val {
  let env = cxt.env.copy()
  for k in 0..<d {
    env.push(v_var(cxt.lvl + k))
  }
  t => eval(env, t)
}

///|
/// Is the value of `t` only known when it runs? What the elaborator can say
/// of it: `let x = t` does not define `x` then.
fn runs_unknown(cxt : Cxt, t : Tm) -> Bool {
  if !checks.val.purity {
    return false
  }
  let under = d => values_under(cxt, d)
  // a call of a closure whose calls may give different values, or a call
  // that gets one
  let loose_call = (h : Tm, args : Array[(Tm, Icit)], d : Int32) => {
    loose_term(cxt, h, d) ||
    args.iter().any(a => a.1 == Expl && loose_term(cxt, a.0, d))
  }
  letrec go = (t : Tm, d : Int32) => {
    match t {
      Var(ix) => ix >= d && cxt.muts[cxt.lvl - 1 - (ix - d)]
      // (nor does the kernel compute a term with variables of its own)
      LetMut(_, _, v, b) => tm_occurs(b, 0) || go(v, d) || go(b, d + 1)
      App(_, _, _) => {
        let (h, args) = flatten_app(t)
        let head = match h {
          // a call of a function that is not known (calls.mbt)
          Global("%call") if args.length() >= 3 =>
            row_may_raise(under(d)(args[0].0))
          Global(n) =>
            args.length() >= run_arity(n) &&
            (
              is_operation(n) ||
              reads_state(n) ||
              calls_open_instance(n, args, under(d)) ||
              (
                con_info(n) is None &&
                args
                .iter()
                .any(a => {
                  a.1 == Inst && methods_read(quote(cxt.lvl + d, under(d)(a.0)))
                })
              ) ||
              calls_effect(globals.get(n).map(g => g.vty), args, under(d)) ||
              makes_loose(n)
            )
          Var(ix) if ix >= d =>
            calls_effect(
              Some(cxt.types[cxt.lvl - 1 - (ix - d)]),
              args,
              under(d),
            )
          _ => false
        }
        head ||
        (!(h is Global(n) && con_info(n) is Some(_)) && loose_call(h, args, d)) ||
        (d == 0 && runs_unknown_code(cxt, t)) ||
        go(h, d) ||
        args.iter().any(a => go(a.0, d))
      }
      // (its body does not run yet)
      Lam(_, _, _, _) => false
      _ => tm_any(t, d, types=false, go)
    }
  }
  go(with_given(t, cxt.lvl), 0)
}

///|
/// Does the instance `t` have a method whose calls may give different values?
/// (Which ones a function calls is not known.)
fn methods_read(t : Tm) -> Bool {
  let used : Map[String, Bool] = Map([])
  collect_globals(t, used)
  used.keys().any(n => is_impl(n) && reads_state(n))
}

///|
/// `t`, under `lvl` binders, with the terms of its tactics (`given_terms`).
fn with_given(t : Tm, lvl : Int32) -> Tm {
  if given_terms.is_empty() {
    return t
  }
  match t {
    InsertedMeta(m, _) if given_terms.get(m) is Some((l, g)) && l == lvl =>
      with_given(g, lvl)
    _ => tm_map_d(t, lvl, with_given)
  }
}

///|
/// Does `t`, under `d` binders in `cxt`, mention a variable whose value is a
/// closure that shares a `let mut` variable or reads arrays (or is one)?
fn loose_term(cxt : Cxt, t : Tm, d : Int32) -> Bool {
  let seen : Map[Int32, Bool] = Map([])
  letrec level = (l : Int32) => {
    if l >= cxt.lvl || seen.contains(l) {
      return false
    }
    seen.set(l, true)
    if !holds_closure(cxt.types[l]) {
      return false
    }
    if cxt.loose.contains(l) ||
      cxt.muts[l] ||
      (cxt.bound[l] && holds_performer(cxt.types[l])) {
      return true
    }
    !cxt.bound[l] && stateful(cxt.quote(cxt.env[l]), 0)
  }
  // in the value of a variable
  and stateful = (t : Tm, d : Int32) => {
    match t {
      Var(ix) if ix >= d => {
        let l = cxt.lvl - 1 - (ix - d)
        l >= 0 && l < cxt.lvl && (cxt.muts[l] || level(l))
      }
      Assign(ix, _) if ix >= d => true
      Global(n) => con_info(n) is None && (reads_state(n) || makes_loose(n))
      // (a metavariable is given all the variables; it does not use them)
      App(_, _, _) if flatten_app(t).0 is (Meta(_) | InsertedMeta(_, _)) =>
        false
      _ => tm_any(t, d, types=false, stateful)
    }
  }
  letrec go = (t : Tm, d : Int32) => {
    match t {
      Var(ix) => ix >= d && level(cxt.lvl - 1 - (ix - d))
      Lam(_, _, _, _) | Global(_) => stateful(t, d)
      App(_, _, _) if flatten_app(t) is (Global(n), args) &&
        !(kept_instances(n, args, values_under(cxt, d)) is Known) => true
      _ => tm_any(t, d, types=false, go)
    }
  }
  go(t, d)
}

///|
/// The functions known to make closures that share a `let mut` variable, or
/// not to.
let ksharing : Map[String, Bool] = @percheck.names()

///|
/// Does the function `n` make closures that share a `let mut` variable, or
/// use one that gives such a closure? (For the elaborator, which does not
/// compute it then; the kernel finds it as it checks, see `Purity`.)
fn shares_variable(n : String) -> Bool {
  let seen : Map[String, Bool] = Map([(n, true)])
  let todo = [n]
  let mut found = false
  // (a function that is not defined yet may do more)
  let mut complete = true
  while !found && todo.pop() is Some(m) {
    if ksharing.get(m) is Some(b) {
      found = b
      continue
    }
    match globals.get(m) {
      Some({ kind: GFunc(Some(body), _, _), .. }) =>
        found = shares_itself(m, raw_body(m).unwrap_or(body), used => {
          if !seen.contains(used) && gives_closure(used) {
            seen.set(used, true)
            todo.push(used)
          }
        })
      Some({ kind: GFunc(None, _, _), .. }) => complete = false
      _ => ()
    }
  }
  if found {
    ksharing.set(n, true)
  } else if complete {
    for m in seen.keys() {
      ksharing.set(m, false)
    }
  }
  found
}

///|
/// Does the function `n` itself, of the body `body`, make closures that share a
/// `let mut` variable? `uses` gets the globals that it mentions.
fn shares_itself(n : String, body : Tm, uses : (String) -> Unit) -> Bool {
  let params = k_arity(n)
  // `t` is under `d` binders; `muts`: the levels of the variables, and
  // `own`: that of the first one bound in the closure around it
  letrec go = (t : Tm, d : Int32, muts : Array[Int32], own : Int32) => {
    let shared = (ix : Int32) => d - 1 - ix < own && muts.contains(d - 1 - ix)
    match t {
      Var(ix) => shared(ix)
      Assign(ix, v) => shared(ix) || go(v, d, muts, own)
      LetMut(_, _, v, b) =>
        go(v, d, muts, own) || go(b, d + 1, push1(muts, d), own)
      Lam(_, _, _, b) => go(b, d + 1, muts, if d < params { own } else { d })
      // the arms of a handler are not closures
      App(_, _, _) if flatten_app(t) is (Global(c), args) && takes_arms(c) =>
        args.iter().any(a => arm(a.0, d, muts, own))
      Global(m) => {
        uses(m)
        false
      }
      _ => tm_any(t, d, types=false, (t, d) => go(t, d, muts, own))
    }
  }
  and arm = (t : Tm, d : Int32, muts : Array[Int32], own : Int32) => {
    match t {
      Lam(_, _, _, b) => arm(b, d + 1, muts, own)
      App(App(Global("%ann"), _, _), b, _) => arm(b, d, muts, own)
      _ => go(t, d, muts, own)
    }
  }
  go(body, 0, [], 0)
}

///|
/// The constants whose values are known only when the program runs, or not.
let krun_constants : Map[String, Bool] = @percheck.names()

///|
/// Is `n` a constant whose value is only known when the program runs? (For the
/// elaborator.)
fn constant_runs(n : String) -> Bool {
  if krun_constants.get(n) is Some(b) {
    return b
  }
  guard globals.get(n) is Some({ kind: GFunc(Some(body), _, 0), .. }) else {
    return false
  }
  krun_constants.set(n, false)
  let b = runs_unknown(empty_cxt(def_pos(n)), body)
  krun_constants.set(n, b)
  b
}

///|
/// Does the function `n` give a closure whose calls may give different
/// values? (For the elaborator.)
fn makes_loose(n : String) -> Bool {
  globals.get(n) is Some({ kind: GFunc(_, _, _) | GPrim(_, _), .. }) &&
  (reads_state(n) || shares_variable(n)) &&
  gives_closure(n)
}

///|
fn run_arity(n : String) -> Int32 {
  match globals.get(n) {
    Some({ kind: GFunc(_, _, k) | GPrim(_, k), .. }) => k
    _ => 1
  }
}

///|
/// Does a function of the type `ty` perform effects when it gets `args`,
/// whose values `value` gives?
fn calls_effect(
  ty : Val?,
  args : Array[(Tm, Icit)],
  value : (Tm) -> Val,
) -> Bool {
  guard ty is Some(ty) else { return false }
  let mut ty = force(ty)
  for a in args {
    match ty {
      VPi(_, _, _, _, cl) => {
        ty = force(inst(cl, value(a.0)))
        if performs(ty) {
          return true
        }
        ty = strip_raises(ty)
      }
      _ => return false
    }
  }
  false
}

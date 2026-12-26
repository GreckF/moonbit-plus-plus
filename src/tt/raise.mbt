///|
/// Errors as values of the logic. A call that raises an error computes, during
/// type checking, to the value `raise e` (`%raise(e)`), which can be written
/// in types, compared and caught by `try`. Errors propagate as at run time
/// (call by value):
///
/// - a match on `raise e`, a call or a constructor with an argument
///   `raise e`, and `let x = raise e; ...` are `raise e`;
/// - a function body is not run before it is called: `(x) => raise e` is a
///   value;
/// - a function is only unfolded on arguments that are known not to raise:
///   with an argument that is a raising call that cannot run yet (it depends
///   on a variable), the call stays folded. Otherwise `const0(head(xs))`
///   would be `0`, but it raises when `xs` is empty.
///
/// Implicit arguments are erased, so they are not evaluated at run time and
/// do not propagate errors. Neither do the arguments of type constructors
/// (`is_type_con`).
///
/// What is said of every value of a type is not said of errors: they are
/// neither proofs nor functions (`has_value`).

///|
pub fn raise_val(e : Val) -> Val {
  v_prim("%raise", [(e, Expl)])
}

///|
pub fn is_raise(v : Val) -> Bool {
  v is VPrim("%raise", _, ..)
}

///|
/// An application that waits for an argument that may raise: `%app(f, a)`
/// is `f(a)` once `a` is known (a value or an error).
fn delayed_app(f : Val, a : Val, i : Icit) -> Val {
  v_global("%app", [(f, Expl), (a, i)])
}

///|
let raises_cache : Map[String, Bool] = @percheck.names()

///|
/// Does the result type `t` of a function have an effect that `p` says yes to,
/// whatever its effect variable is?
fn has_items(t : Tm, p : (String) -> Bool) -> Bool {
  match t {
    Raises(_, App(App(Global("%Effs"), row, _), _, _)) => tm_row_items(row, p)
    _ => false
  }
}

///|
/// Does a saturated call of the global `n` have effects? (Such a call may
/// not give a value: it may raise an error, or perform an operation whose
/// handler does not resume.)
fn global_raises(n : String) -> Bool {
  match raises_cache.get(n) {
    Some(b) => b
    None => {
      let b = match globals.get(n) {
        // (a function of another package is a primitive)
        Some({ kind: GFunc(_, _, arity) | GPrim(_, arity), ty, .. }) =>
          fn_raises(n, arity) ||
          (tm_result(ty, arity) is Some(r) && has_items(r, may_not_resume))
        _ => false
      }
      // a global without a body yet may get one: only remember defined ones
      if globals.get(n)
        is Some({ kind: GFunc(Some(_), _, _) | GPrim(_, _), .. }) {
        raises_cache.set(n, b)
      }
      b
    }
  }
}

///|
fn global_arity(n : String) -> Int32 {
  match globals.get(n) {
    Some({ kind: GFunc(_, _, arity) | GPrim(_, arity), .. }) => arity
    _ => 0
  }
}

///|
fn sp_may_raise(sp : Spine) -> Bool {
  sp.iter().any(a => a.1 != Impl && may_raise(a.0))
}

///|
/// Is `d` the type of equations of the Prelude?
fn is_equation(d : String) -> Bool {
  prelude_name(k_base(d)) is Some("Id")
}

///|
/// Could `v` be an error that is not computed yet (or an error)? Constructor
/// applications never are: a constructor applied to such an argument is a
/// `%app`.
pub fn may_raise(v : Val) -> Bool {
  // (nor do these compute without the values of their arguments)
  if v is VPrim(n, sp, ..) && is_cubical_prim(n) {
    // (a call of the function that it gives has no mark when a program runs)
    return (unfold_everything.val && made_may_raise(n, sp)) ||
      sp_may_raise(computed_args(n, sp))
  }
  // `a + b` raises what `a` and `b` do. (Forcing it would ask the same of
  // them first: twice for each `+` of a chain.)
  if v is VPrim(n, sp, ..) && computes_only(n, sp.length()) {
    return sp_may_raise(sp)
  }
  match force_meta(v) {
    VGlobal(_, sp, ..) | VPrim(_, sp, ..) | VRigid(_, sp) | VFlex(_, sp) as v =>
      head_may_raise(v) || sp_may_raise(sp)
    VMatch(env, vs, cls, sp, ..) =>
      vs.iter().any(may_raise) ||
      sp_may_raise(sp) ||
      clauses_may_raise(cls, env, 0)
    VStuck(env, t, sp) => tm_may_raise(t, env, 0) || sp_may_raise(sp)
    VArrLit(vs) => vs.iter().any(may_raise)
    _ => false
  }
}

///|
/// Could the function of the application `v` raise, when its arguments do not?
fn head_may_raise(v : Val) -> Bool {
  match v {
    VPrim("%raise", _, ..) => true
    // a call of a function that is not known (calls.mbt)
    VGlobal("%call", [(row, _), _, _, ..], ..) if row_may_raise(row) => true
    VGlobal(n, sp, ..) =>
      call_acts(n, sp) ||
      is_performed(n, sp.length()) ||
      writes(n, sp.length()) ||
      gets_writer(n, sp) ||
      // (a call of the function that `n` gives has no mark when a program runs)
      (unfold_everything.val && result_raises(n, sp))
    // code that is not known yet may raise when it is run (staging.mbt)
    VPrim(n, sp, ..) =>
      splice_may_raise(n, sp) ||
      writes(n, sp.length()) ||
      gets_writer(n, sp) ||
      (splice_arity(n) is None && call_acts(n, sp))
    _ => false
  }
}

///|
/// Do the functions asked about write arrays or `mut` fields?
let writing_globals : Map[String, Bool] = @percheck.names()

///|
/// Does the function `n`, called with `nargs` arguments, write data? It has a
/// value, but the call matters also where the value is not used:
/// `let _ = f(a); a[0]` is not `a[0]`. (A program that runs has done it. To
/// mention a constant or an instance does nothing.)
fn writes(n : String, nargs : Int32) -> Bool {
  !unfold_everything.val &&
  nargs > 0 &&
  nargs >= global_arity(n) &&
  is_writer(n)
}

///|
/// Is `n`, called with the arguments `sp`, given a function or an instance that
/// writes data (`writes`)? It may call it.
fn gets_writer(n : String, sp : Spine) -> Bool {
  calls_given(n, sp.length()) && sp.iter().any(a => a.1 != Impl && writer(a.0))
}

///|
/// Is this a call of a function, which may call its arguments?
fn calls_given(n : String, nargs : Int32) -> Bool {
  !unfold_everything.val &&
  nargs > 0 &&
  nargs >= global_arity(n) &&
  con_info(n) is None &&
  !is_type_con(n)
}

///|
/// Does `v` have a function in it that writes data when it is called?
fn writer(v : Val) -> Bool {
  match v {
    VLam(_, _, _, { body: Native(_), .. }) => false
    VLam(_, _, _, cl) => names_writer(cl.body) || captures(cl, writer)
    // (a constant, an instance, or a function without all its arguments)
    VGlobal(n, sp, ..) | VPrim(n, sp, ..) =>
      (
        (sp.is_empty() || sp.length() < global_arity(n) || is_impl(n)) &&
        is_writer(n)
      ) ||
      sp.iter().any(a => a.1 != Impl && writer(a.0))
    VCon(_, sp) => sp.iter().any(a => a.1 != Impl && writer(a.0))
    _ => false
  }
}

///|
/// Does running `n` write data?
fn is_writer(n : String) -> Bool {
  con_info(n) is None &&
  reaches_prim(n, writing_globals, (n, p) => p != "%print" && acts(n, p))
}

///|
/// Does `t` mention a function that writes data?
fn names_writer(t : Tm) -> Bool {
  tm_has(t, types=false, x => {
    match x {
      Global(n) => Some(is_writer(n))
      _ => None
    }
  })
}

///|
/// Is `n`, applied to `nargs` arguments, a primitive (or a function of another
/// package) that only computes with their values (`prim_pure`)?
fn computes_only(n : String, nargs : Int32) -> Bool {
  !unfold_everything.val &&
  !(n is "%raise") &&
  splice_arity(n) is None &&
  globals.get(n) is Some({ kind: GPrim(p, arity), .. }) &&
  arity == nargs &&
  p != "%axiom" &&
  !writes(n, nargs) &&
  !global_raises(n) &&
  !global_performs(n) &&
  !global_row_has_var(n)
}

///|
/// Could evaluating `t`, under `depth` binders of `env`, raise an error
/// (outside of the lambdas of `t`)?
fn tm_may_raise(t : Tm, env : Env, depth : Int32) -> Bool {
  let go = (x : Tm) => tm_may_raise(x, env, depth)
  let under = (x : Tm) => tm_may_raise(x, env, depth + 1)
  match t {
    // (the parameters of a datatype may be errors)
    Var(ix) if ix >= depth => may_raise(env[env.length() - 1 - (ix - depth)])
    Raise(_) => true
    Global("%raise") => true
    App(App(App(Global("%call"), row, _), f, _), a, _) =>
      tm_row_has(row, env, depth, is_operating) || go(f) || go(a)
    App(_, _, _) => {
      let (h, args) = flatten_app(t)
      if h is Global(n) && is_type_con(n) {
        return false
      }
      (h is Global(n) && args.length() >= global_arity(n) && global_raises(n)) ||
      (
        h is Global(n) &&
        (
          (
            is_performed(n, args.length()) &&
            !(args.iter().find_first(a => a.1 == Expl) is Some((cap, _)) &&
            tm_known_handler(cap, env, depth))
          ) ||
          writes(n, args.length()) ||
          (
            calls_given(n, args.length()) &&
            args.iter().any(a => a.1 != Impl && tm_writer(a.0, env, depth))
          )
        )
      ) ||
      // a splice of code that raises (staging.mbt)
      (
        h is Global(n) &&
        is_splice_prim(n) &&
        args.length() >= 2 &&
        args[0].0 is Raises(_, _)
      ) ||
      // an effect polymorphic function, whose effects are an argument
      (
        h is Global(n) &&
        global_row_param(n) is Some(k) &&
        args.length() >= global_arity(n) &&
        tm_row_has(args[k].0, env, depth, may_not_resume)
      ) ||
      (
        h is Global(n) &&
        args.length() >= global_arity(n) &&
        (
          global_performs(n) ||
          (
            global_row_param(n) is Some(k) &&
            tm_row_has(args[k].0, env, depth, is_operating)
          )
        ) &&
        !args
        .iter()
        .all(a => a.1 is (Impl | Inst) || tm_settled(a.0, env, depth))
      ) ||
      // a function that is known here
      (
        h is Var(ix) &&
        ix >= depth &&
        ix - depth < env.length() &&
        calls_acting(env[env.length() - 1 - (ix - depth)])
      ) ||
      go(h) ||
      args.iter().any(a => a.1 != Impl && go(a.0))
    }
    Let(_, _, v, b) | LetMut(_, _, v, b) =>
      go(v) ||
      under(b) ||
      // (its calls are not known to be calls of it)
      (
        v is Lam(_, _, _, _) &&
        !tm_settled_body(v, env, depth) &&
        tm_occurs(b, 0)
      )
    Match(ss, cls) => ss.iter().any(go) || clauses_may_raise(cls, env, depth)
    Try(b, cls) =>
      (go(b) && !catches_all(cls)) || clauses_may_raise(cls, env, depth)
    Assign(_, v) | Return(v) => go(v)
    While(c, b, s) => go(c) || go(b) || go(s)
    Seq(a, b) | Defer(a, b) => go(a) || go(b)
    ArrayLit(es) => es.iter().any(go)
    _ => false
  }
}

///|
/// `writer` of the value of `t`, under `depth` binders of `env`.
fn tm_writer(t : Tm, env : Env, depth : Int32) -> Bool {
  names_writer(t) ||
  var_exists(t, depth, ix => {
    ix >= 0 && ix < env.length() && writer(env[env.length() - 1 - ix])
  })
}

///|
/// Does `try { .. } catch { cls }` always have a value? (Not if it may perform
/// an operation. A program that runs has to compute it to go on.)
fn catches_all(cls : Array[Clause]) -> Bool {
  !unfold_everything.val &&
  effect_ops.is_empty() &&
  cls.iter().any(cl => cl.cond is None && cl.pats is [CPVar(_) | CPWild])
}

///|
fn clauses_may_raise(cls : Array[Clause], env : Env, depth : Int32) -> Bool {
  cls
  .iter()
  .any(cl => {
    let d = depth + pats_slots(cl.pats)
    cl.cond.map(g => tm_may_raise(g, env, d)).unwrap_or(false) ||
    tm_may_raise(cl.body, env, d)
  })
}

///|
/// Evaluate `v` as far as needed to know whether it is an error: `Some` of
/// the value (`raise e` for an error), or `None` if that is not known yet.
pub fn strict(v : Val) -> Val? {
  if !may_raise(v) {
    return Some(v)
  }
  if only_mentioned.val {
    return None
  }
  let w = force(v)
  // (an operation of a capability that is not known is a match on it)
  if w is VMatch(_, _, _, _, ..) &&
    force_meta(v) is VGlobal(n, sp, ..) &&
    is_performed(n, sp.length()) {
    return None
  }
  if is_raise(w) || !may_raise(w) {
    return Some(w)
  }
  // so it is with an array, whose elements are computed in order
  if w is VArrLit(vs) {
    return match strict_args(vs.map(x => (x, Expl))) {
      ArgsOk => Some(w)
      ArgsRaise(r) => Some(r)
      ArgsUnknown => None
    }
  }
  // if only its arguments may raise, they may be known: `add(f(1))` is a value
  // when `f(1)` is
  guard w
    is (VGlobal(_, sp, ..)
    | VPrim(_, sp, ..)
    | VRigid(_, sp)
    | VFlex(_, sp)
    | VData(_, sp)) &&
    !head_may_raise(w) else {
    return None
  }
  match
    strict_args(if w is VPrim(n, _, ..) { computed_args(n, sp) } else { sp }) {
    ArgsOk => Some(w)
    ArgsRaise(r) => Some(r)
    ArgsUnknown => None
  }
}

///|
/// Is `v` known to have a value? The rules of conversion that say what the
/// values of a type are hold only then: two proofs of a proposition are equal,
/// and `f` is `(x) => f(x)`, but `raise e` is neither the proof `p` nor the
/// function `(x) => raise e`.
fn has_value(v : Val) -> Bool {
  strict(v) is Some(w) && !is_raise(w)
}

///|
/// The same for `unify`: an equation of `v` and a value by such a rule.
fn need_value(v : Val) -> Unit raise UnifyError {
  if !has_value(v) {
    raise UnifyError("an error is not a value")
  }
}

///|
/// Is `v` known to raise an error?
fn raises(v : Val) -> Bool {
  strict(v) is Some(r) && is_raise(r)
}

///|
/// Is `n` a type constructor: a datatype, or `Path`? Its arguments are
/// mentioned and not computed: `D(raise e)` is a type, and `x === y` says that
/// both sides have the same value, or raise the same error. So it is not equal
/// to the function `(x) => D(x)`, which raises what its argument does.
fn is_type_con(n : String) -> Bool {
  match globals.get(n) {
    Some({ kind: GData(_), .. }) => true
    Some({ kind: GFunc(_, _, _), .. }) =>
      prelude_name(k_base(n)) is Some("Path")
    _ => false
  }
}

///|
/// Is `n`, applied to `nargs` arguments, a type constructor without some of
/// its explicit arguments? The elaborator makes a function of it.
fn is_partial_type(n : String, nargs : Int32) -> Bool {
  guard is_type_con(n) && globals.get(n) is Some({ ty, .. }) else {
    return false
  }
  let mut ty = ty
  for k = 0; ty is Pi(_, i, _, _, b); k = k + 1 {
    if k >= nargs && i == Expl {
      return true
    }
    ty = b
  }
  false
}

///|
priv enum ArgsRes {
  ArgsOk
  ArgsRaise(Val)
  ArgsUnknown
}

///|
/// The arguments of a call, from left to right: all known values, or the
/// first error, or an argument not known yet.
fn strict_args(sp : Spine) -> ArgsRes {
  for a in sp {
    if a.1 == Impl {
      continue
    }
    match strict(a.0) {
      Some(w) => if is_raise(w) { return ArgsRaise(w) }
      None => return ArgsUnknown
    }
  }
  ArgsOk
}

///|
/// `try body catch { cls }` on the value of `body`: `None` while it is not
/// known whether `body` raises.
fn try_val(env : Env, b : Val, cls : Array[Clause]) -> Val? {
  match strict(b) {
    Some(VPrim("%raise", [(e, _), ..], ..) as r) =>
      match match_vals_opt(env, [e], cls) {
        Some(v) => Some(v)
        // no arm applies: the error goes on
        None => if no_clause_applies([e], cls) { Some(r) } else { None }
      }
    Some(w) => Some(w)
    None => None
  }
}

///|
/// Does every clause fail on `vs` (rather than being blocked)?
fn no_clause_applies(vs : Array[Val], cls : Array[Clause]) -> Bool {
  cls
  .iter()
  .all(cl => {
    let out : Array[Val] = []
    let mut failed = false
    for k = 0; k < cl.pats.length(); k = k + 1 {
      match match_pat(cl.pats[k], vs[k], out) {
        Failed => {
          failed = true
          break
        }
        Stuck => return false
        Matched => ()
      }
    }
    failed
  })
}

///|
/// May the function that `n` gives raise, when it is applied to the other
/// arguments of `sp`?
fn result_raises(n : String, sp : Spine) -> Bool {
  let arity = global_arity(n)
  guard sp.length() > arity && globals.get(n) is Some(g) else { return false }
  let mut t = g.vty
  for k, a in sp {
    guard force(t) is VPi(_, _, _, _, cl) else { return true }
    t = inst(cl, a.0)
    if k >= arity && row_may_raise(codomain_row(t)) {
      return true
    }
  }
  false
}

///|
/// May a call of the function that the cubical primitive `n` makes raise?
fn made_may_raise(n : String, sp : Spine) -> Bool {
  guard cub_arity.get(n) is Some(arity) else { return false }
  for k in arity..<sp.length() {
    match cub_type_of(n, sp[:k + 1].to_owned()) {
      Some(t) => if row_may_raise(codomain_row(t)) { return true }
      None => return true
    }
  }
  false
}

///|
/// Does the call of the function `n` with the arguments `sp` have effects (once
/// its effect variable is known)? It gives a value if its operations are not
/// `ctl`, and it does nothing else if their handlers are known, and do nothing.
fn call_acts(n : String, sp : Spine) -> Bool {
  if sp.length() < global_arity(n) {
    return false
  }
  if global_raises(n) {
    return true
  }
  let row = call_row(n, sp)
  if row is Some(r) && row_has(r, may_not_resume) {
    return true
  }
  (global_performs(n) || (row is Some(r) && row_may_raise(r))) &&
  gets_performer(n, sp)
}

///|
/// Does the type of `n` say that its calls perform operations?
fn global_performs(n : String) -> Bool {
  !effect_ops.is_empty() &&
  globals.get(n) is Some({ kind: GFunc(_, _, arity) | GPrim(_, arity), ty, .. }) &&
  tm_result(ty, arity) is Some(r) &&
  has_items(r, is_operating)
}

///|
/// The effects of a call of the effect polymorphic function `n`.
fn call_row(n : String, sp : Spine) -> Val? {
  if !global_row_has_var(n) {
    return None
  }
  guard globals.get(n) is Some(g) else { return None }
  let mut t = g.vty
  for k in 0..<global_arity(n) {
    guard force(t) is VPi(_, _, _, _, cl) else { return None }
    t = inst(cl, sp[k].0)
  }
  Some(codomain_row(t))
}

///|
/// Does the function `n` get, among its arguments `sp`, a handler that is not
/// known, or a function whose calls may use one?
fn gets_performer(n : String, sp : Spine) -> Bool {
  guard globals.get(n) is Some(g) else { return true }
  let mut t = g.vty
  for k in 0..<global_arity(n) {
    guard force(t) is VPi(_, _, _, dom, cl) else { return true }
    let known = match force(dom) {
      VData(e, _) if is_effect(e) => known_handler(sp[k].0)
      VPi(_, _, _, _, _) as f =>
        !holds_performer(f) ||
        (!holds_performer(function_result(f)) && settled(sp[k].0))
      d => !holds_performer(d)
    }
    if !known {
      return true
    }
    t = inst(cl, sp[k].0)
  }
  false
}

///|
/// What a function of the type `ty` gives in the end.
fn function_result(ty : Val) -> Val {
  let mut ty = force(strip_raises(ty))
  let mut lvl = 2600000
  while ty is VPi(_, _, _, _, cl) {
    ty = force(strip_raises(inst(cl, v_var(lvl))))
    lvl = lvl + 1
  }
  ty
}

///|
/// Is `v` a handler whose arms are known, and do nothing but give a value?
fn known_handler(v : Val) -> Bool {
  match force_meta(v) {
    VCon(c, sp) =>
      is_operation(c) && sp.iter().all(a => a.1 == Impl || settled(a.0))
    _ => false
  }
}

///|
/// Do the calls of the function `v` do nothing but give a value?
fn settled(v : Val) -> Bool {
  match force_meta(v) {
    VLam(_, _, _, { body: Native(_), .. }) => false
    VLam(_, _, _, cl) => tm_settled_body(cl.body, cl.env, 1)
    _ => false
  }
}

///|
/// Do the calls of the known function `v` do more than give a value?
fn calls_acting(v : Val) -> Bool {
  match force_meta(v) {
    VLam(_, _, _, { body: Native(_), .. }) => false
    VLam(_, _, _, _) => !settled(v)
    VGlobal(n, _, ..) | VPrim(n, _, ..) =>
      writer(v) || global_raises(n) || global_performs(n)
    _ => false
  }
}

///|
fn tm_settled_body(t : Tm, env : Env, depth : Int32) -> Bool {
  match t {
    Lam(_, _, _, b) => tm_settled_body(b, env, depth + 1)
    _ => !tm_may_raise(t, env, depth)
  }
}

///|
/// Does the argument `t` (under `depth` binders of `env`) of a function that
/// performs operations not perform any of an unknown handler?
fn tm_settled(t : Tm, env : Env, depth : Int32) -> Bool {
  match t {
    Lam(_, _, _, _) => tm_settled_body(t, env, depth)
    Var(ix) if ix >= depth && ix - depth < env.length() => {
      let v = env[env.length() - 1 - (ix - depth)]
      settled(v) || known_handler(v)
    }
    Lit(_) => true
    _ => false
  }
}

///|
fn tm_known_handler(t : Tm, env : Env, depth : Int32) -> Bool {
  t is Var(ix) &&
  ix >= depth &&
  ix - depth < env.length() &&
  known_handler(env[env.length() - 1 - (ix - depth)])
}

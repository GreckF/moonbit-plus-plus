///|
/// Unification with pattern-unification of metavariables and definitional
/// proof irrelevance.
pub suberror UnifyError {
  UnifyError(String)
}

///|
/// Partial renaming from the context of a meta's solution (`dom` variables)
/// to the current context (`cod` variables).
priv struct PRen {
  occ : Int32
  dom : Int32
  cod : Int32
  ren : Map[Int32, Int32]
}

///|
fn lift_pren(p : PRen) -> PRen {
  let ren = p.ren.copy()
  ren.set(p.cod, p.dom)
  { occ: p.occ, dom: p.dom + 1, cod: p.cod + 1, ren, }
}

///|
fn lift_pren_n(p : PRen, k : Int32) -> PRen {
  let mut q = p
  for _ in 0..<k {
    q = lift_pren(q)
  }
  q
}

///|
/// Duplicated variables are left out of the renaming. With `prune`, so are
/// arguments that are not variables (e.g. values that a variable was refined
/// to by pattern matching): the solution may then not mention them, which is
/// correct but not most general, so it is only tried last.
fn invert(
  lvl : Int32,
  m : Int32,
  sp : Spine,
  prune : Bool,
) -> PRen raise UnifyError {
  let ren : Map[Int32, Int32] = Map([])
  let dup : Array[Int32] = []
  for k = 0; k < sp.length(); k = k + 1 {
    match force(sp[k].0) {
      VRigid(x, []) => if ren.contains(x) { dup.push(x) } else { ren.set(x, k) }
      w =>
        // (pruning a dimension would forget that the solution is only given
        // on a face)
        if !prune || is_interval_op(w) {
          raise UnifyError("meta spine is not a list of distinct variables")
        }
    }
  }
  for x in dup {
    ren.remove(x)
  }
  { occ: m, dom: sp.length(), cod: lvl, ren, }
}

///|
fn rename_sp(p : PRen, h : Tm, sp : Spine) -> Tm raise UnifyError {
  let mut t = h
  for a in sp {
    t = App(t, rename(p, a.0), a.1)
  }
  t
}

///|
fn rename(p : PRen, v : Val) -> Tm raise UnifyError {
  match force_meta(v) {
    VFlex(m, sp) =>
      if m == p.occ {
        raise UnifyError("occurs check")
      } else {
        rename_sp(p, Meta(m), sp) catch {
          e =>
            match prune_meta(p, m, sp) {
              Some(v) => rename(p, v)
              None => raise e
            }
        }
      }
    VRigid(x, sp) =>
      match p.ren.get(x) {
        Some(y) => rename_sp(p, Var(p.dom - 1 - y), sp)
        None => raise UnifyError("variable escapes its scope")
      }
    VGlobal(n, sp, ..) as w =>
      rename_sp(p, Global(n), sp) catch {
        e =>
          match unfold_any(n, sp) {
            Some(u) => {
              let u = force(u)
              if u is VGlobal(_, _, ..) {
                raise e
              }
              ignore(w)
              rename(p, u)
            }
            None => raise e
          }
      }
    VData(n, sp) | VCon(n, sp) | VPrim(n, sp, ..) => rename_sp(p, Global(n), sp)
    VLam(x, i, g, cl) =>
      Lam(x, i, g, rename(lift_pren(p), inst(cl, v_var(p.cod))))
    VPi(x, i, g, a, cl) =>
      Pi(x, i, g, rename(p, a), rename(lift_pren(p), inst(cl, v_var(p.cod))))
    VU(l) => U(l)
    VProp => PropU
    VLit(l) => Lit(l)
    VRaises(a, e) => Raises(rename(p, a), rename(p, e))
    VMatch(env, vs, cls, sp, ..) => {
      let scr = vs.map(x => rename(p, x))
      let cls2 = cls.map(cl => {
        let k = pats_slots(cl.pats)
        let p2 = lift_pren_n(p, k)
        let cond = match clause_guard_val(env, p.cod, cl) {
          Some(g) => Some(rename(p2, g))
          None => None
        }
        {
          pats: cl.pats,
          cond,
          body: rename(p2, clause_body_val(env, p.cod, cl)),
        }
      })
      rename_sp(p, Match(scr, cls2), sp)
    }
    VArrLit(vs) => ArrayLit(vs.map(x => rename(p, x)))
    VStuck(_, _, _) =>
      raise UnifyError("cannot solve a meta with an imperative term")
  }
}

///|
/// `?m sp` is part of the solution of a meta that does not have some of the
/// variables `sp`: then `?m` cannot depend on them. It is solved with a new
/// meta that does not have them, which this gives (applied to the others).
fn prune_meta(p : PRen, m : Int32, sp : Spine) -> Val? {
  let keep = sp.map(a => !(force(a.0) is VRigid(x, []) && !p.ren.contains(x)))
  if keep.all(k => k) {
    return None
  }
  let m2 = new_meta()
  metas[m2].lax = metas[m].lax
  let n = sp.length()
  let kept : Spine = []
  let mut t = Meta(m2)
  for k, a in sp {
    if keep[k] {
      t = App(t, Var(n - 1 - k), a.1)
      kept.push(a)
    }
  }
  for k = n - 1; k >= 0; k = k - 1 {
    t = Lam("x" + k.to_string(), sp[k].1, true, t)
  }
  solve_meta(m, eval([], t))
  Some(VFlex(m2, kept))
}

///|
/// Why an implicit argument is not found, for a hint.
let argument_may_raise : String = "an implicit argument is a value, but what it would be here may raise an error or change data"

///|
fn solve(
  lvl : Int32,
  m : Int32,
  sp : Spine,
  rhs : Val,
  prune~ : Bool = false,
) -> Unit raise UnifyError {
  // a lemma's implicit argument cannot be an error: its proof treats it as
  // a value (see raise.mbt)
  if !metas[m].lax && may_raise(rhs) {
    raise UnifyError(argument_may_raise)
  }
  let p = invert(lvl, m, sp, prune)
  let mut t = rename(p, rhs)
  for k = sp.length() - 1; k >= 0; k = k - 1 {
    t = Lam("x" + k.to_string(), sp[k].1, true, t)
  }
  solve_meta(m, eval([], t))
}

///|
/// Solve `?m sp = rhs`; if `sp` is not a pattern, fall back to a first-order
/// approximation (`?m a = F b a` gives `?m = F b`), which is how higher-kinded
/// arguments like `M[T] = Option[Int]` are inferred.
fn solve_fo(
  ts : LTypes,
  m : Int32,
  sp : Spine,
  rhs : Val,
) -> Unit raise UnifyError {
  let lvl = types_lvl(ts)
  solve(lvl, m, sp, rhs) catch {
    // (`?m b = f(b)`: neither `?m = f`, if `f` raises)
    e if !metas[m].lax && may_raise(rhs) => raise e
    e => {
      let (mk, sp2) : ((Spine) -> Val, Spine) = match rhs {
        VData(n, sp2) => (s => data_function(n, s, sp2), sp2)
        VCon(n, sp2) => (s => VCon(n, s), sp2)
        VRigid(x, sp2) => (s => VRigid(x, s), sp2)
        VGlobal(n, sp2, ..) => (s => v_global(n, s), sp2)
        // (a function of another package)
        VPrim(n, sp2, ..) if is_foreign(n) => (s => v_prim(n, s), sp2)
        _ => return solve(lvl, m, sp, rhs, prune=true)
      }
      for j = 1; j <= sp.length() && j <= sp2.length(); j = j + 1 {
        let snap = snapshot_metas()
        try {
          let n1 = sp.length() - j
          let n2 = sp2.length() - j
          // (a function raises what its arguments do, a type does not)
          if rhs is VData(_, _) {
            for a in sp2[n2:] {
              if a.1 == Expl {
                need_value(a.0)
              }
            }
          }
          solve(lvl, m, sp[0:n1].to_owned(), mk(sp2[0:n2].to_owned()))
          for q = 0; q < j; q = q + 1 {
            unify(ts, sp[n1 + q].0, sp2[n2 + q].0)
          }
          return
        } catch {
          _ => restore_metas(snap)
        }
      }
      // last resort: leave out the arguments that are not variables
      solve(lvl, m, sp, rhs, prune=true) catch {
        _ => raise e
      }
    }
  }
}

///|
/// The type constructor `n` applied to the first arguments of `sp`, `given`: a
/// function if some of the others are explicit (see `is_type_con`).
fn data_function(n : String, given : Spine, sp : Spine) -> Val {
  let k = given.length()
  if k < sp.length() && sp.iter().drop(k).any(a => a.1 == Expl) {
    let i = sp[k].1
    VLam("x", i, false, native(x => data_function(n, sp_push(given, x, i), sp)))
  } else {
    VData(n, given)
  }
}

///|
/// Types of the local variables (when known), used for proof irrelevance.
pub type LTypes = Array[Val?]

///|
/// The level of the next variable after those of `ts`: conversion inside
/// the evaluator (see `conv` in cubical.mbt) starts from a level that no
/// variable has.
fn types_lvl(ts : LTypes) -> Int32 {
  lvl_base.val + ts.length()
}

///|
let lvl_base : Ref[Int32] = @percheck.cell(0)

///|
fn types_push(ts : LTypes, t : Val?) -> LTypes {
  let r = ts.copy()
  r.push(t)
  r
}

///|
fn unify_sp(ts : LTypes, sp1 : Spine, sp2 : Spine) -> Unit raise UnifyError {
  if sp1.length() != sp2.length() {
    raise UnifyError("spine length mismatch")
  }
  for k = 0; k < sp1.length(); k = k + 1 {
    unify(ts, sp1[k].0, sp2[k].0)
  }
}

///|
pub fn unify(ts : LTypes, t : Val, u : Val) -> Unit raise UnifyError {
  let snap = snapshot_metas()
  unify_struct(ts, t, u) catch {
    e => {
      restore_metas(snap)
      if cubical() {
        // no proof irrelevance; boundary separation if set-level
        if !(xtt() && separated(ts, t, u)) {
          raise e
        }
      } else if !(is_proof(ts, t) && is_proof(ts, u)) ||
        !(has_value(t) && has_value(u)) {
        raise e
      }
    }
  }
}

///|
/// The calls of two functions that are being compared by their definitions,
/// and under how many clauses of matches.
let compared : Array[(String, String, Int32)] = @percheck.array()

///|
/// The number of clauses of matches around what is compared.
let clause_depth : Ref[Int32] = @percheck.cell(0)

///|
/// Compare something under the clauses of a match.
fn under_clause(th : () -> Unit raise UnifyError) -> Unit raise UnifyError {
  clause_depth.val = clause_depth.val + 1
  defer {
    clause_depth.val = clause_depth.val - 1
  }
  th()
}

///|
/// Compare `x`, a call of `a` that was unfolded, with `y` (that of `b`, if it
/// is one). Under the clauses of a recursive function are its calls again: two
/// different ones would be compared forever.
fn compare_bodies(
  ts : LTypes,
  a : String,
  x : Val,
  b : String,
  y : Val,
) -> Unit raise UnifyError {
  let again = compared
    .iter()
    .filter(p => p.0 == a && p.1 == b && p.2 < clause_depth.val)
    .count()
  if again >= 3 {
    raise UnifyError("different calls of a recursive function")
  }
  compared.push((a, b, clause_depth.val))
  defer ignore(compared.pop())
  unify_struct(ts, x, y)
}

///|
fn unify_struct(ts : LTypes, t0 : Val, u0 : Val) -> Unit raise UnifyError {
  let lvl = types_lvl(ts)
  // the same function applied to the same arguments: equal without
  // unfolding (a large `Nat` literal `int_to_nat(n)` against itself, say);
  // only when no meta is solved by it (no first-order approximation)
  match (force_meta(t0), force_meta(u0)) {
    (VGlobal(a, sp1, ..), VGlobal(b, sp2, ..)) if same_global(a, b) &&
      sp1.length() == sp2.length() => {
      let snap = snapshot_metas()
      let same = try {
        unify_sp(ts, sp1, sp2)
        metas_unchanged(snap)
      } catch {
        _ => false
      }
      if same {
        return
      }
      restore_metas(snap)
    }
    _ => ()
  }
  // a solution with folded calls stays small (those of cubical type theory
  // unfold to large terms: `Equiv::ua`, ..), and is made of what was written:
  // code that uses `let mut` or `ctl` operations is not a term of its own
  match (force_meta(t0), force_meta(u0)) {
    (VFlex(m, sp), VGlobal(_, _, ..) as g)
    | (VGlobal(_, _, ..) as g, VFlex(m, sp)) => {
      let snap = snapshot_metas()
      try {
        solve(lvl, m, sp, g)
        return
      } catch {
        _ => restore_metas(snap)
      }
    }
    _ => ()
  }
  let t = force(t0)
  let u = force(u0)
  if cubical() && unify_cubical(ts, t, u) {
    return
  }
  match (t, u) {
    (VLam(_, _, _, c1), VLam(_, _, _, c2)) =>
      unify(types_push(ts, None), inst(c1, v_var(lvl)), inst(c2, v_var(lvl)))
    (VLam(_, i, _, c1), other) | (other, VLam(_, i, _, c1)) => {
      need_value(other)
      unify(
        types_push(ts, None),
        inst(c1, v_var(lvl)),
        app_val(other, v_var(lvl), i),
      )
    }
    (VPi(_, i1, g1, a1, c1), VPi(_, i2, g2, a2, c2)) => {
      if i1 != i2 || (i1 == Expl && g1 != g2) {
        raise UnifyError("binder mismatch")
      }
      unify(ts, a1, a2)
      unify(
        types_push(ts, Some(a1)),
        inst(c1, v_var(lvl)),
        inst(c2, v_var(lvl)),
      )
    }
    (VU(l1), VU(l2)) => unify_levels(l1, l2)
    (VProp, VProp) => ()
    (VLit(a), VLit(b)) =>
      if !lit_same(a, b) {
        raise UnifyError("literal mismatch")
      }
    // the rows have the errors too (see effects.mbt)
    (VRaises(a1, _), VRaises(a2, _)) => {
      unify(ts, a1, a2)
      unify_rows(ts, codomain_row(t), codomain_row(u))
    }
    (VRigid(x, sp1), VRigid(y, sp2)) if x == y => unify_sp(ts, sp1, sp2)
    (VFlex(m, sp1), VFlex(n, sp2)) if m == n =>
      unify_sp(ts, sp1, sp2) catch {
        _ => solve(lvl, m, sp1, u)
      }
    (VFlex(m, sp), other) | (other, VFlex(m, sp)) => solve_fo(ts, m, sp, other)
    // a function without effects against one whose effects may be none
    (VRaises(a, e), other) | (other, VRaises(a, e)) if effect_of(e)
      is (false, None) => {
      unify(ts, a, other)
      unify_rows(ts, codomain_row(VRaises(a, e)), VData("%RowNil", []))
    }
    (a, b) if is_row(a) || is_row(b) => unify_rows(ts, a, b)
    (VData(a, sp1), VData(b, sp2)) | (VCon(a, sp1), VCon(b, sp2)) if same_global(
        a, b,
      ) => unify_sp(ts, sp1, sp2)
    // two splices are the same when their code is, wherever they are
    // written (staging.mbt)
    (VPrim(_, _, ..), VPrim(_, _, ..)) if spliced_code(t) is Some(c1) &&
      spliced_code(u) is Some(c2) => unify(ts, c1, c2)
    // (a match on a higher inductive type: its clauses are arguments)
    (VPrim(a, sp1, ..), VPrim(b, sp2, ..)) if a == b && case_infos.contains(a) =>
      under_clause(() => unify_sp(ts, sp1, sp2))
    // (a function of another package may have level parameters)
    (VPrim(a, sp1, ..), VPrim(b, sp2, ..)) if same_global(a, b) =>
      unify_sp(ts, sp1, sp2)
    (VArrLit(xs), VArrLit(ys)) if xs.length() == ys.length() =>
      for k = 0; k < xs.length(); k = k + 1 {
        unify(ts, xs[k], ys[k])
      }
    (VGlobal(a, sp1, ..), VGlobal(b, sp2, ..)) => {
      if k_base(a) == k_base(b) {
        let snap = snapshot_metas()
        try {
          if same_global(a, b) {
            unify_sp(ts, sp1, sp2)
            return
          }
        } catch {
          _ => restore_metas(snap)
        }
      }
      match (unfold_any(a, sp1), unfold_any(b, sp2)) {
        (Some(x), Some(y)) => compare_bodies(ts, a, x, b, y)
        (Some(x), None) => unify_struct(ts, x, u)
        (None, Some(y)) => unify_struct(ts, t, y)
        (None, None) => raise UnifyError("different functions")
      }
    }
    (VGlobal(a, sp, ..), other) | (other, VGlobal(a, sp, ..)) => {
      // (the body may be another call: a method, that of its `impl`; a
      // function that only calls itself goes on forever)
      let mut call = (a, sp)
      for _ in 0..<100 {
        match unfold_any(call.0, call.1) {
          Some(x) =>
            match force(x) {
              VGlobal(b, sp, ..) => call = (b, sp)
              x => return compare_bodies(ts, a, x, "", other)
            }
          None => break
        }
      }
      raise UnifyError("stuck function")
    }
    // `code { e }` against other code `c`: `e` against `${ c }`
    (VPrim("%quote", [(a, _), (s, _), (f, _)], ..), other)
    | (other, VPrim("%quote", [(a, _), (s, _), (f, _)], ..)) => {
      need_value(other)
      let zero = (VLit(LInt(0)), Expl)
      unify(
        ts,
        app_val(f, s, Expl),
        v_prim("%splice", [(a, Impl), (other, Expl), zero, zero]),
      )
    }
    (VMatch(env1, vs1, cls1, sp1, ..), VMatch(env2, vs2, cls2, sp2, ..)) => {
      if cls1.length() != cls2.length() || vs1.length() != vs2.length() {
        raise UnifyError("different matches")
      }
      for k = 0; k < vs1.length(); k = k + 1 {
        unify(ts, vs1[k], vs2[k])
      }
      for k = 0; k < cls1.length(); k = k + 1 {
        let n = pats_slots(cls1[k].pats)
        if !cpats_eq(cls1[k].pats, cls2[k].pats) ||
          (cls1[k].cond is Some(_)) != (cls2[k].cond is Some(_)) {
          raise UnifyError("different matches")
        }
        let mut ts2 = ts
        for _ in 0..<n {
          ts2 = types_push(ts2, None)
        }
        match
          (
            clause_guard_val(env1, lvl, cls1[k]),
            clause_guard_val(env2, lvl, cls2[k]),
          ) {
          (Some(g1), Some(g2)) => unify(ts2, g1, g2)
          _ => ()
        }
        under_clause(() => {
          unify(
            ts2,
            clause_body_val(env1, lvl, cls1[k]),
            clause_body_val(env2, lvl, cls2[k]),
          )
        })
      }
      unify_sp(ts, sp1, sp2)
    }
    _ => raise UnifyError("mismatch")
  }
}

// ---------------------------------------------------------------------------
// Types of values, for proof irrelevance

///|
fn instantiate(ty : Val, sp : Spine) -> Val? {
  let mut t = ty
  for a in sp {
    match force(t) {
      VPi(_, _, _, _, cl) => t = inst(cl, a.0)
      _ => return None
    }
  }
  Some(t)
}

///|
pub fn type_of(ts : LTypes, v : Val) -> Val? {
  match force(v) {
    VRigid(l, sp) =>
      if l >= lvl_base.val && l < types_lvl(ts) {
        match ts[l - lvl_base.val] {
          Some(ty) => instantiate(ty, sp)
          None => None
        }
      } else {
        None
      }
    VPrim(n, sp, ..) if is_cubical_prim(n) => cub_type_of(n, sp)
    VGlobal(n, sp, ..) | VData(n, sp) | VCon(n, sp) | VPrim(n, sp, ..) =>
      match globals.get(n) {
        Some(g) => instantiate(g.vty, sp)
        None => None
      }
    VLit(l) => Some(lit_type(l))
    _ => None
  }
}

///|
pub fn lit_type(l : Lit) -> Val {
  match l {
    LInt(_) => VData("Int", [])
    LStr(_) => VData("String", [])
    LChar(_) => VData("Char", [])
    LBool(_) => VData("Bool", [])
    LDouble(_) => VData("Double", [])
    LUnit => VData("Unit", [])
    LInt64(_) => VData("Int64", [])
    LUInt(_) => VData("UInt", [])
    LUInt64(_) => VData("UInt64", [])
    LByte(_) => VData("Byte", [])
    LFloat(_) => VData("Float", [])
  }
}

///|
pub fn is_prop_type(ts : LTypes, ty : Val) -> Bool {
  match force(ty) {
    VData(d, sp) =>
      match data_info(d) {
        Some(di) => di.is_prop && sp.length() >= di.nparams + di.nindices
        None => false
      }
    VPi(_, _, _, a, cl) =>
      is_prop_type(types_push(ts, Some(a)), inst(cl, v_var(types_lvl(ts))))
    VU(_) | VProp | VLit(_) | VLam(_, _, _, _) | VRaises(_, _) => false
    other =>
      match type_of(ts, other) {
        Some(s) => force(s) is VProp
        None => false
      }
  }
}

///|
pub fn is_proof(ts : LTypes, v : Val) -> Bool {
  match type_of(ts, v) {
    Some(ty) => is_prop_type(ts, ty)
    None => false
  }
}

///|
/// Are two literals the same value? Floating-point literals are compared by
/// their bits: `-0.0` and `0.0` differ (`1.0 / x` tells them apart), and a
/// NaN is itself.
pub fn lit_same(a : Lit, b : Lit) -> Bool {
  match (a, b) {
    (LDouble(x), LDouble(y)) =>
      x.reinterpret_as_int64() == y.reinterpret_as_int64()
    (LFloat(x), LFloat(y)) => x.reinterpret_as_int() == y.reinterpret_as_int()
    _ => a == b
  }
}

///|
/// The pattern `0.0` also matches `-0.0` (it is compared with `==`, as in
/// MoonBit), so what it matches is not the literal.
fn is_float(l : Lit) -> Bool {
  l is (LDouble(_) | LFloat(_))
}

///|
fn is_minus_zero(l : Lit) -> Bool {
  (l is LDouble(d) && d == 0.0 && d.reinterpret_as_int64() != 0L) ||
  (l is LFloat(f) && f == 0.0F && f.reinterpret_as_int() != 0)
}

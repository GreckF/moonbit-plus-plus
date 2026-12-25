///|
/// De Morgan cubical type theory (Cohen, Coquand, Huber, Mörtberg; as in
/// Cubical Agda), switched on by `#extension(cubical)`; see
/// doc/mbtpp/cubical.md. Everything new is a primitive applied to a spine
/// (`VPrim("%transp", [A, φ, x])`), so quotation, renaming and unification
/// of terms need no new cases; this file has the reduction rules
/// (`cub_step`), cubical_kan.mbt those of the Kan operations.
///
/// A face `φ` is an element of the interval, true when it is `i1`. What is
/// only defined on a face (`IsOne(φ) -> A`) is a function of a proof that
/// `φ = i1`; `%one` proves `i1 = i1`. The evaluator applies such functions
/// to `%one` freely: where `φ` is not known the result is stuck, and it is
/// computed again when a dimension is replaced by a constant.

///|
/// 0: off; 1: `#extension(cubical)`; 2: `#extension(set-level-cubical)`,
/// XTT (Sterling, Angiuli, Gratzer): boundary separation, regular coercion,
/// no `Glue`.
let cubical_level : Ref[Int32] = @percheck.cell(0)

///|
pub fn cubical() -> Bool {
  cubical_level.val > 0
}

///|
pub fn xtt() -> Bool {
  cubical_level.val == 2
}

///|
/// The primitives and their numbers of arguments.
/// Constant (never changed).
let cub_arity : Map[String, Int32] = {
  "%i0": 0,
  "%i1": 0,
  "%imin": 2,
  "%imax": 2,
  "%ineg": 1,
  "%one": 0,
  // line of types, endpoints, path, point
  "%papp": 5,
  // line of types, endpoints, function
  "%plam": 4,
  // `[φ => u, ..rest]`, applied to a proof that a face is true
  "%sys": 4,
  "%nil": 1,
  // line of types, face where it is constant, element
  "%transp": 3,
  // type, face, tube, base
  "%hcomp": 4,
  // line of types, face, tube, base
  "%comp": 4,
  // the constructor added to indexed types: line of types (only the indices
  // vary), face where it is constant, element
  "%transpX": 3,
  // the transport of the parameters of an indexed type: line of types (the
  // indices are transported along with the parameters), face, element
  "%transpP": 3,
  // base type, face, types, equivalences
  "%Glue": 4,
  // ... , element of the types, element of the base
  "%glue": 6,
  // ... , element of the `Glue` type
  "%unglue": 5,
  // type, face, element
  "%inS": 3,
  // type, face, partial element, element of `Sub`
  "%outS": 4,
  // constructor, argument number, element built with the constructor
  "%conarg": 3,
}

///|
/// Declare the primitives (their types are only known to the elaborator, see
/// elab_cubical.mbt).
fn register_cubical() -> Unit {
  let entry = (n : String, kind : GKind) => register(n, cubical_type(n), kind)
  // (first, as the types of the others mention them)
  for n, k in { "%I": 0, "%IsOne": 1, "%PathP": 3, "%Sub": 3 } {
    entry(
      n,
      GData({
        name: n,
        nparams: k,
        nindices: 0,
        cons: [],
        is_prop: false,
        fields: None,
        is_trait: false,
        is_error: false,
        builtin: true,
      }),
    )
  }
  for n, k in cub_arity {
    entry(n, GPrim(n, k))
  }
}

///|
pub fn is_cubical_prim(n : String) -> Bool {
  cubical_level.val > 0 && (cub_arity.contains(n) || case_infos.contains(n))
}

///|
/// A path constructor of a higher inductive type: the constructor applied to
/// all its arguments, dimensions included, is `body` where `face` is true
/// (both under the parameters and arguments).
priv struct PathCon {
  /// The arguments, parameters and dimensions (the last ones) included.
  total : Int32
  faces : Array[(Tm, Tm)]
}

///|
let path_cons : Map[String, PathCon] = @percheck.names()

///|
/// The datatypes with path constructors.
let hits : Map[String, Bool] = @percheck.names()

///|
/// Values of `d` can be compositions or `transpX`: a match on them has to
/// say what it does there (see cubical_match.mbt).
fn is_special_data(d : String) -> Bool {
  is_hit(d) || (data_info(d) is Some(di) && di.nindices > 0)
}

///|
fn is_hit(d : String) -> Bool {
  hits.contains(k_base(d))
}

///|
fn is_path_con(n : String) -> Bool {
  !path_cons.is_empty() && path_cons.contains(k_base(n))
}

///|
/// The path constructors in the kernel: their boundaries come from the types
/// that it has checked (`k_path_con`), which have all their levels.
let kpaths : Map[String, PathCon] = @percheck.kernel.map()

///|
/// The path constructor `n`.
fn path_con(n : String) -> PathCon? {
  if path_cons.is_empty() {
    return None
  }
  if kernel_on.val {
    if kpaths.get(n) is Some(pc) {
      return Some(pc)
    }
    if kinstances.get(n) is Some((b, ls)) &&
      kpaths.get(b) is Some(pc) &&
      kentries.get(b) is Some(e) {
      let at = (t : Tm) => subst_levels(t, e.levels, ls)
      let pc = { ..pc, faces: pc.faces.map(f => (at(f.0), at(f.1))), }
      kpaths.set(n, pc)
      return Some(pc)
    }
  }
  path_cons.get(n)
}

///|
/// The constructor `n` applied to `sp`, or its boundary.
fn con_val(n : String, sp : Spine) -> Val {
  if path_con(n) is Some(pc) && pc.total == sp.length() {
    let env = sp.map(a => a.0)
    for f in pc.faces {
      if is_i1(eval(env, f.0)) {
        return eval(env, f.1)
      }
    }
  }
  VCon(n, sp)
}

///|
/// Is this primitive application a value, even when a function computes to
/// it (see `is_blocked`)?
fn is_cubical_value(n : String, sp : Spine) -> Bool {
  match n {
    "%i0"
    | "%i1"
    | "%imin"
    | "%imax"
    | "%ineg"
    | "%one"
    | "%plam"
    | "%nil"
    | "%Glue"
    | "%glue"
    | "%inS"
    | "%transpX" => cub_arity.get(n) is Some(k) && sp.length() <= k
    "%sys" => sp.length() < 4
    "%hcomp" =>
      sp.length() == 4 && force(sp[0].0) is VData(d, _) && is_special_data(d)
    _ => false
  }
}

// ---------------------------------------------------------------------------
// Building values

///|
/// Does a program compute the argument `k` of the primitive `p`? The others
/// are types and ends of paths, which it does not need: `f(x)` is mentioned
/// in the ends of the path `p(f(x))`, and runs once.
pub fn runs_cubical_arg(p : String, k : Int32) -> Bool {
  match p {
    "%papp" | "%plam" | "%outS" => k >= 3
    "%glue" => k == 1 || k >= 4
    "%unglue" => k == 1 || k >= 3
    "%inS" | "%conarg" => k >= 2
    _ =>
      match case_infos.get(p) {
        // (the indices of what an eliminator looks at)
        Some(ci) => {
          let first = 1 + ci.ndeps + ci.cons.length()
          k < first || k >= first + ci.nvars
        }
        None => true
      }
  }
}

///|
/// The arguments `sp` of the primitive `n`; those that a program only mentions
/// are like implicit ones: they are not computed.
fn computed_args(n : String, sp : Spine) -> Spine {
  if unfold_everything.val && is_cubical_prim(n) {
    sp.mapi((k, a) => (a.0, if runs_cubical_arg(n, k) { a.1 } else { Impl }))
  } else {
    sp
  }
}

///|
/// Is a term evaluated that the program only mentions? Its calls do not run.
let only_mentioned : Ref[Bool] = @percheck.cell(false)

///|
/// The next argument `a` of `f`, if a program only mentions it.
fn mentioned_arg(f : Val, env : Env, a : Tm) -> Val? {
  guard unfold_everything.val &&
    !only_mentioned.val &&
    (match f {
      VPrim(p, sp, ..) =>
        is_cubical_prim(p) && !runs_cubical_arg(p, sp.length())
      // (a type)
      VData(_, _) => true
      _ => false
    }) else {
    return None
  }
  only_mentioned.val = true
  let v = eval(env, a)
  only_mentioned.val = false
  Some(v)
}

///|
fn vp(n : String, args : Array[Val]) -> Val {
  let sp : Spine = args.map(a => (a, Expl))
  cub_step(n, sp, true).unwrap_or(v_prim(n, sp))
}

///|
fn line(f : (Val) -> Val) -> Val {
  VLam("i", Expl, true, native(f))
}

///|
fn native(f : (Val) -> Val) -> Closure {
  { env: [], body: Native({ run: f, acts: false, }), }
}

///|
fn ap(f : Val, a : Val) -> Val {
  app_val(f, a, Expl)
}

///|
fn i0() -> Val {
  v_prim("%i0", [])
}

///|
fn i1() -> Val {
  v_prim("%i1", [])
}

///|
fn interval() -> Val {
  VData("%I", [])
}

///|
fn imin(a : Val, b : Val) -> Val {
  vp("%imin", [a, b])
}

///|
fn imax(a : Val, b : Val) -> Val {
  vp("%imax", [a, b])
}

///|
fn ineg(a : Val) -> Val {
  vp("%ineg", [a])
}

///|
/// A partial element where its face is true.
fn pel(u : Val) -> Val {
  ap(u, v_prim("%one", []))
}

///|
fn papp(a : Val, x : Val, y : Val, p : Val, r : Val) -> Val {
  vp("%papp", [a, x, y, p, r])
}

///|
fn plam(a : Val, x : Val, y : Val, f : (Val) -> Val) -> Val {
  v_prim("%plam", [(a, Expl), (x, Expl), (y, Expl), (line(f), Expl)])
}

///|
/// The partial element that is `u()` where `φ` is true, for each `(φ, u)`.
fn system(cls : Array[(Val, () -> Val)]) -> Val {
  let mut s = v_prim("%nil", [])
  for k = cls.length() - 1; k >= 0; k = k - 1 {
    let u = cls[k].1
    s = vp("%sys", [cls[k].0, VLam("o", Expl, true, native(_ => u())), s])
  }
  s
}

///|
fn transp_v(a : (Val) -> Val, phi : Val, x : Val) -> Val {
  vp("%transp", [line(a), phi, x])
}

///|
/// `hcomp` with the tube given on several faces.
fn hcomp_v(a : Val, tube : Array[(Val, (Val) -> Val)], base : Val) -> Val {
  let mut phi = i0()
  for t in tube {
    phi = imax(phi, t.0)
  }
  vp("%hcomp", [
    a,
    phi,
    line(i => {
      system(
        tube.map(t => {
          let u = t.1
          (t.0, () => u(i))
        }),
      )
    }),
    base,
  ])
}

///|
/// Heterogeneous composition, from `hcomp` and `transp`.
fn comp_v(
  a : (Val) -> Val,
  tube : Array[(Val, (Val) -> Val)],
  base : Val,
) -> Val {
  hcomp_v(
    a(i1()),
    tube.map(t => {
      let u = t.1
      (t.0, (i : Val) => transp_v(j => a(imax(i, j)), i, u(i)))
    }),
    transp_v(a, i0(), base),
  )
}

// ---------------------------------------------------------------------------
// Dimensions made by the evaluator

///|
let dim_counter : Ref[Int32] = @percheck.cell(0)

///|
/// A new dimension variable: its level is beyond those of all variables. It
/// is never quoted: `vsubst` replaces it before a value is returned.
fn fresh_dim() -> Int32 {
  dim_counter.val = (dim_counter.val + 1) % 400000000
  1000000000 + dim_counter.val
}

///|
/// Replace the variable of level `l` by `r` in a value. In closures the
/// replacement is delayed until they are applied.
fn vsubst(l : Int32, r : Val, v : Val) -> Val {
  let go = (x : Val) => vsubst(l, r, x)
  let gsp = (sp : Spine) => sp.map(a => (go(a.0), a.1))
  let gcl = (cl : Closure) => native(x => go(inst(cl, x)))
  match v {
    VRigid(k, sp) =>
      if k == l {
        app_spine(r, gsp(sp))
      } else {
        VRigid(k, gsp(sp))
      }
    VFlex(m, sp) => VFlex(m, gsp(sp))
    VGlobal(n, sp, ..) => v_global(n, gsp(sp))
    VData(n, sp) => VData(n, gsp(sp))
    VCon(n, sp) => con_val(n, gsp(sp))
    VPrim(n, sp, ..) => {
      let sp = gsp(sp)
      if is_cubical_prim(n) {
        cub_step(n, sp, true).unwrap_or(v_prim(n, sp))
      } else {
        reduce_prim(n, sp, lazily=true)
      }
    }
    VLam(x, i, g, cl) => VLam(x, i, g, gcl(cl))
    VPi(x, i, g, a, cl) => VPi(x, i, g, go(a), gcl(cl))
    VRaises(a, e) => VRaises(go(a), go(e))
    VMatch(env, vs, cls, sp, ..) =>
      app_spine(match_vals(env.map(go), vs.map(go), cls), gsp(sp))
    VStuck(env, t, sp) => VStuck(env.map(go), t, gsp(sp))
    VArrLit(vs) => VArrLit(vs.map(go))
    VU(_) | VProp | VLit(_) => v
  }
}

///|
/// Definitional equality, asked by the evaluator itself: no meta is solved.
fn conv(a : Val, b : Val) -> Bool {
  let saved = lvl_base.val
  lvl_base.val = if saved < 1500000000 { 1500000000 } else { saved + 100000 }
  let snap = snapshot_metas()
  let ok = try {
    unify([], a, b)
    metas_unchanged(snap)
  } catch {
    _ => false
  }
  if !ok {
    restore_metas(snap)
  }
  lvl_base.val = saved
  ok
}

// ---------------------------------------------------------------------------
// The interval and faces

///|
fn is_i1(v : Val) -> Bool {
  match v {
    VPrim("%i1", _, ..) => true
    VPrim("%i0", _, ..) => false
    _ => force(v) is VPrim("%i1", _, ..)
  }
}

///|
fn is_interval_op(v : Val) -> Bool {
  v is VPrim("%i0" | "%i1" | "%imin" | "%imax" | "%ineg", _, ..)
}

///|
/// A conjunction of `x = i1` (`true`) and `x = i0` (`false`), where `x` is a
/// variable or another neutral element of the interval.
type Face = Array[(Val, Bool)]

///|
fn atom_same(a : Val, b : Val) -> Bool {
  match (a, b) {
    (VRigid(x, []), VRigid(y, [])) => x == y
    (VRigid(_, []), _) | (_, VRigid(_, [])) => false
    _ => conv(a, b)
  }
}

///|
fn face_has(f : Face, x : (Val, Bool)) -> Bool {
  f.iter().any(y => x.1 == y.1 && atom_same(x.0, y.0))
}

///|
/// The disjunctive normal form of an element of the interval (or of its
/// negation, when not `pos`): elements are equal when their normal forms
/// are.
fn dnf(v : Val, pos : Bool) -> Array[Face] {
  let either = (a : Val, b : Val) => absorb(concat(dnf(a, pos), dnf(b, pos)))
  let both = (a : Val, b : Val) => {
    let out : Array[Face] = []
    let bs = dnf(b, pos)
    for f in dnf(a, pos) {
      for g in bs {
        let h = f.copy()
        for x in g {
          if !face_has(h, x) {
            h.push(x)
          }
        }
        out.push(h)
      }
    }
    absorb(out)
  }
  match force(v) {
    VPrim("%i0", _, ..) => if pos { [] } else { [[]] }
    VPrim("%i1", _, ..) => if pos { [[]] } else { [] }
    VPrim("%ineg", [(a, _)], ..) => dnf(a, !pos)
    VPrim("%imin", [(a, _), (b, _)], ..) =>
      if pos {
        both(a, b)
      } else {
        either(a, b)
      }
    VPrim("%imax", [(a, _), (b, _)], ..) =>
      if pos {
        either(a, b)
      } else {
        both(a, b)
      }
    a => [[(a, pos)]]
  }
}

///|
/// Drop the faces included in another one.
fn absorb(fs : Array[Face]) -> Array[Face] {
  let out : Array[Face] = []
  for k = 0; k < fs.length(); k = k + 1 {
    let mut keep = true
    for j = 0; j < fs.length(); j = j + 1 {
      if j != k &&
        fs[j].length() <= fs[k].length() &&
        fs[j].iter().all(x => face_has(fs[k], x)) &&
        (fs[j].length() < fs[k].length() || j < k) {
        keep = false
        break
      }
    }
    if keep {
      out.push(fs[k])
    }
  }
  out
}

///|
fn same_interval(a : Val, b : Val) -> Bool {
  let fs = dnf(a, true)
  let gs = dnf(b, true)
  fs.length() == gs.length() &&
  fs
  .iter()
  .all(f => {
    gs
    .iter()
    .any(g => f.length() == g.length() && f.iter().all(x => face_has(g, x)))
  })
}

///|
/// The faces where `phi` is true, without the impossible ones
/// (`i = i0 && i = i1`).
fn faces_of(phi : Val) -> Array[Face] {
  dnf(phi, true).filter(f => !f.iter().any(x => face_has(f, (x.0, !x.1))))
}

///|
fn face_const(b : Bool) -> Val {
  if b {
    i1()
  } else {
    i0()
  }
}

///|
/// A value on a face: its variables are replaced by their constants. `None`
/// if the face is not about variables.
fn on_face(f : Face, v : Val) -> Val? {
  let mut w = v
  for x in f {
    match x.0 {
      VRigid(l, []) => w = vsubst(l, face_const(x.1), w)
      _ => return None
    }
  }
  Some(w)
}

///|
/// The face `∀ d. phi`: where `phi` is true whatever the dimension `d`.
fn forall_dim(d : Int32, phi : Val) -> Val {
  let mut out = i0()
  for f in dnf(phi, true) {
    if f.iter().any(x => occurs(1400000000, d, x.0)) {
      continue
    }
    let mut c = i1()
    for x in f {
      c = imin(c, if x.1 { x.0 } else { ineg(x.0) })
    }
    out = imax(out, c)
  }
  out
}

// ---------------------------------------------------------------------------
// Reduction

///|
/// One step of a primitive on its spine. With `lazily` (when it is applied),
/// only the cheap rules are tried: `force` does the others when the value is
/// needed.
fn cub_step(n : String, sp : Spine, lazily : Bool) -> Val? {
  // `[i1 => u, ..]` is `u`, `[i0 => u, ..rest]` is `rest`
  if n == "%sys" && sp.length() == 3 {
    return match force(sp[0].0) {
      VPrim("%i1", _, ..) => Some(sp[1].0)
      VPrim("%i0", _, ..) => Some(sp[2].0)
      _ => None
    }
  }
  match cub_arity.get(n) {
    Some(k) if k > 0 && sp.length() >= k =>
      match cub_strict(n, sp, lazily) {
        Some(v) =>
          Some(
            if sp.length() > k {
              app_spine(v, sp[k:].to_owned())
            } else {
              v
            },
          )
        None => None
      }
    Some(_) => None
    None =>
      match case_infos.get(n) {
        Some(ci) if sp.length() >= ci.arity =>
          match case_rule(n, ci, sp) {
            Some(v) =>
              Some(
                if sp.length() > ci.arity {
                  app_spine(v, sp[ci.arity:].to_owned())
                } else {
                  v
                },
              )
            None => None
          }
        _ => None
      }
  }
}

///|
/// `cub_rule`, when the arguments are values: a program computes them first,
/// and they may raise.
fn cub_strict(n : String, sp : Spine, lazily : Bool) -> Val? {
  let run = computed_args(n, sp)
  if !sp_may_raise(run) {
    return cub_rule(n, sp, lazily)
  }
  if lazily {
    return None
  }
  match strict_args(run) {
    ArgsOk => cub_rule(n, sp, lazily)
    ArgsRaise(r) => Some(r)
    ArgsUnknown => None
  }
}

///|
/// The path `p` as a function of the interval, if it is known.
fn path_fun(p : Val) -> Val? {
  match p {
    VPrim("%plam", [_, _, _, (f, _)], ..) => Some(f)
    VCon(c, _) if path_con(c) is Some(_) => Some(p)
    _ => None
  }
}

///|
/// The partial element `s` where its face is true, if a clause is known to
/// apply.
fn system_at(s : Val) -> Val? {
  match force(s) {
    VPrim("%sys", [(phi, _), (u, _), (rest, _)], ..) =>
      if is_i1(phi) {
        Some(pel(u))
      } else {
        system_at(rest)
      }
    // a clause whose face is true
    VLam(_, _, _, _) as u => Some(pel(u))
    _ => None
  }
}

///|
fn cub_rule(n : String, sp : Spine, lazily : Bool) -> Val? {
  let a = (k : Int32) => sp[k].0
  match n {
    "%imin" =>
      match (force(a(0)), force(a(1))) {
        (VPrim("%i0", _, ..), _) | (_, VPrim("%i0", _, ..)) => Some(i0())
        (VPrim("%i1", _, ..), y) => Some(y)
        (x, VPrim("%i1", _, ..)) => Some(x)
        _ => None
      }
    "%imax" =>
      match (force(a(0)), force(a(1))) {
        (VPrim("%i1", _, ..), _) | (_, VPrim("%i1", _, ..)) => Some(i1())
        (VPrim("%i0", _, ..), y) => Some(y)
        (x, VPrim("%i0", _, ..)) => Some(x)
        _ => None
      }
    "%ineg" =>
      match force(a(0)) {
        VPrim("%i0", _, ..) => Some(i1())
        VPrim("%i1", _, ..) => Some(i0())
        VPrim("%ineg", [(x, _)], ..) => Some(x)
        _ => None
      }
    // (a program that has not computed the ends applies the path)
    "%papp" if unfold_everything.val &&
      (carries_effect(a(1), made=false) || carries_effect(a(2), made=false)) &&
      (lazily || path_fun(force(a(3))) is Some(_)) =>
      path_fun(if lazily { a(3) } else { force(a(3)) }).map(f => ap(f, a(4)))
    "%papp" =>
      match force(a(4)) {
        VPrim("%i0", _, ..) => Some(a(1))
        VPrim("%i1", _, ..) => Some(a(2))
        r =>
          match (if lazily { a(3) } else { force(a(3)) }) {
            VPrim("%plam", [_, _, _, (f, _)], ..) => Some(ap(f, r))
            _ => None
          }
      }
    "%sys" => if is_i1(a(0)) { Some(pel(a(1))) } else { system_at(a(2)) }
    "%transp" =>
      if is_i1(a(1)) {
        Some(a(2))
      } else if lazily {
        None
      } else {
        transp_rule(a(0), a(1), a(2))
      }
    "%transpX" =>
      if is_i1(a(1)) {
        Some(a(2))
      } else if !lazily && regular(a(0)) {
        Some(a(2))
      } else {
        None
      }
    "%transpP" =>
      if is_i1(a(1)) {
        Some(a(2))
      } else if lazily {
        None
      } else if regular(a(0)) {
        Some(a(2))
      } else {
        transp_params(a(0), a(1), a(2))
      }
    "%hcomp" =>
      if is_i1(a(1)) {
        Some(pel(ap(a(2), i1())))
      } else if lazily {
        None
      } else {
        hcomp_rule(a(0), a(1), a(2), a(3))
      }
    "%comp" => {
      let (l, u) = (a(0), a(2))
      Some(comp_v(r => ap(l, r), [(a(1), r => pel(ap(u, r)))], a(3)))
    }
    "%Glue" => if is_i1(a(1)) { Some(pel(a(2))) } else { None }
    "%glue" => if is_i1(a(1)) { Some(pel(a(4))) } else { None }
    "%unglue" =>
      if is_i1(a(1)) {
        Some(equiv_fun(pel(a(2)), a(0), pel(a(3)), a(4)))
      } else {
        match (if lazily { a(4) } else { force(a(4)) }) {
          VPrim("%glue", [_, _, _, _, _, (x, _)], ..) => Some(x)
          _ => None
        }
      }
    "%outS" =>
      if is_i1(a(1)) {
        Some(pel(a(2)))
      } else {
        match (if lazily { a(3) } else { force(a(3)) }) {
          VPrim("%inS", [_, _, (x, _)], ..) => Some(x)
          _ => None
        }
      }
    "%conarg" =>
      match (a(0), a(1), force(a(2))) {
        (VLit(LStr(c)), VLit(LInt(k)), VCon(c2, args)) if same_con(c, c2) &&
          k < args.length() => Some(args[k].0)
        // an element of an array
        (VLit(LStr("[]")), VLit(LInt(k)), VArrLit(xs)) if k < xs.length() =>
          Some(xs[k])
        _ => None
      }
    _ => None
  }
}

///|
/// The function of an equivalence, applied.
fn equiv_fun(t : Val, a : Val, e : Val, x : Val) -> Val {
  ap(v_global(prelude_fn("Equiv::f"), [(t, Impl), (a, Impl), (e, Expl)]), x)
}

///|
/// In XTT, coercion along a constant line of types is the identity (a line
/// whose ends are equal is constant, by boundary separation).
fn regular(l : Val) -> Bool {
  xtt() && conv(ap(l, i0()), ap(l, i1()))
}

// ---------------------------------------------------------------------------
// Conversion

///|
/// Is `v` a proof that a face is true? They are all equal.
fn is_face_proof(ts : LTypes, v : Val) -> Bool {
  match v {
    VPrim("%one", [], ..) => true
    VRigid(l, []) if l >= lvl_base.val && l < types_lvl(ts) =>
      ts[l - lvl_base.val] is Some(t) && force(t) is VData("%IsOne", _)
    _ => false
  }
}

///|
/// `a` and `b` are equal where `phi` is true.
fn unify_on(ts : LTypes, phi : Val, a : Val, b : Val) -> Unit raise UnifyError {
  for f in faces_of(phi) {
    match (on_face(f, a), on_face(f, b)) {
      (Some(x), Some(y)) => unify(ts, x, y)
      _ => unify(ts, a, b)
    }
  }
}

///|
/// The rules of conversion for the cubical primitives, on forced values:
/// `true` if one applied (it raises when the values differ), `false` to go
/// on with the usual ones.
fn unify_cubical(ts : LTypes, t : Val, u : Val) -> Bool raise UnifyError {
  match (t, u) {
    (VFlex(_, _), _) | (_, VFlex(_, _)) => return false
    _ => ()
  }
  // (they are about values: a term that may raise is only equal to one that is
  // made in the same way)
  if !has_value(t) || !has_value(u) {
    return false
  }
  if is_interval_op(t) || is_interval_op(u) {
    if !same_interval(t, u) {
      raise UnifyError("different points of the interval")
    }
    return true
  }
  if is_face_proof(ts, t) && is_face_proof(ts, u) {
    return true
  }
  let d = v_var(types_lvl(ts))
  let ts2 = () => types_push(ts, Some(interval()))
  match (t, u) {
    (
      VPrim("%plam", [_, _, _, (f, _)], ..),
      VPrim("%plam", [_, _, _, (g, _)], ..),
    ) => {
      unify(ts2(), ap(f, d), ap(g, d))
      true
    }
    (VPrim("%plam", [(a, _), (x, _), (y, _), (f, _)], ..), p) => {
      unify(ts2(), ap(f, d), papp(a, x, y, p, d))
      true
    }
    (p, VPrim("%plam", [(a, _), (x, _), (y, _), (f, _)], ..)) => {
      unify(ts2(), papp(a, x, y, p, d), ap(f, d))
      true
    }
    (VPrim("%glue", [(a, _), (phi, _), (ty, _), (e, _), (x, _), (b, _)], ..), g) => {
      unify_on(ts, phi, pel(x), g)
      unify(ts, b, vp("%unglue", [a, phi, ty, e, g]))
      true
    }
    (g, VPrim("%glue", [(a, _), (phi, _), (ty, _), (e, _), (x, _), (b, _)], ..)) => {
      unify_on(ts, phi, g, pel(x))
      unify(ts, vp("%unglue", [a, phi, ty, e, g]), b)
      true
    }
    (VPrim("%inS", [(a, _), (phi, _), (x, _)], ..), s) => {
      unify(ts, x, vp("%outS", [a, phi, system([(phi, () => x)]), s]))
      true
    }
    (s, VPrim("%inS", [(a, _), (phi, _), (x, _)], ..)) => {
      unify(ts, vp("%outS", [a, phi, system([(phi, () => x)]), s]), x)
      true
    }
    (VPrim("%sys", [_, _, _], ..) | VPrim("%nil", [], ..) as s, _)
    | (_, VPrim("%sys", [_, _, _], ..) | VPrim("%nil", [], ..) as s) => {
      let mut s = s
      while force(s) is VPrim("%sys", [(phi, _), _, (rest, _)], ..) {
        unify_on(ts, phi, pel(t), pel(u))
        s = rest
      }
      true
    }
    (VPrim(n, sp1, ..), VPrim(m, sp2, ..)) if n == m &&
      sp1.length() == sp2.length() &&
      cub_arity.get(n) is Some(k) &&
      sp1.length() >= k => {
      let both = (j : Int32) => unify(ts, sp1[j].0, sp2[j].0)
      match n {
        // (the types and endpoints are those of the path)
        "%papp" => {
          // (if the paths are only equal by boundary separation, so are the
          // applications, at the ends of the dimension)
          unify_struct(ts, sp1[3].0, sp2[3].0)
          both(4)
        }
        "%hcomp" => {
          both(0)
          both(1)
          both(3)
          unify_on(ts2(), sp1[1].0, pel(ap(sp1[2].0, d)), pel(ap(sp2[2].0, d)))
        }
        "%transp" | "%transpX" | "%transpP" => {
          unify(ts2(), ap(sp1[0].0, d), ap(sp2[0].0, d))
          both(1)
          both(2)
        }
        "%Glue" => {
          both(0)
          both(1)
          unify_on(ts, sp1[1].0, pel(sp1[2].0), pel(sp2[2].0))
          unify_on(ts, sp1[1].0, pel(sp1[3].0), pel(sp2[3].0))
        }
        "%unglue" => {
          both(1)
          both(4)
        }
        "%outS" => both(3)
        "%conarg" => {
          both(0)
          both(1)
          both(2)
        }
        _ => return false
      }
      unify_sp(ts, sp1[k:].to_owned(), sp2[k:].to_owned())
      true
    }
    // a struct is determined by its fields
    (VCon(c, sp), w) if !(w is VCon(_, _)) && struct_fields(c) is Some(fs) => {
      unify_fields(ts, c, sp, fs, w, false)
      true
    }
    (w, VCon(c, sp)) if !(w is VCon(_, _)) && struct_fields(c) is Some(fs) => {
      unify_fields(ts, c, sp, fs, w, true)
      true
    }
    _ => false
  }
}

///|
fn struct_fields(c : String) -> (String, Array[String])? {
  match con_info(c) {
    Some(ci) =>
      match data_info(ci.data) {
        Some({ fields: Some(fs), .. }) => Some((ci.data, fs))
        _ => None
      }
    None => None
  }
}

///|
fn unify_fields(
  ts : LTypes,
  c : String,
  sp : Spine,
  fs : (String, Array[String]),
  w : Val,
  swap : Bool,
) -> Unit raise UnifyError {
  let np = nparams_of(c)
  if sp.length() != np + fs.1.length() {
    raise UnifyError("mismatch")
  }
  let params = sp[0:np].to_owned()
  for k = 0; k < fs.1.length(); k = k + 1 {
    let p = project(fs.0, params, fs.1, k, w)
    if swap {
      unify(ts, p, sp[np + k].0)
    } else {
      unify(ts, sp[np + k].0, p)
    }
  }
}

///|
/// The projection `f` of the struct `d`, at the levels of `d`.
fn field_at(d : String, f : String) -> String {
  guard kinstances.get(d) is Some((b, ls)) else { return d + "::" + f }
  let n = b + "::" + f
  k_signature(n) catch {
    _ => ()
  }
  if kentries.contains(n) {
    k_instance(n, ls)
  } else {
    n
  }
}

///|
/// Field `k` of the struct (or trait dictionary) `x`.
fn project(
  d : String,
  params : Spine,
  fields : Array[String],
  k : Int32,
  x : Val,
) -> Val {
  match x {
    VCon(_, sp) => sp[params.length() + k].0
    _ => {
      let i = if data_info(d) is Some(di) && di.is_trait { Inst } else { Expl }
      v_global(
        field_at(d, fields[k]),
        concat(params.map(p => (p.0, Impl)), [(x, i)]),
      )
    }
  }
}

///|
/// The type of an element that a primitive makes, if it is easy to tell.
fn cub_type_of(n : String, sp : Spine) -> Val? {
  let k = match cub_arity.get(n) {
    Some(k) if sp.length() >= k => k
    _ => return None
  }
  let ty = match n {
    "%plam" => VData("%PathP", sp[0:3].to_owned())
    "%papp" => ap(sp[0].0, sp[4].0)
    "%transp" | "%transpX" | "%transpP" | "%comp" => ap(sp[0].0, i1())
    "%hcomp" | "%unglue" | "%outS" => sp[0].0
    _ => return None
  }
  instantiate(ty, sp[k:].to_owned())
}

///|
/// Are `t` and `u` paths, or functions to paths, that are equal by boundary
/// separation? The paths are applied to a new dimension: at its ends they
/// are their endpoints.
fn separated_paths(ts : LTypes, t : Val, u : Val) -> Bool raise UnifyError {
  let v = v_var(types_lvl(ts))
  match (type_of(ts, t).map(force), type_of(ts, u).map(force)) {
    (
      Some(VData("%PathP", [(a, _), (x, _), (y, _)])),
      Some(VData("%PathP", [(b, _), (z, _), (w, _)])),
    ) => {
      unify(
        types_push(ts, Some(interval())),
        papp(a, x, y, t, v),
        papp(b, z, w, u, v),
      )
      true
    }
    (Some(VPi(_, i, _, a, c)), Some(VPi(_, j, _, b, d))) if i == j => {
      unify(ts, a, b)
      let ts2 = types_push(ts, Some(a))
      match (force(inst(c, v)), force(inst(d, v))) {
        (
          VPi(_, _, _, _, _)
          | VData("%PathP", _),
          VPi(_, _, _, _, _)
          | VData("%PathP", _),
        ) => separated_paths(ts2, app_val(t, v, i), app_val(u, v, i))
        _ => false
      }
    }
    _ => false
  }
}

///|
/// Has the type `a` transport? Not the interval nor the types made of it:
/// `i || !i` is `i1` at both ends of `i`, and yet another dimension, and so
/// are `Partial(i || !i, A)` and `Partial(i1, A)` different types.
fn is_fibrant(ts : LTypes, a : Val) -> Bool {
  match force(a) {
    VData("%I" | "%IsOne" | "%Sub", _) | VU(LPre | LPreType) => false
    VU(_) | VProp | VData(_, _) => true
    VRaises(r, _) => is_fibrant(ts, r)
    VPi(_, _, _, a, cl) =>
      (force(a) is VData("%I", _) || is_fibrant(ts, a)) &&
      is_fibrant(types_push(ts, Some(a)), inst(cl, v_var(types_lvl(ts))))
    // a variable does not stand for a type without transport
    VRigid(_, _) => true
    // a type on a path of types
    VPrim(n, _, ..) => is_cubical_prim(n)
    _ => false
  }
}

///|
/// Can boundary separation be used for `v`?
fn is_separated(ts : LTypes, v : Val) -> Bool {
  match type_of(ts, v).map(force) {
    Some(VU(_) | VProp) => is_fibrant(ts, v)
    Some(VPi(_, _, _, _, cl)) =>
      // (functions of proofs of faces, too)
      is_fibrant(ts, inst(cl, v_var(types_lvl(ts))))
    Some(a) => is_fibrant(ts, a)
    None => v is VPi(_, _, _, _, _) && is_fibrant(ts, v)
  }
}

///|
/// Boundary separation (XTT): elements that agree at both ends of a
/// dimension are equal, if their type has transport.
fn separated(ts : LTypes, t : Val, u : Val) -> Bool {
  let snap0 = snapshot_metas()
  let equal = separated_paths(ts, t, u) catch { _ => false }
  if equal {
    return true
  }
  restore_metas(snap0)
  if !is_separated(ts, t) || !is_separated(ts, u) {
    return false
  }
  let lvl = types_lvl(ts)
  for k = ts.length() - 1; k >= 0; k = k - 1 {
    let l = lvl_base.val + k
    if ts[k] is Some(ty) &&
      force(ty) is VData("%I", _) &&
      (occurs(lvl, l, t) || occurs(lvl, l, u)) {
      let snap = snapshot_metas()
      return try {
        unify(ts, vsubst(l, i0(), t), vsubst(l, i0(), u))
        unify(ts, vsubst(l, i1(), t), vsubst(l, i1(), u))
        true
      } catch {
        _ => {
          restore_metas(snap)
          false
        }
      }
    }
  }
  false
}

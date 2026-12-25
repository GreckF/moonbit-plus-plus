///|
/// The runtime of cubical type theory, for programs that use transport or
/// composition: `transp`, `hcomp`, `Glue` and matching compute on types as in
/// the type checker (tt/cubical_kan.mbt, tt/cubical_match.mbt), but on closed
/// values, where only dimensions are free.
let kan_src : String =
  #|// ---- cubical type theory ------------------------------------------------
  #|//
  #|// Programs that use transport or composition compute on types, which are
  #|// values here. An element of the interval is a disjunction of faces, a face
  #|// a conjunction of `x = i1` (`(x, true)`) and `x = i0` (`(x, false)`), where
  #|// the dimensions `x` are made by the operations below: `transp` looks at a
  #|// line of types at a new dimension to see what it is.
  #|//
  #|// What is only defined on a face is computed with its dimensions replaced by
  #|// constants (`kan_with`); in functions the replacement waits for the call.
  #|// So a value may have been made before a face became true: `kan_view` looks
  #|// again.
  #|
  #|///|
  #|extenum Value += {
  #|  KI(Array[Array[(Int, Bool)]])
  #|  /// Type, Prop
  #|  KU
  #|  /// The types of points of the interval, of proofs of faces, and others
  #|  /// without elements that compute.
  #|  KPoint
  #|  KPi(Value, (Value) -> Value raise)
  #|  /// A line of types and the ends of the paths.
  #|  KPath((Value) -> Value raise, Value, Value)
  #|  /// `T raise E`
  #|  KRaises(Value)
  #|  KData(KanData, Array[Value])
  #|  /// `Glue(A, [phi => (T, e)])`: `A`, `phi`, `T` and `e` (functions of `()`).
  #|  KGlue(Value, Value, Value, Value)
  #|  /// `glue([phi => t], a)`: `phi`, `t` (a function of `()`), `a`.
  #|  KGlueEl(Value, Value, Value)
  #|  /// An element moved along a line of types where only the indices vary.
  #|  KTranspX((Value) -> Value raise, Value, Value)
  #|  /// A composition in a datatype with indices or path constructors.
  #|  KHComp(Value, Array[(Value, (Value) -> Value raise)], Value)
  #|  /// A path constructor and its boundary.
  #|  KHit(Array[(Value, () -> Value raise)], Value)
  #|}
  #|
  #|///|
  #|/// Types of arguments: `ty(k, ps, xs)` is the type of argument `k` after the
  #|/// parameters `ps` and the arguments `xs`.
  #|struct KanTele {
  #|  /// The parameters move the argument.
  #|  moves : Array[Bool]
  #|  /// The earlier arguments that its type mentions.
  #|  uses : Array[Array[Int]]
  #|  ty : (Int, Array[Value], Array[Value]) -> Value raise
  #|}
  #|
  #|///|
  #|struct KanCon {
  #|  name : String
  #|  tele : KanTele
  #|  /// The parameters move the indices of the result.
  #|  result_moves : Bool
  #|  result : (Array[Value], Array[Value]) -> Array[Value] raise
  #|  /// The boundary of a path constructor.
  #|  faces : (Array[Value], Array[Value]) -> Array[(Value, () -> Value raise)] raise
  #|  make : (Array[Value]) -> Value raise
  #|}
  #|
  #|///|
  #|struct KanData {
  #|  name : String
  #|  nparams : Int
  #|  nindices : Int
  #|  builtin : Bool
  #|  /// It has indices or path constructors.
  #|  special : Bool
  #|  indices : KanTele
  #|  cons : () -> Array[KanCon]
  #|}
  #|
  #|///|
  #|/// The pattern of an index.
  #|enum KanIdx {
  #|  KVar
  #|  KCon(String, Array[KanIdx])
  #|  /// The zero and the successor of a datatype like `Nat`.
  #|  KZero
  #|  KSucc(KanIdx)
  #|  KLit(Value)
  #|  KAny
  #|}
  #|
  #|///|
  #|let kan_no_tele : KanTele = { moves: [], uses: [], ty: (_, _, _) => KPoint }
  #|
  #|///|
  #|/// A type about which nothing is known.
  #|fn kan_builtin(name : String, nparams : Int) -> KanData {
  #|  {
  #|    name,
  #|    nparams,
  #|    nindices: 0,
  #|    builtin: true,
  #|    special: false,
  #|    indices: kan_no_tele,
  #|    cons: () => [],
  #|  }
  #|}
  #|
  #|// ---- the interval ---------------------------------------------------------
  #|
  #|///|
  #|let kan_i0 : Value = KI([])
  #|
  #|///|
  #|let kan_i1 : Value = KI([[]])
  #|
  #|///|
  #|/// The dimensions that are replaced now (the last ones first).
  #|let kan_env : Array[(Int, Value)] = []
  #|
  #|///|
  #|let kan_count : Ref[Int] = Ref::new(0)
  #|
  #|///|
  #|fn kan_fresh() -> Int {
  #|  kan_count.val = kan_count.val + 1
  #|  kan_count.val
  #|}
  #|
  #|///|
  #|fn kan_dim(d : Int) -> Value {
  #|  KI([[(d, true)]])
  #|}
  #|
  #|///|
  #|fn face_sub(f : Array[(Int, Bool)], g : Array[(Int, Bool)]) -> Bool {
  #|  f.iter().all(x => g.iter().any(y => x.0 == y.0 && x.1 == y.1))
  #|}
  #|
  #|///|
  #|fn dnf_or(
  #|  a : Array[Array[(Int, Bool)]],
  #|  b : Array[Array[(Int, Bool)]],
  #|) -> Array[Array[(Int, Bool)]] {
  #|  if a.is_empty() {
  #|    return b
  #|  }
  #|  if b.is_empty() {
  #|    return a
  #|  }
  #|  let out : Array[Array[(Int, Bool)]] = []
  #|  for f in [..a, ..b] {
  #|    if !out.iter().any(g => face_sub(g, f)) {
  #|      let keep = out.filter(g => !face_sub(f, g))
  #|      out.clear()
  #|      for g in keep {
  #|        out.push(g)
  #|      }
  #|      out.push(f)
  #|    }
  #|  }
  #|  out
  #|}
  #|
  #|///|
  #|fn dnf_and(
  #|  a : Array[Array[(Int, Bool)]],
  #|  b : Array[Array[(Int, Bool)]],
  #|) -> Array[Array[(Int, Bool)]] {
  #|  let mut out : Array[Array[(Int, Bool)]] = []
  #|  for f in a {
  #|    for g in b {
  #|      let h = f.copy()
  #|      for x in g {
  #|        if !h.iter().any(y => x.0 == y.0 && x.1 == y.1) {
  #|          h.push(x)
  #|        }
  #|      }
  #|      out = dnf_or(out, [h])
  #|    }
  #|  }
  #|  out
  #|}
  #|
  #|///|
  #|fn dnf_neg(a : Array[Array[(Int, Bool)]]) -> Array[Array[(Int, Bool)]] {
  #|  let mut out : Array[Array[(Int, Bool)]] = [[]]
  #|  for f in a {
  #|    out = dnf_and(out, f.map(x => [(x.0, !x.1)]))
  #|  }
  #|  out
  #|}
  #|
  #|///|
  #|/// Replace the dimensions of `kan_env`.
  #|fn dnf_now(a : Array[Array[(Int, Bool)]]) -> Array[Array[(Int, Bool)]] raise {
  #|  if kan_env.is_empty() || a.iter().all(f => f.is_empty()) {
  #|    return a
  #|  }
  #|  let mut out : Array[Array[(Int, Bool)]] = []
  #|  for f in a {
  #|    let mut g : Array[Array[(Int, Bool)]] = [[]]
  #|    for x in f {
  #|      let mut r = [[x]]
  #|      for k = kan_env.length() - 1; k >= 0; k = k - 1 {
  #|        if kan_env[k].0 == x.0 {
  #|          let v = as_dnf(kan_env[k].1)
  #|          r = if x.1 { v } else { dnf_neg(v) }
  #|          break
  #|        }
  #|      }
  #|      g = dnf_and(g, r)
  #|    }
  #|    out = dnf_or(out, g)
  #|  }
  #|  out
  #|}
  #|
  #|///|
  #|fn as_dnf(v : Value) -> Array[Array[(Int, Bool)]] raise {
  #|  match v {
  #|    KI(d) => dnf_now(d)
  #|    _ => rt_fail("expected a point of the interval, got " + show_value(v))
  #|  }
  #|}
  #|
  #|///|
  #|fn kan_min(a : Value, b : Value) -> Value raise {
  #|  KI(dnf_and(as_dnf(a), as_dnf(b)))
  #|}
  #|
  #|///|
  #|fn kan_max(a : Value, b : Value) -> Value raise {
  #|  KI(dnf_or(as_dnf(a), as_dnf(b)))
  #|}
  #|
  #|///|
  #|fn kan_neg(a : Value) -> Value raise {
  #|  KI(dnf_neg(as_dnf(a)))
  #|}
  #|
  #|///|
  #|fn kan_true(phi : Value) -> Bool raise {
  #|  as_dnf(phi).iter().any(f => f.is_empty())
  #|}
  #|
  #|///|
  #|fn kan_never(phi : Value) -> Bool raise {
  #|  as_dnf(phi)
  #|  .iter()
  #|  .all(f => f.iter().any(x => f.iter().any(y => x.0 == y.0 && x.1 != y.1)))
  #|}
  #|
  #|///|
  #|/// Where `phi` is true whatever the dimension `d`.
  #|fn kan_forall(d : Int, phi : Value) -> Value raise {
  #|  KI(as_dnf(phi).filter(f => !f.iter().any(x => x.0 == d)))
  #|}
  #|
  #|// ---- replacing dimensions ---------------------------------------------------
  #|
  #|///|
  #|/// `f()` with dimensions replaced, in it and in its result.
  #|fn kan_with(cs : Array[(Int, Value)], f : () -> Value raise) -> Value raise {
  #|  let n = kan_env.length()
  #|  for c in cs {
  #|    kan_env.push(c)
  #|  }
  #|  let r = kan_seal(cs, f()) catch {
  #|    e => {
  #|      kan_env.truncate(n)
  #|      raise e
  #|    }
  #|  }
  #|  kan_env.truncate(n)
  #|  r
  #|}
  #|
  #|///|
  #|/// Has `v` parts that `kan_seal` changes?
  #|fn kan_open(v : Value) -> Bool {
  #|  match v {
  #|    VInt(_)
  #|    | VDouble(_)
  #|    | VInt64(_)
  #|    | VUInt(_)
  #|    | VUInt64(_)
  #|    | VByte(_)
  #|    | VFloat(_)
  #|    | VStr(_)
  #|    | VChar(_)
  #|    | VBool(_)
  #|    | VUnit
  #|    | VNat(_)
  #|    | VType
  #|    | VForeign(_)
  #|    | KU
  #|    | KPoint => false
  #|    KI(d) => !d.iter().all(f => f.is_empty())
  #|    KData(_, xs) | VArr(xs) => xs.iter().any(kan_open)
  #|    KRaises(a) => kan_open(a)
  #|    VFun(_)
  #|    | KPi(_, _)
  #|    | KPath(_, _, _)
  #|    | KGlue(_, _, _, _)
  #|    | KGlueEl(_, _, _)
  #|    | KTranspX(_, _, _)
  #|    | KHComp(_, _, _)
  #|    | KHit(_, _) => true
  #|    _ => con_fields(v).iter().any(kan_open)
  #|  }
  #|}
  #|
  #|///|
  #|/// Replace the dimensions of `kan_env`, whose last ones are `cs`, in a value;
  #|/// its functions replace `cs` when they are called.
  #|fn kan_seal(cs : Array[(Int, Value)], v : Value) -> Value raise {
  #|  if !kan_open(v) {
  #|    return v
  #|  }
  #|  let go = (x : Value) => kan_seal(cs, x)
  #|  let fun = (f : (Value) -> Value raise) => {
  #|    (a : Value) => kan_with(cs, () => f(a))
  #|  }
  #|  match v {
  #|    KI(d) => KI(dnf_now(d))
  #|    VFun(f) => VFun(fun(f))
  #|    KPi(a, b) => KPi(go(a), fun(b))
  #|    KPath(l, x, y) => KPath(fun(l), go(x), go(y))
  #|    KRaises(a) => KRaises(go(a))
  #|    KData(d, xs) => KData(d, xs.map(go))
  #|    VArr(xs) => VArr(xs.map(go))
  #|    KGlue(a, phi, t, e) =>
  #|      if kan_true(phi) {
  #|        go(apply(t, VUnit))
  #|      } else {
  #|        KGlue(go(a), go(phi), go(t), go(e))
  #|      }
  #|    KGlueEl(phi, t, a) =>
  #|      if kan_true(phi) {
  #|        go(apply(t, VUnit))
  #|      } else {
  #|        KGlueEl(go(phi), go(t), go(a))
  #|      }
  #|    KTranspX(l, phi, x) =>
  #|      if kan_true(phi) {
  #|        go(x)
  #|      } else {
  #|        KTranspX(fun(l), go(phi), go(x))
  #|      }
  #|    KHComp(ty, sides, base) => {
  #|      for s in sides {
  #|        if kan_true(s.0) {
  #|          return go((s.1)(kan_i1))
  #|        }
  #|      }
  #|      KHComp(go(ty), sides.map(s => (go(s.0), fun(s.1))), go(base))
  #|    }
  #|    KHit(faces, c) => {
  #|      for f in faces {
  #|        if kan_true(f.0) {
  #|          return go((f.1)())
  #|        }
  #|      }
  #|      KHit(
  #|        faces.map(f => {
  #|          let body = f.1
  #|          (go(f.0), () => kan_with(cs, body))
  #|        }),
  #|        go(c),
  #|      )
  #|    }
  #|    _ =>
  #|      match con_decode(v) {
  #|        Some((c, xs)) => {
  #|          let xs = xs.map(go)
  #|          for m in con_makers {
  #|            match m(c, xs) {
  #|              Some(w) => return w
  #|              None => ()
  #|            }
  #|          }
  #|          VDyn(c, xs)
  #|        }
  #|        None => v
  #|      }
  #|  }
  #|}
  #|
  #|///|
  #|/// What `v` is now that dimensions are replaced: values made on a face that
  #|/// has become true are what they are there.
  #|fn kan_view(v : Value) -> Value raise {
  #|  match v {
  #|    KGlue(_, phi, t, _) =>
  #|      if kan_true(phi) {
  #|        kan_view(apply(t, VUnit))
  #|      } else {
  #|        v
  #|      }
  #|    KGlueEl(phi, t, _) =>
  #|      if kan_true(phi) {
  #|        kan_view(apply(t, VUnit))
  #|      } else {
  #|        v
  #|      }
  #|    KTranspX(_, phi, x) => if kan_true(phi) { kan_view(x) } else { v }
  #|    KHComp(_, sides, _) => {
  #|      for s in sides {
  #|        if kan_true(s.0) {
  #|          return kan_view((s.1)(kan_i1))
  #|        }
  #|      }
  #|      v
  #|    }
  #|    KHit(faces, _) => {
  #|      for f in faces {
  #|        if kan_true(f.0) {
  #|          return kan_view((f.1)())
  #|        }
  #|      }
  #|      v
  #|    }
  #|    _ => v
  #|  }
  #|}
  #|
  #|///|
  #|/// `kan_view` of a value and of its fields down to `depth` constructors, for
  #|/// a match with nested patterns.
  #|fn kan_view_in(v : Value, depth : Int) -> Value raise {
  #|  if kan_env.is_empty() {
  #|    return v
  #|  }
  #|  let v = kan_view(v)
  #|  if depth <= 1 || !kan_open(v) {
  #|    return v
  #|  }
  #|  match con_decode(v) {
  #|    Some((c, xs)) => {
  #|      let xs = xs.map(x => kan_view_in(x, depth - 1))
  #|      for m in con_makers {
  #|        match m(c, xs) {
  #|          Some(w) => return w
  #|          None => ()
  #|        }
  #|      }
  #|      v
  #|    }
  #|    None => v
  #|  }
  #|}
  #|
  #|///|
  #|/// The runtime looks again at a value it does not expect (see `rt_again`).
  #|fn init {
  #|  rt_view.val = v => {
  #|    let w = kan_view(v)
  #|    if physical_equal(w, v) {
  #|      None
  #|    } else {
  #|      Some(w)
  #|    }
  #|  }
  #|}
  #|
  #|// ---- building values -------------------------------------------------------
  #|
  #|///|
  #|fn kan_point(k : Int, v : Value) -> Value raise {
  #|  match con_decode(kan_view(v)) {
  #|    Some((_, xs)) if k < xs.length() => xs[k]
  #|    _ =>
  #|      match kan_view(v) {
  #|        // the predecessor
  #|        VNat(n) if n > 0N => VNat(n - 1N)
  #|        w => rt_fail("no argument \{k} in " + show_value(w))
  #|      }
  #|  }
  #|}
  #|
  #|///|
  #|/// Element `k` of an array.
  #|fn kan_elem(k : Int, v : Value) -> Value raise {
  #|  rt_arr_get(as_arr(v), k)
  #|}
  #|
  #|///|
  #|/// The partial element that is `u()` where `phi` is true, for each
  #|/// `(phi, u)`.
  #|fn kan_system(cls : Array[(Value, () -> Value raise)]) -> Value {
  #|  VFun(_ => {
  #|    for c in cls {
  #|      if kan_true(c.0) {
  #|        return (c.1)()
  #|      }
  #|    }
  #|    rt_fail("a partial element used outside of its faces")
  #|  })
  #|}
  #|
  #|///|
  #|fn kan_hit(
  #|  faces : Array[(Value, () -> Value raise)],
  #|  c : Value,
  #|) -> Value raise {
  #|  for f in faces {
  #|    if kan_true(f.0) {
  #|      return (f.1)()
  #|    }
  #|  }
  #|  KHit(faces, c)
  #|}
  #|
  #|///|
  #|fn kan_make(c : KanCon, ps : Array[Value], xs : Array[Value]) -> Value raise {
  #|  match (c.faces)(ps, xs) {
  #|    [] => (c.make)(xs)
  #|    fs => kan_hit(fs, (c.make)(xs))
  #|  }
  #|}
  #|
  #|///|
  #|/// The constructor of `v` and its arguments.
  #|fn kan_con(d : KanData, v : Value) -> (KanCon, Array[Value])? raise {
  #|  let v = match v {
  #|    KHit(_, c) => c
  #|    _ => v
  #|  }
  #|  match con_decode(v) {
  #|    Some((c, xs)) => {
  #|      for k in (d.cons)() {
  #|        if k.name == c {
  #|          return Some((k, xs))
  #|        }
  #|      }
  #|      None
  #|    }
  #|    None => None
  #|  }
  #|}
  #|
  #|///|
  #|fn kan_glue_ty(a : Value, phi : Value, t : Value, e : Value) -> Value raise {
  #|  if kan_true(phi) {
  #|    apply(t, VUnit)
  #|  } else {
  #|    KGlue(a, phi, t, e)
  #|  }
  #|}
  #|
  #|///|
  #|fn kan_glue(phi : Value, t : Value, a : Value) -> Value raise {
  #|  if kan_true(phi) {
  #|    apply(t, VUnit)
  #|  } else {
  #|    KGlueEl(phi, t, a)
  #|  }
  #|}
  #|
  #|///|
  #|/// The function of an equivalence, applied.
  #|fn kan_equiv_fun(e : Value, x : Value) -> Value raise {
  #|  apply(kan_point(0, e), x)
  #|}
  #|
  #|///|
  #|fn kan_unglue(phi : Value, e : Value, g : Value) -> Value raise {
  #|  if kan_true(phi) {
  #|    kan_equiv_fun(apply(e, VUnit), g)
  #|  } else {
  #|    match g {
  #|      KGlueEl(_, _, a) => a
  #|      _ => rt_fail("expected an element of a Glue type, got " + show_value(g))
  #|    }
  #|  }
  #|}
  #|
  #|// ---- transport -----------------------------------------------------------------
  #|
  #|///|
  #|/// Argument `k` moved along the parameters `ps` up to `r`; at `i0` it is
  #|/// `xs[k]`. (`end`: `r` is `i1`.)
  #|fn kan_move(
  #|  t : KanTele,
  #|  ps : (Value) -> Array[Value] raise,
  #|  phi : Value,
  #|  xs : Array[Value],
  #|  k : Int,
  #|  r : Value,
  #|) -> Value raise {
  #|  if !t.moves[k] {
  #|    return xs[k]
  #|  }
  #|  let last = r is KI([[]])
  #|  let ty = (j : Value) => {
  #|    let r2 = if last { j } else { kan_min(r, j) }
  #|    let before = Array::make(k, VType)
  #|    for m in t.uses[k] {
  #|      before[m] = kan_move(t, ps, phi, xs, m, r2)
  #|    }
  #|    (t.ty)(k, ps(r2), before)
  #|  }
  #|  kan_transp(ty, if last { phi } else { kan_max(phi, kan_neg(r)) }, xs[k])
  #|}
  #|
  #|///|
  #|fn kan_move_all(
  #|  t : KanTele,
  #|  ps : (Value) -> Array[Value] raise,
  #|  phi : Value,
  #|  xs : Array[Value],
  #|  r : Value,
  #|) -> Array[Value] raise {
  #|  let out : Array[Value] = []
  #|  for k = 0; k < xs.length(); k = k + 1 {
  #|    out.push(kan_move(t, ps, phi, xs, k, r))
  #|  }
  #|  out
  #|}
  #|
  #|///|
  #|fn kan_same_head(a : Value, b : Value) -> Bool {
  #|  match (a, b) {
  #|    (KPi(_, _), KPi(_, _))
  #|    | (KPath(_, _, _), KPath(_, _, _))
  #|    | (KRaises(_), KRaises(_)) => true
  #|    (KData(c, _), KData(d, _)) => c.name == d.name
  #|    _ => false
  #|  }
  #|}
  #|
  #|///|
  #|/// `transp(l, phi, x)`
  #|fn kan_transp(
  #|  l : (Value) -> Value raise,
  #|  phi : Value,
  #|  x : Value,
  #|) -> Value raise {
  #|  if kan_true(phi) {
  #|    return x
  #|  }
  #|  let d = kan_fresh()
  #|  let ty = kan_view(l(kan_dim(d)))
  #|  // the line of types, whose elements all have the head of `ty`
  #|  let at = (r : Value) => {
  #|    let w = kan_view(l(r))
  #|    if kan_same_head(w, ty) {
  #|      w
  #|    } else {
  #|      kan_with([(d, r)], () => ty)
  #|    }
  #|  }
  #|  match ty {
  #|    KU | KPoint => x
  #|    KPi(dom, _) => {
  #|      let fixed = kan_view(dom) is KPoint
  #|      let dom_at = (r : Value) => {
  #|        match at(r) {
  #|          KPi(a, _) => a
  #|          _ => rt_fail("transport: expected a function type")
  #|        }
  #|      }
  #|      let cod_at = (r : Value, a : Value) => {
  #|        match at(r) {
  #|          KPi(_, b) => b(a)
  #|          _ => rt_fail("transport: expected a function type")
  #|        }
  #|      }
  #|      VFun(b => {
  #|        // `b` moved back to `i`
  #|        let back = (i : Value) => {
  #|          if fixed {
  #|            b
  #|          } else {
  #|            kan_transp(
  #|              j => dom_at(kan_max(i, kan_neg(j))),
  #|              kan_max(phi, i),
  #|              b,
  #|            )
  #|          }
  #|        }
  #|        kan_transp(i => cod_at(i, back(i)), phi, apply(x, back(kan_i0)))
  #|      })
  #|    }
  #|    KPath(_, _, _) => {
  #|      let ends = (r : Value) => {
  #|        match at(r) {
  #|          KPath(l, x, y) => (l, x, y)
  #|          _ => rt_fail("transport: expected a type of paths")
  #|        }
  #|      }
  #|      VFun(j => {
  #|        let p = apply(x, j)
  #|        kan_comp(
  #|          i => (ends(i).0)(j),
  #|          [(phi, _ => p), (kan_neg(j), i => ends(i).1), (j, i => ends(i).2)],
  #|          p,
  #|        )
  #|      })
  #|    }
  #|    KRaises(_) =>
  #|      kan_transp(
  #|        r => {
  #|          match at(r) {
  #|            KRaises(a) => a
  #|            w => w
  #|          }
  #|        },
  #|        phi,
  #|        x,
  #|      )
  #|    KGlue(_, _, _, _) =>
  #|      kan_transp_glue(
  #|        r => {
  #|          match l(r) {
  #|            KGlue(a, phi, t, e) if !kan_true(phi) => (a, phi, t, e)
  #|            _ => {
  #|              // where it is glued, the parts are those at `d` replaced
  #|              let part = (f : () -> Value raise) => kan_with([(d, r)], f)
  #|              guard ty is KGlue(a, phi, t, e) else {
  #|                rt_fail("transport: expected a Glue type")
  #|              }
  #|              (part(() => a), part(() => phi), part(() => t), part(() => e))
  #|            }
  #|          }
  #|        },
  #|        phi,
  #|        x,
  #|      )
  #|    KData(d, ps) =>
  #|      if d.builtin {
  #|        match (ps, kan_view(x)) {
  #|          // a new array
  #|          ([_], VArr(xs)) if d.name == "Array" => {
  #|            let elem = (r : Value) => {
  #|              match at(r) {
  #|                KData(_, [a]) => a
  #|                w => w
  #|              }
  #|            }
  #|            VArr(xs.map(v => kan_transp(elem, phi, v)))
  #|          }
  #|          _ => x
  #|        }
  #|      } else if !kan_open(ty) {
  #|        // a constant line: transport is equal to the identity, up to a path,
  #|        // which the values of a program cannot tell apart
  #|        x
  #|      } else {
  #|        kan_transp_data_at(d, at, l, phi, x)
  #|      }
  #|    _ => rt_fail("cannot transport along " + show_value(ty))
  #|  }
  #|}
  #|
  #|///|
  #|fn kan_args(v : Value) -> Array[Value] raise {
  #|  match v {
  #|    KData(_, xs) => xs
  #|    _ => rt_fail("expected a datatype, got " + show_value(v))
  #|  }
  #|}
  #|
  #|///|
  #|fn kan_transp_data_at(
  #|  d : KanData,
  #|  at : (Value) -> Value raise,
  #|  l : (Value) -> Value raise,
  #|  phi : Value,
  #|  x : Value,
  #|) -> Value raise {
  #|  let np = d.nparams
  #|  let params = (r : Value) => kan_args(at(r))[0:np].to_owned()
  #|  if d.nindices == 0 {
  #|    return kan_transp_data(d, params, false, phi, x)
  #|  }
  #|  // indices: first the parameters, then `KTranspX` along the rest of the way
  #|  if np == 0 {
  #|    return kan_transp_x(l, phi, x)
  #|  }
  #|  let index = (r : Value) => kan_args(at(r))[np:].to_owned()
  #|  let y = kan_transp_data(d, params, true, phi, x)
  #|  let ps1 = params(kan_i1)
  #|  kan_transp_x(
  #|    k => {
  #|      KData(d, [
  #|        ..ps1,
  #|        ..kan_move_all(
  #|          d.indices,
  #|          i => params(kan_max(i, k)),
  #|          kan_max(phi, k),
  #|          index(k),
  #|          kan_i1,
  #|        ),
  #|      ])
  #|    },
  #|    phi,
  #|    y,
  #|  )
  #|}
  #|
  #|///|
  #|/// Transport along the parameters `ps` of `d`. With `indexed` the indices are
  #|/// moved along with them, and it goes through the constructors up to a
  #|/// `KTranspX`.
  #|fn kan_transp_data(
  #|  d : KanData,
  #|  ps : (Value) -> Array[Value] raise,
  #|  indexed : Bool,
  #|  phi : Value,
  #|  x0 : Value,
  #|) -> Value raise {
  #|  if kan_true(phi) {
  #|    return x0
  #|  }
  #|  let np = d.nparams
  #|  let ps1 = ps(kan_i1)
  #|  let from = (r : Value) => {
  #|    match r {
  #|      KI([]) => ps
  #|      _ => (i : Value) => ps(kan_max(i, r))
  #|    }
  #|  }
  #|  // indices at `r`, moved to `i1`
  #|  let to_end = (r : Value, ix : Array[Value]) => {
  #|    if indexed {
  #|      kan_move_all(d.indices, from(r), kan_max(phi, r), ix, kan_i1)
  #|    } else {
  #|      ix
  #|    }
  #|  }
  #|  match kan_view(x0) {
  #|    KTranspX(m, psi, y) => {
  #|      let ix = (k : Value) => kan_args(m(k))[np:].to_owned()
  #|      KTranspX(
  #|        k => KData(d, [..ps1, ..to_end(kan_i0, ix(k))]),
  #|        psi,
  #|        kan_transp_data(d, ps, indexed, phi, y),
  #|      )
  #|    }
  #|    KHComp(ty, sides, base) => {
  #|      let ix = kan_args(ty)[np:].to_owned()
  #|      let again = (y : Value) => kan_transp_data(d, ps, indexed, phi, y)
  #|      kan_hcomp(
  #|        KData(d, [..ps1, ..to_end(kan_i0, ix)]),
  #|        sides.map(s => {
  #|          let u = s.1
  #|          (s.0, (i : Value) => again(u(i)))
  #|        }),
  #|        again(base),
  #|      )
  #|    }
  #|    x => {
  #|      let (c, xs) = match kan_con(d, x) {
  #|        Some(r) => r
  #|        // a value without arguments that move
  #|        None => return x
  #|      }
  #|      let xs_at = (r : Value) => kan_move_all(c.tele, ps, phi, xs, r)
  #|      let base = kan_make(c, ps1, xs_at(kan_i1))
  #|      // the indices of `c` at `~k`, moved to `i1`: from those of `base` to
  #|      // those wanted
  #|      let q = (k : Value) => {
  #|        let r = kan_neg(k)
  #|        let ix = if indexed { (c.result)(ps(r), xs_at(r)) } else { [] }
  #|        KData(d, [..ps1, ..to_end(r, ix)])
  #|      }
  #|      let moves = indexed && c.result_moves
  #|      let faces = (c.faces)(ps(kan_i0), xs)
  #|      if faces.is_empty() {
  #|        return if moves { kan_transp_x(q, phi, base) } else { base }
  #|      }
  #|      // the boundary of `base` is that of the constructor transported
  #|      let sides : Array[(Value, (Value) -> Value raise)] = [(phi, _ => base)]
  #|      for n = 0; n < faces.length(); n = n + 1 {
  #|        sides.push(
  #|          (
  #|            faces[n].0,
  #|            k => {
  #|              let r = kan_neg(k)
  #|              let b = ((c.faces)(ps(r), xs_at(r))[n].1)()
  #|              kan_transp_data(d, from(r), indexed, kan_max(phi, r), b)
  #|            },
  #|          ),
  #|        )
  #|      }
  #|      if moves {
  #|        // composition in a line where only the indices vary
  #|        kan_hcomp(
  #|          q(kan_i1),
  #|          sides.map(s => {
  #|            let u = s.1
  #|            (
  #|              s.0,
  #|              (i : Value) => kan_transp_x(j => q(kan_max(i, j)), i, u(i)),
  #|            )
  #|          }),
  #|          kan_transp_x(q, kan_i0, base),
  #|        )
  #|      } else {
  #|        kan_hcomp(q(kan_i1), sides, base)
  #|      }
  #|    }
  #|  }
  #|}
  #|
  #|///|
  #|fn kan_transp_x(
  #|  l : (Value) -> Value raise,
  #|  phi : Value,
  #|  x : Value,
  #|) -> Value raise {
  #|  if kan_true(phi) || !kan_open(l(kan_dim(kan_fresh()))) {
  #|    x
  #|  } else {
  #|    KTranspX(l, phi, x)
  #|  }
  #|}
  #|
  #|// ---- composition ---------------------------------------------------------------
  #|
  #|///|
  #|/// Composition in a line of types.
  #|fn kan_comp(
  #|  a : (Value) -> Value raise,
  #|  sides : Array[(Value, (Value) -> Value raise)],
  #|  base : Value,
  #|) -> Value raise {
  #|  for s in sides {
  #|    if kan_true(s.0) {
  #|      return (s.1)(kan_i1)
  #|    }
  #|  }
  #|  kan_hcomp(
  #|    a(kan_i1),
  #|    sides.map(s => {
  #|      let u = s.1
  #|      (s.0, (i : Value) => kan_transp(j => a(kan_max(i, j)), i, u(i)))
  #|    }),
  #|    kan_transp(a, kan_i0, base),
  #|  )
  #|}
  #|
  #|///|
  #|/// Composition: `sides` are lines from `base`, each where its face is true.
  #|fn kan_hcomp(
  #|  ty : Value,
  #|  sides : Array[(Value, (Value) -> Value raise)],
  #|  base : Value,
  #|) -> Value raise {
  #|  for s in sides {
  #|    if kan_true(s.0) {
  #|      return (s.1)(kan_i1)
  #|    }
  #|  }
  #|  let sides = sides.filter(s => !kan_never(s.0))
  #|  // the sides, with `f` applied to each point
  #|  let map = (f : (Value) -> Value raise) => {
  #|    sides.map(s => {
  #|      let u = s.1
  #|      (s.0, (i : Value) => f(u(i)))
  #|    })
  #|  }
  #|  match kan_view(ty) {
  #|    KPi(_, b) =>
  #|      VFun(a => kan_hcomp(b(a), map(f => apply(f, a)), apply(base, a)))
  #|    KPath(l, x, y) =>
  #|      VFun(j => {
  #|        kan_hcomp(
  #|          l(j),
  #|          [..map(p => apply(p, j)), (kan_neg(j), _ => x), (j, _ => y)],
  #|          apply(base, j),
  #|        )
  #|      })
  #|    KRaises(a) => kan_hcomp(a, sides, base)
  #|    KU =>
  #|      kan_glue_ty(
  #|        base,
  #|        kan_any(sides),
  #|        kan_system(
  #|          sides.map(s => {
  #|            let u = s.1
  #|            (s.0, () => u(kan_i1))
  #|          }),
  #|        ),
  #|        kan_system(
  #|          sides.map(s => {
  #|            let u = s.1
  #|            (s.0, () => kan_from_line(VFun(i => u(kan_neg(i)))))
  #|          }),
  #|        ),
  #|      )
  #|    KGlue(a, psi, t, e) => {
  #|      // on `psi`: the composition in `T`, up to `r`
  #|      let top = (r : Value) => {
  #|        kan_hcomp(
  #|          apply(t, VUnit),
  #|          [
  #|            ..sides.map(s => {
  #|              let u = s.1
  #|              (s.0, (i : Value) => u(kan_min(r, i)))
  #|            }),
  #|            (kan_neg(r), _ => base),
  #|          ],
  #|          base,
  #|        )
  #|      }
  #|      kan_glue(
  #|        psi,
  #|        VFun(_ => top(kan_i1)),
  #|        kan_hcomp(
  #|          a,
  #|          [
  #|            ..map(g => kan_unglue(psi, e, kan_view(g))),
  #|            (psi, i => kan_equiv_fun(apply(e, VUnit), top(i))),
  #|          ],
  #|          kan_unglue(psi, e, kan_view(base)),
  #|        ),
  #|      )
  #|    }
  #|    KData(d, ps) as ty =>
  #|      if d.special {
  #|        KHComp(ty, sides, base)
  #|      } else if d.builtin {
  #|        match (ps, kan_view(base)) {
  #|          ([elem], VArr(xs)) if d.name == "Array" =>
  #|            VArr(
  #|              xs.mapi((k, x) => kan_hcomp(elem, map(v => kan_elem(k, v)), x)),
  #|            )
  #|          _ => base
  #|        }
  #|      } else {
  #|        let base = kan_view(base)
  #|        match kan_con(d, base) {
  #|          Some((c, xs)) if !xs.is_empty() =>
  #|            (c.make)(kan_comp_args(c.tele, ps, sides, xs))
  #|          _ => base
  #|        }
  #|      }
  #|    KU | KPoint => rt_fail("no composition of points of the interval")
  #|    ty => rt_fail("cannot compose in " + show_value(ty))
  #|  }
  #|}
  #|
  #|///|
  #|fn kan_any(sides : Array[(Value, (Value) -> Value raise)]) -> Value raise {
  #|  let mut phi = kan_i0
  #|  for s in sides {
  #|    phi = kan_max(phi, s.0)
  #|  }
  #|  phi
  #|}
  #|
  #|///|
  #|/// The composition of the arguments of a constructor.
  #|fn kan_comp_args(
  #|  t : KanTele,
  #|  ps : Array[Value],
  #|  sides : Array[(Value, (Value) -> Value raise)],
  #|  base : Array[Value],
  #|) -> Array[Value] raise {
  #|  // argument `k` up to `r`
  #|  fn one(k : Int, r : Value) -> Value raise {
  #|    let last = r is KI([[]])
  #|    let tube : Array[(Value, (Value) -> Value raise)] = sides.map(s => {
  #|      let u = s.1
  #|      (
  #|        s.0,
  #|        (i : Value) => kan_point(k, u(if last { i } else { kan_min(r, i) })),
  #|      )
  #|    })
  #|    if !last {
  #|      tube.push((kan_neg(r), _ => base[k]))
  #|    }
  #|    let ty = (i : Value) => {
  #|      let r2 = if last { i } else { kan_min(r, i) }
  #|      let before = Array::make(k, VType)
  #|      for m in t.uses[k] {
  #|        before[m] = one(m, r2)
  #|      }
  #|      (t.ty)(k, ps, before)
  #|    }
  #|    if t.uses[k].is_empty() {
  #|      kan_hcomp(ty(kan_i1), tube, base[k])
  #|    } else {
  #|      kan_comp(ty, tube, base[k])
  #|    }
  #|  }
  #|
  #|  let out : Array[Value] = []
  #|  for k = 0; k < base.length(); k = k + 1 {
  #|    out.push(one(k, kan_i1))
  #|  }
  #|  out
  #|}
  #|
  #|///|
  #|/// Transport in a line of Glue types (`A`, `phi`, `T`, `e` at each point).
  #|fn kan_transp_glue(
  #|  g : (Value) -> (Value, Value, Value, Value) raise,
  #|  psi : Value,
  #|  g0 : Value,
  #|) -> Value raise {
  #|  let d = kan_fresh()
  #|  let delta = kan_forall(d, g(kan_dim(d)).1)
  #|  let (_, phi0, _, e0) = g(kan_i0)
  #|  let (a1, phi1, t1, e1) = g(kan_i1)
  #|  let base = kan_unglue(phi0, e0, kan_view(g0))
  #|  // where the face is true along the whole line: the transport in `T`
  #|  let t_at = (r : Value) => {
  #|    kan_transp(
  #|      j => apply(g(kan_min(r, j)).2, VUnit),
  #|      kan_max(psi, kan_neg(r)),
  #|      g0,
  #|    )
  #|  }
  #|  let a = kan_comp(
  #|    i => g(i).0,
  #|    [
  #|      (psi, _ => base),
  #|      (delta, i => kan_equiv_fun(apply(g(i).3, VUnit), t_at(i))),
  #|    ],
  #|    base,
  #|  )
  #|  // where it is true at the end: a point of the fiber of `a`, given on `psi`
  #|  // and `delta`
  #|  let fiber = () => {
  #|    let e = apply(e1, VUnit)
  #|    let point = (x : Value) => kan_fiber_mk(x, VFun(_ => a))
  #|    let contr = apply(kan_point(1, e), a)
  #|    let to = (x : Value) => {
  #|      let p = apply(kan_point(1, contr), point(x))
  #|      (i : Value) => apply(p, i)
  #|    }
  #|    kan_hcomp(
  #|      kan_fiber(apply(t1, VUnit), a1, kan_point(0, e), a),
  #|      [(psi, i => to(g0)(i)), (delta, i => to(t_at(kan_i1))(i))],
  #|      kan_point(0, contr),
  #|    )
  #|  }
  #|  kan_glue(
  #|    phi1,
  #|    VFun(_ => kan_point(0, fiber())),
  #|    kan_hcomp(
  #|      a1,
  #|      [
  #|        (phi1, j => apply(kan_point(1, fiber()), kan_neg(j))),
  #|        (psi, _ => base),
  #|      ],
  #|      a,
  #|    ),
  #|  )
  #|}
  #|
  #|// ---- matching ------------------------------------------------------------------
  #|
  #|///|
  #|/// Match an index with its pattern, adding the values of the variables.
  #|fn kan_index(p : KanIdx, v : Value, out : Array[Value]) -> Bool raise {
  #|  match p {
  #|    KVar => {
  #|      out.push(v)
  #|      true
  #|    }
  #|    KAny => true
  #|    KLit(l) => value_eq(l, kan_view(v))
  #|    KZero => kan_view(v) is VNat(0N)
  #|    KSucc(q) =>
  #|      match kan_view(v) {
  #|        VNat(n) if n > 0N => kan_index(q, VNat(n - 1N), out)
  #|        _ => false
  #|      }
  #|    KCon(c, qs) =>
  #|      match con_decode(kan_view(v)) {
  #|        Some((c2, xs)) if c2 == c && xs.length() == qs.length() => {
  #|          for k = 0; k < qs.length(); k = k + 1 {
  #|            if !kan_index(qs[k], xs[k], out) {
  #|              return false
  #|            }
  #|          }
  #|          true
  #|        }
  #|        _ => false
  #|      }
  #|  }
  #|}
  #|
  #|///|
  #|/// A type in a match: a function of the variables of the indices, the
  #|/// scrutinee and the variables whose types depend on them (which are only
  #|/// computed when it uses them).
  #|type KanMotive = (
  #|  (Int) -> Value raise,
  #|  () -> Value raise,
  #|  (Int) -> Value raise,
  #|) -> Value raise
  #|
  #|///|
  #|/// A match on a datatype with indices or path constructors.
  #|struct KanCase {
  #|  nparams : Int
  #|  /// The patterns of the indices, over the variables `ys`.
  #|  idx : Array[KanIdx]
  #|  /// The type of the result is constant.
  #|  fixed : Bool
  #|  motive : KanMotive
  #|  /// The types of the variables `zs`.
  #|  deps : Array[KanMotive]
  #|  /// `branch(ys, x, c, zs)` matches the constructor `c` of `x`.
  #|  branch : (() -> Array[Value] raise, Value, Value, Array[Value]) -> Value raise
  #|}
  #|
  #|///|
  #|/// The variable `zs[m]` moved from `i1` to `r` along `ys` and `x`.
  #|fn kan_dep(
  #|  m : KanCase,
  #|  ys_at : (Value) -> Array[Value] raise,
  #|  x_at : (Value) -> Value raise,
  #|  phi : Value,
  #|  zs : Array[Value],
  #|  r : Value,
  #|  k : Int,
  #|) -> Value raise {
  #|  kan_transp(
  #|    j => {
  #|      let t = kan_max(r, kan_neg(j))
  #|      (m.deps[k])(
  #|        n => ys_at(t)[n],
  #|        () => x_at(t),
  #|        n => kan_dep(m, ys_at, x_at, phi, zs, t, n),
  #|      )
  #|    },
  #|    kan_max(r, phi),
  #|    zs[k],
  #|  )
  #|}
  #|
  #|///|
  #|/// (A program does not compute the indices `ys`, only types may need them.)
  #|fn kan_case(
  #|  m : KanCase,
  #|  ys : () -> Array[Value] raise,
  #|  x : Value,
  #|  zs : Array[Value],
  #|) -> Value raise {
  #|  match kan_view(x) {
  #|    KTranspX(l, phi, y) => {
  #|      let ys_of = (r : Value) => {
  #|        let out : Array[Value] = []
  #|        let ix = kan_args(kan_view(l(r)))
  #|        for k = 0; k < m.idx.length(); k = k + 1 {
  #|          if !kan_index(m.idx[k], ix[m.nparams + k], out) {
  #|            rt_fail(
  #|              "a match on an element transported along indices that do not fit its patterns: " +
  #|              show_value(ix[m.nparams + k]),
  #|            )
  #|          }
  #|        }
  #|        out
  #|      }
  #|      let x_at = (r : Value) => {
  #|        kan_transp_x(k => l(kan_min(r, k)), kan_max(phi, kan_neg(r)), y)
  #|      }
  #|      let z_at = (r : Value, k : Int) => {
  #|        kan_dep(m, ys_of, x_at, phi, zs, r, k)
  #|      }
  #|      let zs0 : Array[Value] = []
  #|      for k = 0; k < zs.length(); k = k + 1 {
  #|        zs0.push(z_at(kan_i0, k))
  #|      }
  #|      let start = kan_case(m, () => ys_of(kan_i0), y, zs0)
  #|      if m.fixed {
  #|        start
  #|      } else {
  #|        kan_transp(
  #|          j => {
  #|            (m.motive)(n => ys_of(j)[n], () => x_at(j), n => z_at(j, n))
  #|          },
  #|          phi,
  #|          start,
  #|        )
  #|      }
  #|    }
  #|    KHComp(ty, sides, base) => {
  #|      let x_at = (r : Value) => {
  #|        kan_hcomp(
  #|          ty,
  #|          [
  #|            ..sides.map(s => {
  #|              let u = s.1
  #|              (s.0, (i : Value) => u(kan_min(r, i)))
  #|            }),
  #|            (kan_neg(r), _ => base),
  #|          ],
  #|          base,
  #|        )
  #|      }
  #|      let z_at = (r : Value, k : Int) => {
  #|        kan_dep(m, _ => ys(), x_at, kan_i0, zs, r, k)
  #|      }
  #|      let zs_at = (r : Value) => {
  #|        let out : Array[Value] = []
  #|        for k = 0; k < zs.length(); k = k + 1 {
  #|          out.push(z_at(r, k))
  #|        }
  #|        out
  #|      }
  #|      let start = kan_case(m, ys, base, zs_at(kan_i0))
  #|      let tube : Array[(Value, (Value) -> Value raise)] = sides.map(s => {
  #|        let u = s.1
  #|        (s.0, (i : Value) => kan_case(m, ys, u(i), zs_at(i)))
  #|      })
  #|      let ty_at = (i : Value) => {
  #|        (m.motive)(n => ys()[n], () => x_at(i), n => z_at(i, n))
  #|      }
  #|      if m.fixed {
  #|        kan_hcomp(ty_at(kan_i1), tube, start)
  #|      } else {
  #|        kan_comp(ty_at, tube, start)
  #|      }
  #|    }
  #|    KHit(_, c) as x => (m.branch)(ys, x, c, zs)
  #|    x => (m.branch)(ys, x, x, zs)
  #|  }
  #|}
  #|
  #|///|
  #|/// The scrutinee of a match that has effects, which is not an eliminator: it
  #|/// has to be a constructor.
  #|fn kan_effects(v : Value) -> Value raise {
  #|  match kan_view(v) {
  #|    KTranspX(_, _, _) | KHComp(_, _, _) =>
  #|      rt_fail(
  #|        "a match with effects on an element transported along its indices",
  #|      )
  #|    v => v
  #|  }
  #|}
  #|
  #|// ---- the primitives of the language ----------------------------------------
  #|
  #|///|
  #|fn kan_line(l : Value) -> (Value) -> Value raise {
  #|  r => apply(l, r)
  #|}
  #|
  #|///|
  #|fn kan_path(l : Value, x : Value, y : Value) -> Value {
  #|  KPath(kan_line(l), x, y)
  #|}
  #|
  #|///|
  #|/// `[phi => u, ..rest]`
  #|fn kan_sys(phi : Value, u : Value, rest : Value) -> Value {
  #|  VFun(o => if kan_true(phi) { apply(u, o) } else { apply(rest, o) })
  #|}
  #|
  #|///|
  #|fn kan_tube(
  #|  phi : Value,
  #|  u : Value,
  #|) -> Array[(Value, (Value) -> Value raise)] {
  #|  [(phi, i => apply(apply(u, i), VUnit))]
  #|}
  #|
  #|///|
  #|fn kan_transp_p(
  #|  l : (Value) -> Value raise,
  #|  phi : Value,
  #|  x : Value,
  #|) -> Value raise {
  #|  match l(kan_i0) {
  #|    KData(d, _) =>
  #|      kan_transp_data(
  #|        d,
  #|        r => kan_args(l(r))[0:d.nparams].to_owned(),
  #|        true,
  #|        phi,
  #|        x,
  #|      )
  #|    ty => rt_fail("cannot transport along " + show_value(ty))
  #|  }
  #|}

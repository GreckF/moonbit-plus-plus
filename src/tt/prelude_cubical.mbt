///|
/// The Prelude of cubical type theory, checked after the Prelude (see
/// `check_package`). The constructions follow Cubical Agda's library.
let cubical_prelude_src : String =
  #|// ---- paths ----------------------------------------------------------
  #|
  #|fn[A : Type] Path(x : A, y : A) -> Type {
  #|  PathP((_) => A, x, y)
  #|}
  #|
  #|// an element of `A` defined where `phi` is true
  #|fn Partial(phi : I, A : Type) -> PreType {
  #|  (IsOne(phi)) -> A
  #|}
  #|
  #|fn[A : Type, x : A] Path::refl -> Path(x, x) {
  #|  (_) => x
  #|}
  #|
  #|fn[A : Type, x : A, y : A] Path::sym(p : Path(x, y)) -> Path(y, x) {
  #|  (i) => p(!i)
  #|}
  #|
  #|fn[A : Type, x : A, y : A, z : A] Path::trans(p : Path(x, y), q : Path(y, z)) -> Path(x, z) {
  #|  (i) => hcomp((j) => [i = i0 => x, i = i1 => q(j)], p(i))
  #|}
  #|
  #|fn[A : Type, B : Type, x : A, y : A] Path::cong(p : Path(x, y), f : (A) -> B) -> Path(f(x), f(y)) {
  #|  (i) => f(p(i))
  #|}
  #|
  #|// `cong` for a function with a dependent type
  #|fn[A : Type, B : (A) -> Type, x : A, y : A] Path::congd(p : Path(x, y), f : (a : A) -> B(a)) -> PathP((i) => B(p(i)), f(x), f(y)) {
  #|  (i) => f(p(i))
  #|}
  #|
  #|fn[A : Type, B : (A) -> Type, f : (a : A) -> B(a), g : (a : A) -> B(a)] Path::funext(h : (a : A) -> Path(f(a), g(a))) -> Path(f, g) {
  #|  (i) => (a) => h(a)(i)
  #|}
  #|
  #|fn[A : Type, B : Type] transport(p : Path(A, B), x : A) -> B {
  #|  transp((i) => p(i), i0, x)
  #|}
  #|
  #|// transport along a constant line is the identity, up to a path
  #|fn[A : Type] transport_refl(x : A) -> Path(transp((_) => A, i0, x), x) {
  #|  (i) => transp((_) => A, i, x)
  #|}
  #|
  #|fn[A : Type, x : A, y : A] Path::subst(p : Path(x, y), motive : (A) -> Type, px : motive(x)) -> motive(y) {
  #|  transp((i) => motive(p(i)), i0, px)
  #|}
  #|
  #|// path induction
  #|fn[A : Type, x : A, y : A] Path::j(p : Path(x, y), motive : (b : A, Path(x, b)) -> Type, d : motive(x, Path::refl)) -> motive(y, p) {
  #|  transp((i) => motive(p(i), (j) => p(i && j)), i0, d)
  #|}
  #|
  #|// the equations of the Prelude (`===`) and paths
  #|fn[A : Type, x : A, y : A] Path::from_id(p : x === y) -> Path(x, y) {
  #|  match p {
  #|    Refl => (_) => x
  #|  }
  #|}
  #|
  #|fn[A : Type, x : A, y : A] Path::to_id(p : Path(x, y)) -> x === y {
  #|  transp((i) => x === p(i), i0, Refl)
  #|}
  #|
  #|// ---- propositions, sets, contractible types ---------------------------
  #|
  #|fn IsProp(A : Type) -> Type {
  #|  (x : A, y : A) -> Path(x, y)
  #|}
  #|
  #|fn IsSet(A : Type) -> Type {
  #|  (x : A, y : A) -> IsProp(Path(x, y))
  #|}
  #|
  #|struct Contr(A : Type) {
  #|  center : A
  #|  paths : (y : A) -> Path(center, y)
  #|}
  #|
  #|// elements of a line of propositions are connected
  #|fn[B : (I) -> Type] IsProp::path(h : (i : I) -> IsProp(B(i)), x : B(i0), y : B(i1)) -> PathP(B, x, y) {
  #|  (i) => h(i)(transp((k) => B(i && k), !i, x), transp((k) => B(i || !k), i, y))(i)
  #|}
  #|
  #|// ---- equivalences ------------------------------------------------------
  #|
  #|struct Fiber(A : Type, B : Type, f : (A) -> B, y : B) {
  #|  point : A
  #|  path : Path(f(point), y)
  #|}
  #|
  #|fn[A : Type, B : Type] IsEquiv(f : (A) -> B) -> Type {
  #|  (y : B) -> Contr(Fiber(A, B, f, y))
  #|}
  #|
  #|struct Equiv(A : Type, B : Type) {
  #|  f : (A) -> B
  #|  is_equiv : (y : B) -> Contr(Fiber(A, B, f, y))
  #|}
  #|
  #|fn IsEquiv::id(A : Type) -> IsEquiv((x : A) => x) {
  #|  (y) => {
  #|    center: { point: y, path: (_) => y },
  #|    paths: (z) => (i) => { point: z.path(!i), path: (j) => z.path(!i || j) },
  #|  }
  #|}
  #|
  #|fn Equiv::id(A : Type) -> Equiv(A, A) {
  #|  { f: (x) => x, is_equiv: IsEquiv::id(A) }
  #|}
  #|
  #|// transport along a line of types is an equivalence
  #|fn Equiv::from_line(L : (I) -> Type) -> Equiv(L(i0), L(i1)) {
  #|  {
  #|    f: (x) => transp(L, i0, x),
  #|    is_equiv: transp((i) => IsEquiv((x : L(i0)) => transp((j) => L(i && j), !i, x)), i0, IsEquiv::id(L(i0))),
  #|  }
  #|}
  #|
  #|fn[A : Type, B : Type] Equiv::from_path(p : Path(A, B)) -> Equiv(A, B) {
  #|  Equiv::from_line((i) => p(i))
  #|}

///|
/// What needs `Glue`: univalence. Not with `#extension(set-level-cubical)`.
let univalence_src : String =
  #|// ---- being an equivalence is a proposition ----------------------------
  #|
  #|fn[A : Type, B : Type, f : (A) -> B] IsEquiv::is_prop(p : IsEquiv(f), q : IsEquiv(f)) -> Path(p, q) {
  #|  (i) => (y) => {
  #|    center: p(y).paths(q(y).center)(i),
  #|    paths: (w) => (j) => hcomp((k) => [
  #|      i = i0 => p(y).paths(w)(j),
  #|      i = i1 => q(y).paths(w)(j || !k),
  #|      j = i0 => p(y).paths(q(y).paths(w)(!k))(i),
  #|      j = i1 => w,
  #|    ], p(y).paths(w)(i || j)),
  #|  }
  #|}
  #|
  #|// equivalences with the same function are equal
  #|fn[A : Type, B : Type] Equiv::ext(d : Equiv(A, B), e : Equiv(A, B), h : Path(d.f, e.f)) -> Path(d, e) {
  #|  (i) => {
  #|    f: h(i),
  #|    is_equiv: IsProp::path[(i) => IsEquiv(h(i))]((i) => (p, q) => IsEquiv::is_prop(p, q), d.is_equiv, e.is_equiv)(i),
  #|  }
  #|}
  #|
  #|// ---- isomorphisms are equivalences -------------------------------------
  #|
  #|struct Iso(A : Type, B : Type) {
  #|  f : (A) -> B
  #|  g : (B) -> A
  #|  right : (y : B) -> Path(f(g(y)), y)
  #|  left : (x : A) -> Path(g(f(x)), x)
  #|}
  #|
  #|fn[A : Type, B : Type] Iso::side(s : Iso(A, B), y : B, x : A, p : Path(s.f(x), y), i : I, j : I) -> A {
  #|  hfill((k) => [i = i1 => s.left(x)(k), i = i0 => s.g(y)], s.g(p(!i)), j)
  #|}
  #|
  #|fn[A : Type, B : Type] Iso::bottom(s : Iso(A, B), y : B, x0 : A, x1 : A, p0 : Path(s.f(x0), y), p1 : Path(s.f(x1), y), i : I, j : I) -> A {
  #|  hfill((k) => [i = i1 => Iso::side(s, y, x1, p1, k, i1), i = i0 => Iso::side(s, y, x0, p0, k, i1)], s.g(y), j)
  #|}
  #|
  #|fn[A : Type, B : Type] Iso::square(s : Iso(A, B), y : B, x0 : A, x1 : A, p0 : Path(s.f(x0), y), p1 : Path(s.f(x1), y), i : I, j : I) -> A {
  #|  hcomp((k) => [
  #|    i = i1 => Iso::side(s, y, x1, p1, j, !k),
  #|    i = i0 => Iso::side(s, y, x0, p0, j, !k),
  #|    j = i1 => s.left(Iso::bottom(s, y, x0, x1, p0, p1, i, i1))(!k),
  #|    j = i0 => s.g(y),
  #|  ], Iso::bottom(s, y, x0, x1, p0, p1, i, j))
  #|}
  #|
  #|fn[A : Type, B : Type] Iso::fibers(s : Iso(A, B), y : B, x0 : A, x1 : A, p0 : Path(s.f(x0), y), p1 : Path(s.f(x1), y)) -> Path[Fiber(A, B, s.f, y)]({ point: x0, path: p0 }, { point: x1, path: p1 }) {
  #|  (i) => {
  #|    point: Iso::bottom(s, y, x0, x1, p0, p1, i, i1),
  #|    path: (j) => hcomp((k) => [
  #|      i = i1 => s.right(p1(j))(k),
  #|      i = i0 => s.right(p0(j))(k),
  #|      j = i0 => s.right(s.f(Iso::bottom(s, y, x0, x1, p0, p1, i, i1)))(k),
  #|      j = i1 => s.right(y)(k),
  #|    ], s.f(Iso::square(s, y, x0, x1, p0, p1, i, !j))),
  #|  }
  #|}
  #|
  #|fn[A : Type, B : Type] Equiv::from_iso(s : Iso(A, B)) -> Equiv(A, B) {
  #|  {
  #|    f: s.f,
  #|    is_equiv: (y) => {
  #|      center: { point: s.g(y), path: s.right(y) },
  #|      paths: (z) => Iso::fibers(s, y, s.g(y), z.point, s.right(y), z.path),
  #|    },
  #|  }
  #|}
  #|
  #|// ---- univalence ---------------------------------------------------------
  #|
  #|fn[A : Type, B : Type] Equiv::ua(e : Equiv(A, B)) -> Path(A, B) {
  #|  (i) => Glue(B, [i = i0 => (A, e), i = i1 => (B, Equiv::id(B))])
  #|}
  #|
  #|// transport along `ua(e)` applies `e`
  #|fn[A : Type, B : Type] Equiv::ua_beta(e : Equiv(A, B), x : A) -> Path(transport(Equiv::ua(e), x), e.f(x)) {
  #|  (i) => hfill((_) => [], hfill((_) => [], transp((_) => B, i, e.f(x)), !i), !i)
  #|}
  #|
  #|fn Equiv::ua_id(A : Type) -> Path(Equiv::ua(Equiv::id(A)), Path::refl) {
  #|  (i) => (j) => Glue(A, [i = i1 || j = i0 || j = i1 => (A, Equiv::id(A))])
  #|}
  #|
  #|fn[A : Type, B : Type] Equiv::ua_right(e : Equiv(A, B)) -> Path(Equiv::from_path(Equiv::ua(e)), e) {
  #|  Equiv::ext(Equiv::from_path(Equiv::ua(e)), e, (i) => (x) => Equiv::ua_beta(e, x)(i))
  #|}
  #|
  #|fn[A : Type, B : Type] Equiv::ua_left(p : Path(A, B)) -> Path(Equiv::ua(Equiv::from_path(p)), p) {
  #|  Path::j(
  #|    p,
  #|    (_, q) => Path(Equiv::ua(Equiv::from_path(q)), q),
  #|    Path::trans(
  #|      Path::cong(
  #|        Equiv::ext(Equiv::from_path(Path::refl), Equiv::id(A), (i) => (x) => transp((_) => A, i, x)),
  #|        (e) => Equiv::ua(e),
  #|      ),
  #|      Equiv::ua_id(A),
  #|    ),
  #|  )
  #|}
  #|
  #|// the univalence axiom: paths between types are equivalences
  #|fn Equiv::univalence(A : Type, B : Type) -> Equiv(Path(A, B), Equiv(A, B)) {
  #|  Equiv::from_iso({
  #|    f: (p) => Equiv::from_path(p),
  #|    g: (e) => Equiv::ua(e),
  #|    right: (e) => Equiv::ua_right(e),
  #|    left: (p) => Equiv::ua_left(p),
  #|  })
  #|}

///|
/// With `#extension(set-level-cubical)`: paths are proofs of equations.
let sets_src : String =
  #|// paths with the same ends are equal: they are at both ends of a
  #|// dimension, so everywhere (boundary separation)
  #|fn[A : Type, x : A, y : A] Path::uip(p : Path(x, y), q : Path(x, y)) -> Path(p, q) {
  #|  (_) => p
  #|}
  #|
  #|fn IsSet::all(A : Type) -> IsSet(A) {
  #|  (x, y) => (p, q) => Path::uip(p, q)
  #|}

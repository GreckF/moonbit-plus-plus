///|
/// Cubical type theory (`#extension(cubical)`) and its set-level variant
/// (doc/mbtpp/cubical.md).

///|
fn cubical(src : String) -> String {
  @mbtpp.check_source("t.mbtpp", "#extension(cubical)\n" + src)
}

///|
fn sets(src : String) -> String {
  @mbtpp.check_source("t.mbtpp", "#extension(set-level-cubical)\n" + src)
}

///|
test "cubical: paths, composition, extension and Glue types" {
  inspect(
    cubical(
      (
        #|// de Morgan laws hold by definition
        #|fn dm(i : I, j : I) -> Path(!(i && !j), !i || j) {
        #|  (_) => !i || j
        #|}
        #|
        #|fn[A : Type, x : A, y : A] twice(p : Path(x, y)) -> Path(p.sym().sym(), p) {
        #|  (_) => p
        #|}
        #|
        #|// eta for paths and for structs
        #|fn[A : Type, x : A, y : A] eta(p : Path(x, y)) -> Path(p, (i) => p(i)) {
        #|  (_) => p
        #|}
        #|
        #|fn[A : Type, B : Type] eta_equiv(e : Equiv(A, B)) -> Path(e, { f: e.f, is_equiv: e.is_equiv }) {
        #|  (_) => e
        #|}
        #|
        #|fn[A : Type, B : (A) -> Type, f : (x : A) -> B(x), g : (x : A) -> B(x)] ext(h : (x : A) -> Path(f(x), g(x))) -> Path(f, g) {
        #|  (i, x) => h(x, i)
        #|}
        #|
        #|// composition, filling
        #|fn[A : Type, x : A, y : A] trans_refl(p : Path(x, y)) -> Path(p, p.trans(Path::refl)) {
        #|  (j) => (i) => hfill((_) => [i = i0 => x, i = i1 => y], p(i), j)
        #|}
        #|
        #|fn[A : (I) -> Type, x : A(i0)] filler(u : (i : I) -> A(i)) -> PathP(A, x, comp((i) => A(i), (_) => [], x)) {
        #|  (i) => fill((i) => A(i), (_) => [], x, i)
        #|}
        #|
        #|fn[A : Type, x : A, y : A, z : A] square(p : Path(x, y), q : Path(x, z)) -> Path(y, z) {
        #|  (i) => comp((_) => A, (j) => [i = i0 => p(j), i = i1 => q(j)], x)
        #|}
        #|
        #|// extension types
        #|fn[A : Type, x : A, y : A] ends(p : Path(x, y), i : I) -> Extension(A, i || !i, [i = i0 => x, i = i1 => y]) {
        #|  inS(p(i))
        #|}
        #|
        #|fn[A : Type, x : A, y : A] back(e : (i : I) -> Extension(A, i || !i, [i = i0 => x, i = i1 => y])) -> Path(x, y) {
        #|  (i) => outS(e(i))
        #|}
        #|
        #|// Glue
        #|fn[A : Type, B : Type] to_ua(e : Equiv(A, B), x : A) -> PathP((i) => Equiv::ua(e)(i), x, e.f(x)) {
        #|  (i) => glue([i = i0 => x, i = i1 => e.f(x)], e.f(x))
        #|}
        #|
        #|fn[A : Type, B : Type] from_ua(e : Equiv(A, B), i : I, g : Equiv::ua(e)(i)) -> B {
        #|  unglue(g)
        #|}
        #|
        #|// transport computes by the type
        #|fn[A : Type, B : (A) -> Type, x : A, y : A] at_sigma(p : Path(x, y), b : B(x)) -> Path(transp((i) => (B(p(i)), Int), i0, (b, 3)).1, 3) {
        #|  (_) => 3
        #|}
        #|
        #|struct Pointed {
        #|  Carrier : Type
        #|  point : Carrier
        #|}
        #|
        #|fn[A : Type, B : Type] pointed(e : Equiv(A, B), a : A) -> Path({ Carrier: A, point: a }, { Carrier: B, point: e.f(a) }) {
        #|  (i) => { Carrier: Equiv::ua(e)(i), point: to_ua(e, a)(i) }
        #|}
        #|
        #|// J on refl is the identity up to a path
        #|fn[A : Type, x : A] j_refl(M : (y : A, Path(x, y)) -> Type, d : M(x, Path::refl)) -> Path(d, Path::j(Path::refl, M, d)) {
        #|  (i) => transp((_) => M(x, Path::refl), !i, d)
        #|}
      ),
    ),
    content="ok",
  )
}

///|
test "cubical: univalence, and it computes" {
  inspect(
    cubical(
      (
        #|fn univalence(A : Type, B : Type) -> Equiv(Path(A, B), Equiv(A, B)) {
        #|  Equiv::univalence(A, B)
        #|}
        #|
        #|// the equivalence is `Equiv::from_path`
        #|fn same(A : Type, B : Type) -> Path((p : Path(A, B)) => Equiv::univalence(A, B).f(p), (p) => Equiv::from_path(p)) {
        #|  (_) => (p) => Equiv::from_path(p)
        #|}
        #|
        #|let not_iso : Iso(Bool, Bool) = {
        #|  f: (b) => not(b),
        #|  g: (b) => not(b),
        #|  right: (b) => match b { true => (_) => true; false => (_) => false },
        #|  left: (b) => match b { true => (_) => true; false => (_) => false },
        #|}
        #|
        #|let not_path : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(not_iso))
        #|
        #|let c1 : Path(transport(not_path, true), false) = (_) => false
        #|let c2 : Path(transport(not_path.sym(), true), false) = (_) => false
        #|let c3 : Path(transport(not_path.trans(not_path), true), true) = (_) => true
        #|
        #|// through the inverse of univalence
        #|let found : Path(Bool, Bool) = Equiv::univalence(Bool, Bool).is_equiv(Equiv::from_iso(not_iso)).center.point
        #|let c4 : Path(transport(found, true), false) = (_) => false
        #|
        #|// functions, pairs, options, lists, arrays along `not_path`
        #|let c5 : Path(transp((i) => (not_path(i)) -> not_path(i), i0, (b : Bool) => b && true)(true), true) = (_) => true
        #|let c6 : Path(transp((i) => Option[not_path(i)], i0, Some(true)), Some(false)) = (_) => Some(false)
        #|let c7 : Path(transp((i) => List[not_path(i)], i0, Cons(true, Cons(false, Nil))), Cons(false, Cons(true, Nil))) = (_) => Cons(false, Cons(true, Nil))
        #|
        #|// `Bool` is not a proposition, so `Type` is not a set
        #|fn differ(p : Path(true, false)) -> Path(0, 1) {
        #|  Path::cong(p, (b) => if b { 0 } else { 1 })
        #|}
        #|
        #|fn type_not_set(h : IsSet(Type)) -> Path(true, false) {
        #|  (i) => transport(h(Bool, Bool)(Path::refl, not_path)(i), true)
        #|}
      ),
    ),
    content="ok",
  )
}

///|
test "cubical: higher inductive types" {
  inspect(
    cubical(
      (
        #|enum Circle {
        #|  Base
        #|  Loop : Path(Circle::Base, Circle::Base)
        #|}
        #|
        #|enum Susp(A : Type) {
        #|  North
        #|  South
        #|  Merid(a : A) : Path(Susp::North, Susp::South)
        #|}
        #|
        #|enum Trunc(A : Type) {
        #|  In(A)
        #|  Squash(x : Trunc(A), y : Trunc(A)) : Path(x, y)
        #|}
        #|
        #|enum Torus {
        #|  Pt
        #|  LineA : Path(Torus::Pt, Torus::Pt)
        #|  LineB : Path(Torus::Pt, Torus::Pt)
        #|  Surf : PathP((i) => Path(Torus::LineA(i), Torus::LineA(i)), Torus::LineB, Torus::LineB)
        #|}
        #|
        #|fn to_torus(c : Circle, d : Circle) -> Torus {
        #|  match (c, d) {
        #|    (Base, Base) => Pt
        #|    (Loop(i), Base) => LineA(i)
        #|    (Base, Loop(j)) => LineB(j)
        #|    (Loop(i), Loop(j)) => Surf(i, j)
        #|  }
        #|}
        #|
        #|fn from_torus(t : Torus) -> (Circle, Circle) {
        #|  match t {
        #|    Pt => (Base, Base)
        #|    LineA(i) => (Loop(i), Base)
        #|    LineB(j) => (Base, Loop(j))
        #|    Surf(i, j) => (Loop(i), Loop(j))
        #|  }
        #|}
        #|
        #|fn to_from(t : Torus) -> Path(to_torus(from_torus(t).0, from_torus(t).1), t) {
        #|  match t {
        #|    Pt => (_) => Pt
        #|    LineA(i) => (_) => LineA(i)
        #|    LineB(j) => (_) => LineB(j)
        #|    Surf(i, j) => (_) => Surf(i, j)
        #|  }
        #|}
        #|
        #|fn[A : Type] trunc_prop(x : Trunc(A), y : Trunc(A)) -> Path(x, y) {
        #|  Trunc::Squash(x, y)
        #|}
        #|
        #|fn[A : Type, B : Type] trunc_rec(h : IsProp(B), f : (A) -> B, t : Trunc(A)) -> B {
        #|  match t {
        #|    In(a) => f(a)
        #|    Squash(x, y, i) => h(trunc_rec(h, f, x), trunc_rec(h, f, y))(i)
        #|  }
        #|}
        #|
        #|fn flip(b : Bool) -> Bool { not(b) }
        #|
        #|let flip_iso : Iso(Bool, Bool) = {
        #|  f: flip, g: flip,
        #|  right: (b) => match b { true => (_) => true; false => (_) => false },
        #|  left: (b) => match b { true => (_) => true; false => (_) => false },
        #|}
        #|
        #|fn cover(c : Circle) -> Type {
        #|  match c {
        #|    Base => Bool
        #|    Loop(i) => Equiv::ua(Equiv::from_iso(flip_iso))(i)
        #|  }
        #|}
        #|
        #|let t1 : Path(transp((i) => cover(Circle::Loop(i)), i0, true), false) = (_) => false
      ),
    ),
    content="ok",
  )
}

///|
test "cubical: quotients, suspensions, function extensionality from the interval" {
  inspect(
    cubical(
      (
        #|enum Quot(A : Type, R : (A, A) -> Type) {
        #|  Cls(a : A)
        #|  Eq(a : A, b : A, r : R(a, b)) : Path(Quot::Cls(a), Quot::Cls(b))
        #|  Trunc(x : Quot(A, R), y : Quot(A, R), p : Path(x, y), q : Path(x, y)) : Path(p, q)
        #|}
        #|fn[A : Type, R : (A, A) -> Type, B : Type] rec(s : IsSet(B), f : (A) -> B, h : (a : A, b : A, R(a, b)) -> Path(f(a), f(b)), q : Quot(A, R)) -> B {
        #|  match q {
        #|    Cls(a) => f(a)
        #|    Eq(a, b, r, i) => h(a, b, r)(i)
        #|    Trunc(x, y, p, q, i, j) => s(rec(s, f, h, x), rec(s, f, h, y))((k) => rec(s, f, h, p(k)), (k) => rec(s, f, h, q(k)))(i)(j)
        #|  }
        #|}
        #|
        #|enum Susp(A : Type) {
        #|  North
        #|  South
        #|  Merid(a : A) : Path(Susp::North, Susp::South)
        #|}
        #|
        #|enum Circle {
        #|  Base
        #|  Loop : Path(Circle::Base, Circle::Base)
        #|}
        #|
        #|// the boundary is checked where all arguments are known
        #|fn to(x : Susp(Bool)) -> Circle {
        #|  match x {
        #|    North => Base
        #|    South => Base
        #|    Merid(true, i) => Loop(i)
        #|    Merid(false, _) => Base
        #|  }
        #|}
        #|
        #|fn from(c : Circle) -> Susp(Bool) {
        #|  match c {
        #|    Base => North
        #|    Loop(i) => Path::trans(Susp::Merid(true), Path::sym(Susp::Merid(false)))(i)
        #|  }
        #|}
        #|
        #|enum Interval {
        #|  Zero
        #|  One
        #|  Seg : Path(Interval::Zero, Interval::One)
        #|}
        #|
        #|fn contr(x : Interval) -> Path(Interval::Zero, x) {
        #|  match x {
        #|    Zero => (_) => Zero
        #|    One => Interval::Seg
        #|    Seg(i) => (j) => Seg(i && j)
        #|  }
        #|}
        #|
        #|// function extensionality from the interval type
        #|fn[A : Type, B : Type, f : (A) -> B, g : (A) -> B] between(h : (x : A) -> Path(f(x), g(x)), t : Interval, x : A) -> B {
        #|  match t {
        #|    Zero => f(x)
        #|    One => g(x)
        #|    Seg(i) => h(x)(i)
        #|  }
        #|}
        #|
        #|fn[A : Type, B : Type, f : (A) -> B, g : (A) -> B] ext(h : (x : A) -> Path(f(x), g(x))) -> Path(f, g) {
        #|  (i) => (x) => between(h, Seg(i), x)
        #|}
        #|
        #|// the multiplication of the circle
        #|fn around(c : Circle) -> Path(c, c) {
        #|  match c {
        #|    Base => Circle::Loop
        #|    Loop(i) =>
        #|      (j) => hcomp((k) => [
        #|        i = i0 => Loop(j || !k),
        #|        i = i1 => Loop(j && k),
        #|        j = i0 => Loop(i || !k),
        #|        j = i1 => Loop(i && k),
        #|      ], Base)
        #|  }
        #|}
        #|
        #|fn mul(a : Circle, b : Circle) -> Circle {
        #|  match a {
        #|    Base => b
        #|    Loop(i) => around(b)(i)
        #|  }
        #|}
      ),
    ),
    content="ok",
  )
}

///|
test "cubical: matching on indexed types computes on transpX" {
  inspect(
    cubical(
      (
        #|enum Vec[A] : Nat -> Type {
        #|  Nil : Vec[A](Z)
        #|  Cons[n : Nat](x : A, xs : Vec[A](n)) : Vec[A](S(n))
        #|}
        #|
        #|enum Fin : Nat -> Type {
        #|  FZ[n : Nat] : Fin(S(n))
        #|  FS[n : Nat](i : Fin(n)) : Fin(S(n))
        #|}
        #|
        #|fn[A, n : Nat] head(v : Vec[A](S(n))) -> A {
        #|  match v {
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|
        #|fn[A, n : Nat] tail(v : Vec[A](S(n))) -> Vec[A](n) {
        #|  match v {
        #|    Cons(_, xs) => xs
        #|  }
        #|}
        #|
        #|fn[n : Nat] sum(v : Vec[Int](n)) -> Int {
        #|  match v {
        #|    Nil => 0
        #|    Cons(x, xs) => x + sum(xs)
        #|  }
        #|}
        #|
        #|fn[A, B, n : Nat] zip(v : Vec[A](n), w : Vec[B](n)) -> Vec[(A, B)](n) {
        #|  match (v, w) {
        #|    (Nil, Nil) => Nil
        #|    (Cons(x, xs), Cons(y, ys)) => Cons((x, y), zip(xs, ys))
        #|  }
        #|}
        #|
        #|fn[A, n : Nat] at(v : Vec[A](n), i : Fin(n)) -> A {
        #|  match (v, i) {
        #|    (Cons(x, _), FZ) => x
        #|    (Cons(_, xs), FS(j)) => at(xs, j)
        #|  }
        #|}
        #|
        #|fn[A : Type, x : A, y : A, z : A] trans(p : x === y, q : y === z) -> x === z {
        #|  match p {
        #|    Refl => q
        #|  }
        #|}
        #|
        #|fn plus_zero(n : Nat) -> Path(n + Z, n) {
        #|  match n {
        #|    Z => (_) => Z
        #|    S(m) => (i) => S(plus_zero(m)(i))
        #|  }
        #|}
        #|
        #|let v3 : Vec[Int](3) = Cons(1, Cons(2, Cons(3, Nil)))
        #|let w3 : Vec[Int](3) = transp((i) => Vec[Int](plus_zero(3)(i)), i0, v3)
        #|let two : Fin(3) = transp((i) => Fin(plus_zero(3)(i)), i0, FS(FS(FZ)))
        #|
        #|// matching computes on `transpX`
        #|let c1 : Path(sum(w3), 6) = (_) => 6
        #|let c2 : Path(head(tail(w3)), 2) = (_) => 2
        #|let c3 : Path(at(w3, two), 3) = (_) => 3
        #|let c4 : Path(at(zip(v3, w3), two), (3, 3)) = (_) => (3, 3)
        #|
        #|// constructors are injective: also along an unknown path of indices
        #|fn[a : Nat, b : Nat] inj(p : S(a) === S(b)) -> a === b {
        #|  match p {
        #|    Refl => Refl
        #|  }
        #|}
        #|
        #|fn[a : Nat] absurd(p : Z === S(a)) -> Int {
        #|  match p {}
        #|}
        #|
        #|fn[n : Nat] pred(x : Fin(S(S(n)))) -> Fin(S(n)) {
        #|  match x {
        #|    FZ => FZ
        #|    FS(i) => i
        #|  }
        #|}
        #|
        #|fn[n : Nat] num(x : Fin(n)) -> Nat {
        #|  match x {
        #|    FZ => Z
        #|    FS(i) => S(num(i))
        #|  }
        #|}
        #|
        #|fn[a : Nat, b : Nat] along(q : Path(S(S(S(a))), S(S(b)))) -> Path(num(pred(transp((j) => Fin(q(j)), i0, FS(FS(FZ[a]))))), 1) {
        #|  (_) => 1
        #|}
        #|
        #|fn[a : Nat, b : Nat] along_vec(q : Path(S(a), S(b)), v : Vec[Int](a)) -> Path(head(transp((j) => Vec[Int](q(j)), i0, Cons(5, v))), 5) {
        #|  (_) => 5
        #|}
        #|
        #|// other proofs of `===` than `Refl`
        #|fn[A : Type, x : A, y : A] to_path(p : x === y) -> Path(x, y) {
        #|  match p {
        #|    Refl => (_) => x
        #|  }
        #|}
        #|let c5 : Path(to_path(Path::to_id(plus_zero(2)))(i1), 2) = (_) => 2
        #|
        #|lemma plus_zero_id : forall n : Nat, n + Z === n = proof {
        #|  intros n
        #|  destruct n
        #|  rfl
        #|  rewrite plus_zero_id(n_0)
        #|  rfl
        #|}
        #|
        #|fn dec(x : (Int, String), y : (Int, String)) -> Dec[x === y] {
        #|  DecEq::deq(x, y)
        #|}
      ),
    ),
    content="ok",
  )
}

///|
test "cubical: winding numbers of the circle" {
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|
        #|enum Z2 { Pos(Nat); NegSuc(Nat) }
        #|fn suc(x : Z2) -> Z2 { match x { Pos(n) => Pos(S(n)); NegSuc(Z) => Pos(Z); NegSuc(S(n)) => NegSuc(n) } }
        #|fn pred(x : Z2) -> Z2 { match x { Pos(Z) => NegSuc(Z); Pos(S(n)) => Pos(n); NegSuc(n) => NegSuc(S(n)) } }
        #|let suc_iso : Iso(Z2, Z2) = {
        #|  f: suc, g: pred,
        #|  right: (x) => match x { Pos(Z) => (_) => Pos(Z); Pos(S(n)) => (_) => Pos(S(n)); NegSuc(n) => (_) => NegSuc(n) },
        #|  left: (x) => match x { Pos(n) => (_) => Pos(n); NegSuc(Z) => (_) => NegSuc(Z); NegSuc(S(n)) => (_) => NegSuc(S(n)) },
        #|}
        #|fn cover(c : Circle) -> Type { match c { Base => Z2; Loop(i) => Equiv::ua(Equiv::from_iso(suc_iso))(i) } }
        #|fn winding(p : Path(Circle::Base, Circle::Base)) -> Z2 { transp((i) => cover(p(i)), i0, Pos(Z)) }
        #|let lp : Path(Circle::Base, Circle::Base) = Circle::Loop
        #|fn show(x : Z2) -> String { match x { Pos(n) => n.to_string(); NegSuc(n) => "-" + S(n).to_string() } }
        #|fn main {
        #|  println(show(winding(lp.trans(lp).trans(lp))))
        #|  println(show(winding(lp.sym().trans(lp.sym()))))
        #|  let mut s = 0
        #|  for i in 0..<10 { s = s + i }
        #|  println(s)
        #|}
      ),
    ),
    content=(
      #|3
      #|-2
      #|45
      #|
    ),
  )
}

///|
test "cubical: programs with transport are run" {
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|fn flip_iso() -> Iso(Bool, Bool) {
        #|  { f: (b) => not(b), g: (b) => not(b),
        #|    right: (b) => match b { true => (_) => true; false => (_) => false },
        #|    left: (b) => match b { true => (_) => true; false => (_) => false } }
        #|}
        #|let flip : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(flip_iso()))
        #|suberror Bad {
        #|  Bad(Int)
        #|}
        #|fn risky(b : Bool) -> Int raise Bad { if b { raise Bad::Bad(3) } else { 4 } }
        #|fn main {
        #|  println(transport(flip, true))
        #|  println(transport(flip.sym(), transport(flip, true)))
        #|  let xs = [1, 2, 3]
        #|  xs.push(4)
        #|  let ys = transport((i) => Array[flip(i)], [true, false])
        #|  println(ys)
        #|  // functions along a path of types
        #|  let f = transp((i) => (flip(i)) -> flip(i), i0, (b : Bool) => b && true)
        #|  println((f(true), f(false)))
        #|  println(transport((i) => (flip(i), Int), (true, 3)))
        #|  println(xs)
        #|  try { println(risky(transport(flip, false))) } catch { Bad(n) => println("caught \{n}") }
        #|  println("end \{transport(flip, false)}")
        #|  let z = transport(flip, false)
        #|  if z { abort("boom") }
        #|}
      ),
    ),
    content=(
      #|false
      #|true
      #|[false, true]
      #|(true, false)
      #|(false, 3)
      #|[1, 2, 3, 4]
      #|caught 3
      #|end true
      #|runtime error: boom
    ),
  )
}

///|
test "cubical: programs without transport are run by the interpreter" {
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|enum Vec[A] : Nat -> Type {
        #|  Nil : Vec[A](Z)
        #|  Cons[n : Nat](x : A, xs : Vec[A](n)) : Vec[A](S(n))
        #|}
        #|fn[n : Nat] sum(v : Vec[Int](n)) -> Int {
        #|  match v { Nil => 0; Cons(x, xs) => x + sum(xs) }
        #|}
        #|let v3 : Vec[Int](3) = Cons(1, Cons(2, Cons(3, Nil)))
        #|fn main {
        #|  println(sum(v3))
        #|  let mut s = 0
        #|  for i in 0..<10 { s = s + i }
        #|  println(s)
        #|}
      ),
    ),
    content=(
      #|6
      #|45
      #|
    ),
  )
}

///|
test "set-level cubical: boundary separation" {
  inspect(
    sets(
      (
        #|fn[A : Type, x : A] uip(p : x === x) -> p === Refl {
        #|  match p { Refl => Refl }
        #|}
        #|fn[A : Type, x : A, y : A] sep(p : Path(x, y), q : Path(x, y)) -> p === q { Refl }
        #|fn[A : Type, x : A] coe_id(a : A) -> transp((_) => A, i0, a) === a { Refl }
        #|fn[A : Type, B : Type] coe_prf(p : Path(A, B), q : Path(A, B), a : A) -> transport(p, a) === transport(q, a) { Refl }
        #|fn[A : Type, x : A, y : A, z : A, w : A] assoc(p : Path(x, y), q : Path(y, z), r : Path(z, w)) -> Path(p.trans(q).trans(r), p.trans(q.trans(r))) { (_) => p.trans(q).trans(r) }
        #|enum Vec[A] : Nat -> Type { Nil : Vec[A](Z); Cons[n : Nat](x : A, xs : Vec[A](n)) : Vec[A](S(n)) }
        #|fn[A : Type, n : Nat] hd(v : Vec[A](S(n))) -> A { match v { Cons(x, _) => x } }
        #|enum Quot(A : Type, R : (A, A) -> Type) {
        #|  Cls(A)
        #|  Eq(a : A, b : A, r : R(a, b)) : Path(Quot::Cls(a), Quot::Cls(b))
        #|}
        #|fn[A : Type, R : (A, A) -> Type, B : Type] lift(f : (A) -> B, h : (a : A, b : A, R(a, b)) -> Path(f(a), f(b)), q : Quot(A, R)) -> B {
        #|  match q { Cls(a) => f(a); Eq(a, b, r, i) => h(a, b, r)(i) }
        #|}
      ),
    ),
    content="ok",
  )
}

///|
test "cubical: no K rule" {
  inspect(
    cubical(
      (
        #|fn[A : Type, x : A] uip(p : x === x) -> p === Refl {
        #|  match p {
        #|    Refl => Refl
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:3:3: error: cannot match on a value of type x === x without the K rule: the index x is also in its parameters. Its indices must be distinct variables or constructors applied to such; generalize them with `match e as x in T return R`
    ),
  )
}

///|
test "cubical: no K rule in tactics" {
  inspect(
    cubical(
      (
        #|lemma uip : forall A : Type, forall x : A, forall p : x === x, p === Refl = proof {
        #|  intros A x p
        #|  destruct p
        #|  rfl
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:3: error: cannot match on a value of type x === x without the K rule: the index x is also in its parameters. Its indices must be distinct variables or constructors applied to such; generalize them with `match e as x in T return R`
    ),
  )
}

///|
test "cubical: no proof irrelevance" {
  inspect(
    cubical(
      (
        #|fn[P : Prop] irr(p : P, q : P) -> Path(p, q) { (_) => p }
      ),
    ),
    content=(
      #|t.mbtpp:2:48: error: this path does not have the expected end at _ = i1:
      #|  expected: q
      #|  actual:   p
    ),
  )
}

///|
test "cubical: no uniqueness of paths" {
  inspect(
    cubical(
      (
        #|fn[A : Type, x : A, y : A] sep(p : Path(x, y), q : Path(x, y)) -> Path(p, q) { (_) => p }
      ),
    ),
    content=(
      #|t.mbtpp:2:80: error: this path does not have the expected end at _ = i1:
      #|  expected: q
      #|  actual:   p
    ),
  )
}

///|
test "cubical: transport along a constant line is not the identity by definition" {
  inspect(
    cubical(
      (
        #|fn[A : Type] coe_id(a : A) -> Path(transp((_) => A, i0, a), a) { (_) => a }
      ),
    ),
    content=(
      #|t.mbtpp:2:66: error: this path does not have the expected end at _ = i0:
      #|  expected: transp((_) => A, i0, a)
      #|  actual:   a
    ),
  )
}

///|
test "cubical: a line of types must be constant where transp is the identity" {
  inspect(
    cubical(
      (
        #|fn[A : Type, B : Type] f(p : Path(A, B), i : I, a : A) -> B { transp((j) => p(j), i, a) }
      ),
    ),
    content=(
      #|t.mbtpp:2:63: error: transp: the line of types is not constant when i = i1: (j) => p(j)
    ),
  )
}

///|
test "cubical: the clauses of a system must agree" {
  inspect(
    cubical(
      (
        #|fn[A : Type, x : A, y : A] f(i : I) -> Partial(i || !i, A) { [i = i0 => x, i = i1 => y] }
        #|fn[A : Type, x : A, y : A] g(i : I, j : I) -> Partial(i || j, A) { [i = i1 => x, j = i1 => y] }
      ),
    ),
    content=(
      #|t.mbtpp:3:68: error: the clauses of the system disagree when i = i1 && j = i1:
      #|  x
      #|  is not
      #|  y
    ),
  )
}

///|
test "cubical: a partial element must be defined everywhere it should" {
  inspect(
    cubical(
      (
        #|fn[A : Type, x : A, y : A] f(i : I) -> Partial(i || !i, A) { [i = i0 => x] }
      ),
    ),
    content=(
      #|t.mbtpp:2:62: error: this system is defined when i = i0, but it should be when i = i1 || i = i0
    ),
  )
}

///|
test "cubical: paths have a direction" {
  inspect(
    cubical(
      (
        #|fn[A : Type, x : A, y : A] f(p : Path(x, y)) -> Path(y, x) { p }
      ),
    ),
    content=(
      #|t.mbtpp:2:62: error: type mismatch
      #|  expected: Path(y, x)
      #|  actual:   Path(x, y)
    ),
  )
}

///|
test "cubical: the interval is not Bool" {
  inspect(
    cubical(
      (
        #|fn f(i : I) -> Bool { match i { _ => true } }
        #|fn g(i : I) -> Bool { i }
      ),
    ),
    content=(
      #|t.mbtpp:3:23: error: type mismatch
      #|  expected: Bool
      #|  actual:   I
    ),
  )
}

///|
test "cubical: functions respect path constructors" {
  inspect(
    cubical(
      (
        #|enum Circle {
        #|  Base
        #|  Loop : Path(Circle::Base, Circle::Base)
        #|}
        #|
        #|fn bad(c : Circle) -> Bool {
        #|  match c {
        #|    Base => true
        #|    Loop(i) => false
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:8:3: error: the case of Loop(i) does not agree with its boundary when i = i0:
      #|  expected: true
      #|  actual:   false
    ),
  )
}

///|
test "cubical: path constructors must be matched" {
  inspect(
    cubical(
      (
        #|enum Susp(A : Type) {
        #|  North
        #|  South
        #|  Merid(a : A) : Path(Susp::North, Susp::South)
        #|}
        #|
        #|fn bad(c : Susp(Bool)) -> Bool {
        #|  match c {
        #|    North => true
        #|    South => false
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:9:3: error: match is not exhaustive; missing case(s):
      #|  Merid(_, _)
    ),
  )
}

///|
test "cubical: patterns of points do not respect paths" {
  inspect(
    cubical(
      (
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn f(c : Circle) -> Bool { c is Base }
      ),
    ),
    content=(
      #|t.mbtpp:3:30: error: the case of Loop(i) does not agree with its boundary when i = i0:
      #|  expected: true
      #|  actual:   false
    ),
  )
}

///|
test "cubical: matches on higher inductive types are pure" {
  inspect(
    cubical(
      (
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn f(c : Circle) -> Bool { guard c is Base else { return false }; true }
      ),
    ),
    content=(
      #|t.mbtpp:3:36: error: a match on a type with path constructors must be pure: without errors, effects or mutable variables
    ),
  )
}

///|
test "cubical: higher inductive constructors are not injective" {
  inspect(
    cubical(
      (
        #|enum Tr(A : Type) { In(A); Sq(x : Tr(A), y : Tr(A)) : Path(x, y) }
        #|fn f(a : Bool, b : Bool, p : Tr::In(a) === Tr::In(b)) -> a === b { match p { Refl => Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:3:68: error: cannot match on a value of type In(a) === In(b) without the K rule: the index In(b) is not a variable. Its indices must be distinct variables or constructors applied to such; generalize them with `match e as x in T return R`
    ),
  )
}

///|
test "cubical: higher inductive constructors are not disjoint" {
  inspect(
    cubical(
      (
        #|enum Int2 { Pos(Nat); Neg(Nat); Zero : Path(Int2::Pos(Z), Int2::Neg(Z)) }
        #|fn f(p : Int2::Pos(Z) === Int2::Neg(Z)) -> Int { match p { } }
      ),
    ),
    content=(
      #|t.mbtpp:3:50: error: cannot match on a value of type Pos(0) === Neg(0) without the K rule: the index Neg(0) is not a variable. Its indices must be distinct variables or constructors applied to such; generalize them with `match e as x in T return R`
    ),
  )
}

///|
test "cubical: no eliminations of propositions into types" {
  inspect(
    cubical(
      (
        #|enum Or(A : Prop, B : Prop) : Prop { L(a : A); R(b : B) }
        #|fn[A : Prop, B : Prop] f(o : Or(A, B)) -> Bool { match o { L(_) => true; R(_) => false } }
      ),
    ),
    content=(
      #|t.mbtpp:3:50: error: cannot eliminate a proof of Or into a type that is not a proposition
    ),
  )
}

///|
test "set-level cubical: no Glue in the set-level theory" {
  inspect(
    sets(
      (
        #|fn f(A : Type) -> Type { Glue(A, []) }
      ),
    ),
    content=(
      #|t.mbtpp:2:26: error: there are no Glue types with #extension(set-level-cubical): univalence contradicts the uniqueness of identity proofs
    ),
  )
}

///|
test "extensions: unknown" {
  inspect(
    @mbtpp.check_source(
      "t.mbtpp",
      (
        #|#extension(foo)
        #|let a : Int = 1
      ),
    ),
    content=(
      #|t.mbtpp:1:12: error: unknown extension foo (the extensions are cubical, set-level-cubical, safe and its checks: positivity, termination, purity, type-in-type, axioms)
    ),
  )
}

///|
test "extensions: only one level" {
  inspect(
    @mbtpp.check_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|#extension(set-level-cubical)
        #|let a : Int = 1
      ),
    ),
    content=(
      #|t.mbtpp:2:12: error: the extensions cubical and set-level-cubical cannot be used together
    ),
  )
}

///|
test "extensions: at the top of the file" {
  inspect(
    @mbtpp.check_source(
      "t.mbtpp",
      (
        #|let a : Int = 1
        #|
        #|#extension(cubical)
      ),
    ),
    content=(
      #|t.mbtpp:3:1: parse error: #extension(..) must come before the declarations of the file
    ),
  )
}

///|
test "extensions: needed for paths" {
  inspect(
    @mbtpp.check_source(
      "t.mbtpp",
      (
        #|fn[A : Type] f(x : A) -> Path(x, x) {
        #|  (_) => x
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:1:26: error: unknown name Path (for cubical type theory, put `#extension(cubical)` at the top of the file)
    ),
  )
}

///|
test "cubical: derive(DecEq) without the K rule" {
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|enum Shape {
        #|  Rect(Int, Int, Bool)
        #|  Dot
        #|  Many(List[Int], Int)
        #|} derive(DecEq)
        #|
        #|struct P {
        #|  x : Int
        #|  y : String
        #|} derive(DecEq)
        #|
        #|fn main {
        #|  println(DecEq::deq(Rect(1, 2, true), Rect(1, 2, true)) is Yes(_))
        #|  println(DecEq::deq(Rect(1, 2, true), Rect(1, 3, true)) is Yes(_))
        #|}
      ),
    ),
    content=(
      #|true
      #|false
      #|
    ),
  )
}

///|
test "cubical: a program with transport makes each call once, in order" {
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|fn f(n : Int) -> Int {
        #|  println("f\{n}")
        #|  n + 1
        #|}
        #|
        #|fn g(k : Int) -> Int {
        #|  let x = f(k)
        #|  x + x
        #|}
        #|
        #|fn main {
        #|  println(transp((_) => Int, i0, 1))
        #|  println(g(1))
        #|  let xs = [f(2)]
        #|  xs.push(transp((_) => Int, i0, 9))
        #|  for x in xs {
        #|    println(x)
        #|  }
        #|  println(DecEq::deq((1 : Int), 1) is Yes(_))
        #|  println(xs)
        #|  println("a".hash())
        #|}
      ),
    ),
    content=(
      #|1
      #|f1
      #|4
      #|f2
      #|3
      #|9
      #|true
      #|[3, 9]
      #|97
      #|
    ),
  )
}

///|
test "cubical: rewrite" {
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|lemma pz(n : Nat) -> n + 0 === n {
        #|  match n {
        #|    Z => Refl
        #|    S(k) => Id::cong(S, pz(k))
        #|  }
        #|}
        #|
        #|lemma q(m : Nat) -> m + 0 === m {
        #|  proof {
        #|    rewrite pz(m)
        #|    rfl
        #|  }
        #|}
        #|
        #|fn f(n : Nat, m : Nat, p : n === m) -> Nat {
        #|  match p {
        #|    Refl => S(n)
        #|  }
        #|}
        #|
        #|fn main {
        #|  println(transp((_) => Int, i0, 1))
        #|  println(f(2, 2, q(2)))
        #|}
      ),
    ),
    content=(
      #|1
      #|3
      #|
    ),
  )
}

///|
test "cubical: the expected type gives the parameters of a path constructor" {
  inspect(
    cubical(
      (
        #|enum Quotient(A : Type, R : (A, A) -> Type) {
        #|  Class(a : A)
        #|  Equal(a : A, b : A, r : R(a, b)) : Path(Quotient::Class(a), Quotient::Class(b))
        #|}
        #|
        #|fn Any(a : Nat, b : Nat) -> Type {
        #|  Path(a, a)
        #|}
        #|
        #|fn p(r : Any(3, 5)) -> Path[Quotient(Nat, Any)](Quotient::Class(3), Quotient::Class(5)) {
        #|  Quotient::Equal(3, 5, r)
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "cubical: the evaluator computes values and constants once" {
  // `flip` is transported along `ua`; each use of `x` in `twice` would double
  // the work without sharing
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|#extension(cubical)
        #|fn neg(b : Bool) -> Bool {
        #|  !b
        #|}
        #|
        #|fn neg_neg(b : Bool) -> Path(neg(neg(b)), b) {
        #|  match b {
        #|    true => Path::refl
        #|    false => Path::refl
        #|  }
        #|}
        #|
        #|let iso : Iso(Bool, Bool) = {
        #|  f: neg,
        #|  g: neg,
        #|  right: neg_neg,
        #|  left: neg_neg,
        #|}
        #|
        #|let flip : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(iso))
        #|
        #|fn twice(x : Bool) -> Bool {
        #|  let y = transport(flip, x)
        #|  match y {
        #|    true => !y
        #|    false => !y && !y
        #|  }
        #|}
        #|
        #|fn times(n : Nat, x : Bool) -> Bool {
        #|  match n {
        #|    Z => x
        #|    S(m) => twice(times(m, x))
        #|  }
        #|}
        #|
        #|let log : Array[Int] = []
        #|
        #|fn main {
        #|  println(times(40, true))
        #|  log.push(1)
        #|  log.push(2)
        #|  println(log.length())
        #|}
      ),
    ),
    content=(
      #|true
      #|2
      #|
    ),
  )
}

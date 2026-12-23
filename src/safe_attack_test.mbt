///|
/// Programs that proved `False` in safe mode: each of them was accepted once
/// (doc/mbtpp/safe.md).

///|
fn attack(name : String, src : String) -> String {
  @mbtpp.check_source("t.mbtpp", "#extension(" + name + ")\n" + src)
}

///|
/// Two proofs are equal, so an equation between constructors of a `Prop` (or of
/// a higher inductive type, which has paths between them) says nothing about
/// their arguments, and an occurs check does not refute it.
test "safe, attack: the constructors of a proposition are neither disjoint nor injective" {
  inspect(
    attack(
      "safe",
      (
        #|enum D : Prop { C(b : Bool) }
        #|lemma inj(e : D::C(true) === D::C(false)) -> False { match e { } }
        #|lemma bad() -> False { inj(Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:3:54: error: match is not exhaustive; missing case(s):
      #|  e
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn pred(n : Nat) -> Nat { match n { Z => Z
        #| S(k) => k } }
        #|lemma no(x : Nat, e : x === S(pred(x))) -> False { match e { } }
        #|lemma bad() -> False { no(S(Z), Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:4:52: error: match is not exhaustive; missing case(s):
      #|  e
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|fn pred(n : Nat) -> Nat { match n { Z => Z
        #| S(k) => k } }
        #|lemma no(x : Nat, e : x === S(pred(x))) -> False { match e { } }
        #|lemma bad() -> False { no(S(Z), Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:4:52: error: match is not exhaustive; missing case(s):
      #|  e
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum D : Prop { C(P : Prop) }
        #|fn p2b(p : Prop) -> D { D::C(p) }
        #|lemma inj(p : Prop, q : Prop, e : p2b(p) === p2b(q)) -> p === q { match e { Refl => Refl } }
        #|fn b2p(d : D) -> Prop { (p : Prop) -> (p2b(p) === d) -> p }
        #|fn cast(p : Prop, q : Prop, e : p === q, y : q) -> p { match e { Refl => y } }
        #|lemma p2p1(p : Prop, h : b2p(p2b(p))) -> p { h(p)(Refl) }
        #|lemma p2p2(p : Prop, x : p) -> b2p(p2b(p)) { (q) => (e) => cast(q, p, inj(q, p, e), x) }
        #|
        #|let V : Prop = (a : Prop) -> (((a) -> D) -> (a) -> D) -> (a) -> D
        #|let U : Prop = (V) -> D
        #|fn sb(z : V) -> V { (a) => (r) => (x) => r(z(a)(r))(x) }
        #|fn le(i : (U) -> D) -> (U) -> D { (x) => x((a) => (r) => (y) => i((v) => sb(v)(a)(r)(y))) }
        #|fn induct(i : (U) -> D) -> Prop { (x : U) -> (b2p(le(i)(x))) -> b2p(i(x)) }
        #|let WF : U = (z) => p2b(induct(z(U)((i) => le(i))))
        #|fn next(x : U) -> U { (v) => sb(v)(U)((i) => le(i))(x) }
        #|fn J(x : U) -> Prop { ((i : (U) -> D) -> (b2p(le(i)(x))) -> b2p(i(next(x)))) -> False }
        #|lemma omega(i : (U) -> D, y : induct(i)) -> b2p(i(WF)) {
        #|  y(WF)(p2p2(induct((x) => i(next(x))), (x) => (h0) => y(next(x))(h0)))
        #|}
        #|lemma lemma1() -> induct((u) => p2b(J(u))) {
        #|  (x) => (p) => p2p2(J(x), (q) => p2p1(J(next(x)), q((u) => p2b(J(u)))(p))((i) => q((y) => i(next(y)))))
        #|}
        #|lemma lemma2(x : (i : (U) -> D) -> (induct(i)) -> b2p(i(WF))) -> False {
        #|  p2p1(J(WF), x((u) => p2b(J(u)))(lemma1()))((i) => (h0) => x((y) => i(next(y)))(p2p1(induct((y) => i(next(y))), h0)))
        #|}
        #|lemma bad() -> False { lemma2((i) => (y) => omega(i, y)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:77: error: cannot decide whether Refl matches p2b(p) === p2b(q) (C(q) = C(p)); use `match e as x in T return R`
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Tr { Inc(Bool)
        #| Sq(x : Tr, y : Tr) : Path(x, y) }
        #|lemma no(e : Tr::Inc(true) === Tr::Inc(false)) -> False { match e { } }
        #|lemma bad() -> False { no(Path::to_id(Tr::Sq(Inc(true), Inc(false)))) }
      ),
    ),
    content=(
      #|t.mbtpp:4:59: error: match is not exhaustive; missing case(s):
      #|  e
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Seg { L
        #| R
        #| Sg : Path(Seg::L, Seg::R) }
        #|enum D : (Seg) -> Type { DL : D(L) }
        #|fn t() -> D(R) { transp((i) => D(Seg::Sg(i)), i0, DL) }
        #|fn no(d : D(R)) -> False { match d { } }
        #|lemma bad() -> False { no(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:7:28: error: match is not exhaustive; missing case(s):
      #|  d
    ),
  )
}

///|
/// `(P : Prop) -> ..` in a constructor of a `Prop` can be applied to the
/// proposition itself, which gives back the whole proof.
test "safe, attack: a function in a proof is not smaller than the proof" {
  inspect(
    attack(
      "safe",
      (
        #|enum Q : Prop { Mk(A : Prop, f : (A) -> Q) }
        #|enum IsSelf : (Q) -> Prop { Self : IsSelf(Q::Mk(Q, x => x)) }
        #|lemma loop1(q : Q, h : IsSelf(q)) -> False {
        #|  match q { Mk(a, f) => match h { Self => loop1(f(Q::Mk(Q, x => x)), Self) } }
        #|}
        #|lemma bad() -> False { loop1(Q::Mk(Q, x => x), Self) }
      ),
    ),
    content=(
      #|t.mbtpp:5:56: error: type mismatch
      #|  expected: a
      #|  actual:   Q
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Q : Prop { Mk(A : Prop, f : (A) -> Q) }
        #|enum IsSelf : (Q) -> Prop { Self : IsSelf(Q::Mk(Q, x => x)) }
        #|lemma loop1(q : Q, h : IsSelf(q)) -> False {
        #|  match q { Mk(a, f) => match h { Self => loop1(f(Q::Mk(Q, x => x)), Self) } }
        #|}
        #|lemma bad() -> False { loop1(Q::Mk(Q, x => x), Self) }
      ),
    ),
    content=(
      #|t.mbtpp:5:35: error: cannot decide whether Self matches IsSelf(Mk(a, f)) (Mk(a, f) = Mk(Q, (x) => x)); use `match e as x in T return R`
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Q : Prop { Mk(A : Prop, f : (A) -> Q) }
        #|enum IsSelf : (Q) -> Prop { Self : IsSelf(Q::Mk(Q, x => x)) }
        #|lemma loop1(q : Q, h : IsSelf(q)) -> False {
        #|  match q { Mk(a, f) => match h { Self => loop1(f(Q::Mk(Q, x => x)), Self) } }
        #|}
        #|lemma bad() -> False { loop1(Q::Mk(Q, x => x), Self) }
      ),
    ),
    content=(
      #|t.mbtpp:5:35: error: cannot decide whether Self matches IsSelf(Mk(a, f)) (Mk(a, f) = Mk(Q, (x) => x)); use `match e as x in T return R`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Bad : Prop { Mk(f : (P : Prop) -> (P) -> P) }
        #|lemma lp(b : Bad) -> False { match b { Mk(f) => lp(f(Bad)(b)) } }
        #|lemma no() -> False { lp(Mk((P) => (x) => x)) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, attack: `catch` does not look into proofs" {
  inspect(
    attack(
      "safe",
      (
        #|enum Or2 : Prop { L; R }
        #|suberror Er { Er(Or2) }
        #|fn g(p : Or2) -> Bool { try { raise Er(p) } catch { Er(L) => true
        #| Er(R) => false } }
        #|lemma eq(p : Or2, q : Or2) -> g(p) === g(q) { Refl }
        #|lemma no(e : true === false) -> False { match e { } }
        #|lemma f() -> False { no(eq(L, R)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:56: error: cannot eliminate a proof of Or2 into a type that is not a proposition
    ),
  )
}

///|
/// The type checker would use one and the program the other.
test "safe, attack: a function cannot have the name of a field" {
  inspect(
    attack(
      "safe",
      (
        #|struct L { next : Nat }
        #|fn L::next(self : L) -> L { self }
        #|fn loop1(x : L) -> False { loop1(L::next(x)) }
        #|lemma bad() -> False { loop1({ next: 0 }) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: L::next is already the name of a field: the function needs another name
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct L { next : Nat }
        #|fn L::next(self : L) -> L { self }
        #|fn loop1(x : L) -> False { loop1(L::next(x)) }
        #|lemma bad() -> False { loop1({ next: 0 }) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: L::next is already the name of a field: the function needs another name
    ),
  )
}

///|
/// Literals and primitives are elements of them.
test "safe, attack: builtin types are not declared again" {
  inspect(
    attack(
      "safe",
      (
        #|enum Unit { A
        #| B }
        #|struct P2 { a : Unit; b : Unit; p : a === b }
        #|effect G { ctl Get() -> Unit }
        #|fn two() -> P2!G { { a: perform Get(), b: perform Get(), p: Refl } }
        #|fn bad() -> P2 { let mut n = 0
        #|  try { two() } catch { Get() => { n = n + 1
        #|    resume(if n == 1 { Unit::A } else { Unit::B }) } } }
        #|lemma pr(i : P2) -> i.a === i.b { i.p }
        #|lemma l() -> Unit::A === Unit::B { pr(bad()) }
        #|lemma no(e : Unit::A === Unit::B) -> False { match e { } }
        #|lemma f() -> False { no(l()) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: Unit is built into the language, and cannot be declared again
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Error { }
        #|fn bad() -> Error { abort("") }
        #|lemma f() -> False { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: Error is built into the language, and cannot be declared again
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Json { }
        #|fn bad() -> Json { abort("") }
        #|lemma f() -> False { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: Json is built into the language, and cannot be declared again
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Int { }
        #|fn no(x : Int) -> False { match x { } }
        #|lemma bad() -> False { no(5) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: Int is built into the language, and cannot be declared again
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Eqq[T](x : T) : (y : T) -> Prop { Rfl : Eqq[T](x)(x) }
        #|enum Id { MkId(a : Int, b : Int, p : Eqq(a)(b)) }
        #|effect G { ctl Get() -> Int }
        #|fn two() -> Id!G { MkId(perform Get(), perform Get(), Rfl) }
        #|fn bad() -> Id { let mut n = 0
        #|  try { two() } catch { Get() => { n = n + 1
        #|    resume(n) } } }
        #|fn P1(i : Id) -> Prop { match i { MkId(a, b, _) => Eqq(a)(b) } }
        #|lemma pr(i : Id) -> P1(i) { match i { MkId(a, b, p) => p } }
        #|lemma l() -> Eqq(1)(2) { pr(bad()) }
        #|lemma no(e : Eqq(1)(2)) -> False { match e { } }
        #|lemma f() -> False { no(l()) }
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in two: type mismatch
      #|  expected: Eqq[Int](<unknown G::Get(%cap:G, ())>, <unknown G::Get(%cap:G, ())>)
      #|  actual:   Eqq[Int](G::Get(%cap:G, ()), G::Get(%cap:G, ()))
      #|hint: <unknown e> is what `e` gives when it runs, which types cannot say; `let x = e` gives it a name
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Empty { }
        #|fn el(x : Empty) -> False { match x { } }
        #|struct Equiv(A : Type, B : Type) { f : (A) -> B }
        #|fn pt(A : Type) -> Path(A, Unit) { (i) => Glue(Unit, [i = i0 => (A, { f: (_) => () }), i = i1 => (Unit, { f: (x) => x })]) }
        #|fn to(x : Unit) -> Empty { transp((i) => pt(Empty)(!i), i0, x) }
        #|lemma bad() -> False { el(to(())) }
      ),
    ),
    content=(
      #|t.mbtpp:5:43: error: Glue needs the type Equiv of the Prelude, which is replaced here
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Empty { }
        #|struct Equiv(A : Type, B : Type) { f : (A) -> B }
        #|fn pt(A : Type) -> Path(A, Unit) { (i) => Glue(Unit, [i = i0 => (A, { f: (_) => () }), i = i1 => (Unit, { f: (x) => x })]) }
        #|fn to(x : Unit) -> Empty { transp((i) => pt(Empty)(!i), i0, x) }
        #|lemma bad() -> False { match to(()) { } }
      ),
    ),
    content=(
      #|t.mbtpp:4:43: error: Glue needs the type Equiv of the Prelude, which is replaced here
    ),
  )
}

///|
/// `Int::eq_sound` is about the `Int::op_equal` of the Prelude.
test "safe, attack: a replaced function of the Prelude does not change its axioms" {
  inspect(
    attack(
      "safe",
      (
        #|fn Int::op_equal(self : Int, other : Int) -> Bool { true }
        #|lemma ax() -> 0 === 1 { Int::eq_sound(Refl) }
        #|lemma no(e : 0 === 1) -> False { match e { } }
        #|lemma bad() -> False { no(ax()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:39: error: type mismatch
      #|  expected: Int::op_equal$prelude(0, 1) === true
      #|  actual:   ?872(_) === ?872(_)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn Int::op_equal(self : Int, other : Int) -> Bool { true }
        #|lemma ax() -> 0 === 1 { Int::eq_sound(Refl) }
        #|fn T(n : Int) -> Prop { match n { 0 => 0 === 0
        #| _ => False } }
        #|lemma bad() -> False { Id::subst_prop(ax(), T, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:3:39: error: type mismatch
      #|  expected: Int::op_equal$prelude(0, 1) === true
      #|  actual:   ?1136(_) === ?1136(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn[T] physical_equal(a : T, b : T) -> Bool { true }
        #|lemma ax() -> 0 === 1 { physical_equal_sound(Refl) }
        #|lemma no(e : 0 === 1) -> False { match e { } }
        #|lemma bad() -> False { no(ax()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:46: error: type mismatch
      #|  expected: physical_equal$prelude(0, 1) === true
      #|  actual:   ?874(_) === ?874(_)
    ),
  )
}

///|
test "safe, attack: errors that are not caught" {
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|suberror Er { Er(b : Bool, p : b === true) }
        #|fn f() -> Empty { try { raise Er(true, Refl) } catch { Er(false, p) => match p { } } }
        #|fn el(e : Empty) -> False { match e { } }
        #|lemma bad() -> False { el(f()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:19: error: this `try` does not catch every error of type Er, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E1 { E1 }
        #|suberror E2 { E2(False) }
        #|lemma bad() -> False { try { raise E1 } catch { E2(p) => p } }
      ),
    ),
    content=(
      #|t.mbtpp:4:24: error: this `try` does not catch every error of type E1, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|suberror E1 { E1 }
        #|suberror E2 { E2(False) }
        #|fn f1(u : Unit) -> Empty raise E1 { raise E1 }
        #|fn g(f : (Unit) -> Empty raise E2) -> Empty { try { f(()) } catch { E2(p) => absurd(p) } }
        #|fn el(e : Empty) -> False { match e { } }
        #|lemma bad() -> False { el(g(f1)) }
        #|fn main { let _ = g(f1)
        #| println("unreachable") }
      ),
    ),
    content=(
      #|t.mbtpp:8:29: error: type mismatch
      #|  expected: (Unit) -> Empty raise E2
      #|  actual:   (u : Unit) -> Empty raise E1
    ),
  )
}

///|
/// The interval, `IsOne`, partial elements and extensions are not fibrant.
test "safe, attack: types without transport" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn X(i : I) -> Type { Extension(Nat, i, [i = i1 => 0]) }
        #|fn x0() -> X(i0) { inS(5) }
        #|fn g(i : I) -> X(i) { transp((k) => X(i && k), !i, x0()) }
        #|fn h(i : I) -> Nat { outS(g(i)) }
        #|fn T(n : Nat) -> Type { match n { Z => Empty
        #| S(_) => Unit } }
        #|enum Empty { }
        #|fn el(e : Empty) -> False { match e { } }
        #|lemma bad() -> False { el(transp((i) => T(h(i)), i0, ())) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in X: type mismatch
      #|  expected: Type
      #|  actual:   PreType
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|fn X(i : I) -> Type { Extension(Nat, i, [i = i1 => 0]) }
        #|fn x0() -> X(i0) { inS(5) }
        #|fn g(i : I) -> X(i) { transp((k) => X(i && k), !i, x0()) }
        #|fn h(i : I) -> Nat { outS(g(i)) }
        #|fn T(n : Nat) -> Type { match n { Z => Empty
        #| S(_) => Unit } }
        #|enum Empty { }
        #|fn el(e : Empty) -> False { match e { } }
        #|lemma bad() -> False { el(transp((i) => T(h(i)), i0, ())) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in X: type mismatch
      #|  expected: Type
      #|  actual:   PreType
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Empty { }
        #|fn T(b : Bool) -> Type { match b { true => Unit
        #| false => Empty } }
        #|fn el(e : Empty) -> False { match e { } }
        #|fn ex(e : Empty) -> Path(true, false) { match e { } }
        #|fn a2() -> (IsOne(i0)) -> Empty { [] }
        #|fn y(o : IsOne(i1)) -> IsOne(i0) { transp((i) => IsOne(!i), i0, o) }
        #|fn tb(j : I) -> Partial(i1, Bool) { (o) => ex(a2()(y(o)))(j) }
        #|fn p(k : I) -> Bool { hfill(tb, true, k) }
        #|lemma bad() -> False { el(transp((k) => T(p(k)), i0, ())) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in y: a path, a transport or a composition has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Empty { }
        #|fn T(b : Bool) -> Type { match b { true => Unit
        #| false => Empty } }
        #|fn el(e : Empty) -> False { match e { } }
        #|fn ex(e : Empty) -> Path(true, false) { match e { } }
        #|fn a2() -> (IsOne(i0)) -> Empty { [] }
        #|fn a1() -> (IsOne(i1)) -> Empty { transp((i) => (IsOne(i)) -> Empty, i0, a2()) }
        #|fn tb(j : I) -> Partial(i1, Bool) { (o) => ex(a1()(o))(j) }
        #|fn p(k : I) -> Bool { hfill(tb, true, k) }
        #|lemma bad() -> False { el(transp((k) => T(p(k)), i0, ())) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in a1: a path, a transport or a composition has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Empty { }
        #|fn T(b : Bool) -> Type { match b { true => Unit
        #| false => Empty } }
        #|fn el(e : Empty) -> False { match e { } }
        #|fn ex(e : Empty) -> Path(true, false) { match e { } }
        #|fn a2() -> (IsOne(i0)) -> Empty { [] }
        #|fn a1() -> (IsOne(i1)) -> Empty { transp((i) => (IsOne(i)) -> Empty, i0, a2()) }
        #|fn tb(j : I) -> Partial(i1, Bool) { (o) => ex(a1()(o))(j) }
        #|fn p(k : I) -> Bool { hfill(tb, true, k) }
        #|lemma bad() -> False { el(transp((k) => T(p(k)), i0, ())) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in a1: a path, a transport or a composition has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Iv { Zero; One; Seg : Path(Iv::Zero, Iv::One) }
        #|fn f(x : Iv) -> I { match x { Zero => i0; One => i1; Seg(i) => i } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in f: a match on a higher inductive type has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum C { K(i : I) }
      ),
    ),
    content=(
      #|t.mbtpp:2:10: error: in C::K: an argument of C::K has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Q(A : Type) { In(a : A); Eq(a : A, b : A) : Path(Q::In(a), Q::In(b)) }
        #|struct S(f : (I) -> Int) { n : Int }
        #|fn[A : Type] m(q : Q(A)) -> Q(A) { match q { In(a) => In(a); Eq(a, b, i) => Eq(a, b, i) } }
        #|fn b(x : Bool) -> I { match x { true => i1; false => i0 } }
        #|fn[A : Type] g(q : Q(A), i : I) -> Partial(i, Int) { match q { _ => (_) => 1 } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// With `Prop : Type`, `Big` would be small and have as many loops as there
/// are propositions; they are in `Prop`, as all equations are.
test "safe, attack: in cubical type theory `Prop` is in `Type(1)`" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Big : Type { N; S; Mer(P : Prop) : Path(Big::N, Big::S) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in Big: the universe level 1 is not below 0: the constructor Mer takes P : Prop, which is in Type(1), so Big cannot be in Type
      #|hint: `enum D : .. -> Type(1)` declares a datatype of that universe
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Big { N; S; Mer(P : Prop) : Path(Big::N, Big::S) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Big { N; S; Mer(P : Prop) : Path(Big::N, Big::S) }
        #|let P : Type(1) = Prop
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Such types are only given to functions.
test "safe: `PreType`" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn P(i : I) -> PreType { IsOne(i) }
        #|fn both(i : I, j : I, A : Type) -> PreType { (Partial(i, A)) -> Partial(j, A) }
        #|fn use(A : Type, i : I, f : both(i, i, A), u : Partial(i, A)) -> Partial(i, A) { f(u) }
        #|fn line(A : Type, f : (I) -> A) -> Path(f(i0), f(i1)) { (i) => f(i) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn f(A : PreType) -> Int { 0 }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in f: `PreType` can only be the result of a function, not the type of a parameter
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct S { i : I; n : Int }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in S::mk: an argument of S::mk has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "cubical",
      (
        #|fn P(i : I) -> PreType { IsOne(i) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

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
      #|t.mbtpp:5:55: error: type mismatch
      #|  expected: Eqq[Int](%mcall(G::Get(%cap:G, ())), %mcall(G::Get(%cap:G, ())))
      #|  actual:   Eqq[?863(%cap:G, _)](?864(%cap:G, _), ?864(%cap:G, _))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  // `two` is wrong without the rest
  inspect(
    attack(
      "safe",
      (
        #|enum Eqq[T](x : T) : (y : T) -> Prop { Rfl : Eqq[T](x)(x) }
        #|enum Id { MkId(a : Int, b : Int, p : Eqq(a)(b)) }
        #|effect G { ctl Get() -> Int }
        #|fn two() -> Id!G { MkId(perform Get(), perform Get(), Rfl) }
      ),
    ),
    content=(
      #|t.mbtpp:5:55: error: type mismatch
      #|  expected: Eqq[Int](%mcall(G::Get(%cap:G, ())), %mcall(G::Get(%cap:G, ())))
      #|  actual:   Eqq[?863(%cap:G, _)](?864(%cap:G, _), ?864(%cap:G, _))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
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
      #|  actual:   ?864(_) === ?864(_)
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
      #|  actual:   ?1128(_) === ?1128(_)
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
      #|t.mbtpp:3:1: error: in f: a match on a higher inductive type or on a type with indices has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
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

///|
/// A path of `ua` says that the type of a part is the type of the whole, so in
/// `cubical` a part only counts as smaller if its type says less (Agda's
/// `--cubical-compatible`, issues 1023 and 1264).
test "safe, attack: termination across a path between types" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum W { I2(f : (False) -> W) }
        #|let iso : Iso(W, (False) -> W) = {
        #|  f: (w) => match w { I2(f) => f },
        #|  g: (f) => W::I2(f),
        #|  right: (f) => (_) => f,
        #|  left: (w) => match w { I2(f) => (_) => W::I2(f) },
        #|}
        #|enum IsW : Type -> Type(1) { Is : IsW(W) }
        #|fn eq() -> IsW((False) -> W) {
        #|  transp((i) => IsW(Equiv::ua(Equiv::from_iso(iso))(i)), i0, Is)
        #|}
        #|fn lp(P : Type, h : IsW(P), x : P) -> False {
        #|  match h { Is => match x { I2(f) => lp((False) -> W, eq(), f) } }
        #|}
        #|lemma bad() -> False { lp(W, Is, W::I2((e) => absurd(e))) }
      ),
    ),
    content=(
      #|t.mbtpp:13:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum W { Mk(o : Option[W]) }
        #|let iso : Iso(W, Option[W]) = {
        #|  f: (w) => match w { Mk(f) => f },
        #|  g: (f) => W::Mk(f),
        #|  right: (f) => (_) => f,
        #|  left: (w) => match w { Mk(f) => (_) => W::Mk(f) },
        #|}
        #|enum H { L; R; P : Path(H::L, H::R) }
        #|fn el(h : H) -> Type { match h { L => W; R => Option[W]; P(i) => Equiv::ua(Equiv::from_iso(iso))(i) } }
        #|fn eq() -> H::L === H::R { Path::to_id(H::P) }
        #|fn lp(c : H, h : H::L === c, x : el(c)) -> False {
        #|  match h { Refl => match x { Mk(o) => lp(H::R, eq(), o) } }
        #|}
        #|lemma bad() -> False { lp(H::L, Refl, W::Mk(None)) }
      ),
    ),
    content=(
      #|t.mbtpp:12:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum W { Mk(o : Option[W]) }
        #|let iso : Iso(W, Option[W]) = {
        #|  f: (w) => match w { Mk(f) => f },
        #|  g: (f) => W::Mk(f),
        #|  right: (f) => (_) => f,
        #|  left: (w) => match w { Mk(f) => (_) => W::Mk(f) },
        #|}
        #|enum IsW : Type -> Type(1) { Is : IsW(W) }
        #|fn eq() -> IsW(Option[W]) { transp((i) => IsW(Equiv::ua(Equiv::from_iso(iso))(i)), i0, Is) }
        #|fn g(A : Type, h : IsW(A), x : Option[A]) -> False {
        #|  match h { Is => match x { Some(w) => match w { Mk(o) => g(Option[W], eq(), Some(o)) }
        #|    None => g(W, Is, Some(W::Mk(None))) } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:11:1: error: cannot show that g terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum W { Mk(o : Option[W]) }
        #|let iso : Iso(W, Option[W]) = {
        #|  f: (w) => match w { Mk(f) => f },
        #|  g: (f) => W::Mk(f),
        #|  right: (f) => (_) => f,
        #|  left: (w) => match w { Mk(f) => (_) => W::Mk(f) },
        #|}
        #|enum IsW : Type -> Type(1) { Is : IsW(W) }
        #|fn eq() -> IsW(Option[W]) { transp((i) => IsW(Equiv::ua(Equiv::from_iso(iso))(i)), i0, Is) }
        #|fn g1(x : Option[W], n : Nat) -> Nat {
        #|  match x { Some(w) => match w { Mk(o) => g2(Option[W], eq(), Some(o), n) }
        #|    None => n }
        #|}
        #|fn g2(A : Type, h : IsW(A), x : Option[A], n : Nat) -> Nat { match h { Is => g1(x, S(n)) } }
      ),
    ),
    content=(
      #|t.mbtpp:11:1: error: cannot show that g1, g2 terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Rose { Node(List[Rose]) }
        #|fn size(t : Rose) -> Nat { match t { Node(ts) => S(sizes(ts)) } }
        #|fn sizes(ts : List[Rose]) -> Nat { match ts { Nil => 0
        #| Cons(t, r) => size(t) + sizes(r) } }
        #|enum Perfect[T] { Leaf(T)
        #| Succ(Perfect[(T, T)]) }
        #|fn[T] depth(p : Perfect[T]) -> Nat { match p { Leaf(_) => 0
        #| Succ(q) => S(depth(q)) } }
        #|enum V[T] : Nat -> Type { VN : V[T](0)
        #| VC[n : Nat](T, V[T](n)) : V[T](S(n)) }
        #|fn[T, n : Nat] len(v : V[T](n)) -> Nat { match v { VN => 0
        #| VC(_, r) => S(len(r)) } }
        #|fn merge(a : List[Nat], b : List[Nat]) -> List[Nat] { match (a, b) { (Nil, _) => b
        #| (_, Nil) => a
        #| (Cons(x, xs), Cons(y, ys)) => if x <= y { Cons(x, merge(xs, Cons(y, ys))) } else { Cons(y, merge(Cons(x, xs), ys)) } } }
        #|fn ack(m : Nat, n : Nat) -> Nat { match (m, n) { (Z, _) => S(n)
        #| (S(m), Z) => ack(m, 1)
        #| (S(m), S(n)) => ack(m, ack(S(m), n)) } }
        #|enum Ord { OZ
        #| OL((Nat) -> Ord) }
        #|fn oh(o : Ord) -> Nat { match o { OZ => 0
        #| OL(f) => S(oh(f(0))) } }
        #|trait Sz { sz(Self) -> Nat }
        #|impl Sz for Nat with sz(self) { self }
        #|impl[T : Sz] Sz for List[T] with sz(self) { match self { Nil => 0
        #| Cons(x, xs) => x.sz() + xs.sz() } }
        #|enum S1 { Base
        #| Loop : Path(Base, Base) }
        #|struct Cell { hd : Nat
        #| tl : Option[Cell] }
        #|fn cl(c : Cell) -> Nat { match c.tl { None => 0
        #| Some(d) => S(cl(d)) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A declaration of any kind replaces what the Prelude has of its name, with what
/// uses it: `absurd` is not about another `False`.
test "safe, attack: names of the Prelude" {
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|let False : Prop = 0 === 0
        #|lemma g() -> 0 === 1 { absurd(Refl) }
        #|fn P(n : Int) -> Type { match n { 0 => Unit
        #| _ => Empty } }
        #|fn bad() -> Empty { Id::subst(g(), P, ()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:24: error: absurd cannot be used here: it needs a type of the Prelude that this package replaces
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect False { Get() -> Unit }
        #|lemma bad() -> 0 === 1 { absurd(False::mk(() => ())) }
      ),
    ),
    content=(
      #|t.mbtpp:3:26: error: absurd cannot be used here: it needs a type of the Prelude that this package replaces
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct Fake(A : Type, B : Type) { f : (A) -> B }
        #|fn Equiv(A : Type, B : Type) -> Type { Fake(A, B) }
        #|enum Empty { }
        #|fn e() -> Fake(Empty, Unit) { { f: (_) => () } }
        #|fn p() -> Path(Empty, Unit) { Equiv::ua(e()) }
        #|fn to(x : Unit) -> Empty { transport(p().sym(), x) }
        #|lemma bad() -> False { match to(()) { } }
      ),
    ),
    content=(
      #|t.mbtpp:6:31: error: Equiv::ua cannot be used here: it needs a type of the Prelude that this package replaces
    ),
  )
}

///|
/// The coverage of `el` was checked with the first `c`, the proof with the last.
test "safe, attack: a name is declared once" {
  inspect(
    attack(
      "safe",
      (
        #|fn c() -> Bool { true }
        #|fn el(e : c() === false) -> 0 === 1 { match e { } }
        #|fn c() -> Bool { false }
        #|lemma bad() -> 0 === 1 { el(Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: c is declared twice
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Em { }
        #|fn G(b : Bool) -> Type { match b { true => Em
        #| false => Unit } }
        #|fn c() -> Bool { true }
        #|fn el(e : G(c())) -> 0 === 1 { match e { } }
        #|fn c() -> Bool { false }
        #|lemma bad() -> 0 === 1 { el(()) }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: c is declared twice
    ),
  )
}

///|
/// An effect variable may stand for errors, and an error type may be empty.
test "safe, attack: what shows that a type is inhabited" {
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|suberror Er { Er }
        #|fn[e] f(u : () -> Empty!e) -> Empty { abort("") }
        #|fn r() -> Empty raise Er { raise Er }
        #|fn g() -> Empty { f(r) }
        #|lemma bad() -> False { match g() { } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in f: abort may not return a value, and the type Empty is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|suberror N { }
        #|#partial
        #|fn h() -> Empty raise N { h() }
        #|fn bad() -> Empty { try { h() } catch { } }
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in h: it is partial, and the type (Unit) -> Empty raise N is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|fn[E] f(u : () -> Empty raise E) -> Empty { abort("") }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in f: abort may not return a value, and the type Empty is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|#partial
        #|fn[E] f(u : () -> Nat raise E) -> Empty raise E { f(u) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in f: it is partial, and the type [E : Type, e : Type](u : (Unit) -> Nat!e raise E) -> Empty!e raise E is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E }
        #|struct NoI { p : 0 === 1 }
        #|#partial
        #|fn h(n : Int) -> NoI raise E { if n == 0 { raise E } else { h(n - 1) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Conversion compares the patterns of two matches, not only the arms.
test "safe, attack: matches with other patterns are not equal" {
  inspect(
    attack(
      "safe",
      (
        #|fn f(b : Bool) -> Int { match b { true => 1; false => 2 } }
        #|fn g(b : Bool) -> Int { match b { false => 1; true => 2 } }
        #|lemma eq(b : Bool) -> f(b) === g(b) { Refl }
        #|lemma bad() -> 1 === 2 { eq(true) }
      ),
    ),
    content=(
      #|t.mbtpp:4:39: error: type mismatch
      #|  expected: f(b) === g(b)
      #|  actual:   ?862(b) === ?862(b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(b : Nat) -> Nat { match b { S(S(_)) => 1
        #| _ => 2 } }
        #|fn g(b : Nat) -> Nat { match b { S(_) => 1
        #| _ => 2 } }
        #|lemma eq(b : Nat) -> f(b) === g(b) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:6:38: error: type mismatch
      #|  expected: f(b) === g(b)
      #|  actual:   ?862(b) === ?862(b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(b : Int) -> Int { match b { 1 => 1
        #| _ => 2 } }
        #|fn g(b : Int) -> Int { match b { 2 => 1
        #| _ => 2 } }
        #|lemma eq(b : Int) -> f(b) === g(b) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:6:38: error: type mismatch
      #|  expected: f(b) === g(b)
      #|  actual:   ?862(b) === ?862(b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { A
        #| B }
        #|fn h(b : Bool) -> Int raise Er { if b { raise A } else { raise B } }
        #|fn f(b : Bool) -> Int { try { h(b) } catch { A => 1
        #| B => 2 } }
        #|fn g(b : Bool) -> Int { try { h(b) } catch { B => 1
        #| A => 2 } }
        #|lemma eq(b : Bool) -> f(b) === g(b) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:9:39: error: type mismatch
      #|  expected: f(b) === g(b)
      #|  actual:   ?862(b) === ?862(b)
    ),
  )
}

///|
/// The variables of a `try` that cannot run were captured by those of the place
/// where it was written again.
test "safe, attack: a stuck run keeps its environment" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn f(n : Nat) -> Nat raise Er { match n { Z => raise Er
        #| S(_) => 5 } }
        #|lemma lem(n : Nat, h : (try { f(n) } catch { _ => 0 }) === 5, k : Nat) -> (match k { Z => (0 : Nat)
        #| S(_) => 5 }) === 5 {
        #|  match k { Z => h
        #|   S(_) => Refl }
        #|}
        #|lemma bad() -> (0 : Nat) === 5 { lem(1, Refl, 0) }
      ),
    ),
    content=(
      #|t.mbtpp:7:18: error: type mismatch
      #|  expected: 0 === 5
      #|  actual:   (try { f(n) } catch { _ => 0 }) === 5
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Nat) -> Nat { let mut x = n
        #| while x > 5 { x = x - 1 }
        #| x }
        #|lemma lem(n : Nat, h : f(n) === 5, k : Nat) -> (match k { Z => (0 : Nat)
        #| S(_) => 5 }) === 5 {
        #|  match k { Z => h
        #|   S(_) => Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:7:18: error: type mismatch
      #|  expected: 0 === 5
      #|  actual:   f(n) === 5
    ),
  )
}

///|
/// The call `u()` of a variable, a field, a method or a function with an effect
/// variable is an error that is not known yet (calls.mbt).
test "safe, attack: an unknown function may raise" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|lemma l(u : () -> Nat raise Er) -> (try { let _ = u()
        #| 1 } catch { _ => 0 }) === 1 { Refl }
        #|fn r() -> Nat raise Er { raise Er }
        #|lemma bad() -> 0 === 1 { l(r) }
      ),
    ),
    content=(
      #|t.mbtpp:4:32: error: type mismatch
      #|  expected: (try { let _ = u(()); 1 } catch { _ => 0 }) === 1
      #|  actual:   ?862(u) === ?862(u)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn g(u : () -> Nat raise Er) -> Nat { try { let _ = u()
        #| 1 } catch { _ => 0 } }
        #|lemma l(u : () -> Nat raise Er) -> g(u) === 1 { Refl }
        #|fn r() -> Nat raise Er { raise Er }
        #|lemma bad() -> 0 === 1 { l(r) }
      ),
    ),
    content=(
      #|t.mbtpp:5:49: error: type mismatch
      #|  expected: g(u) === 1
      #|  actual:   ?864(u) === ?864(u)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|struct Op { run : () -> Nat raise Er }
        #|fn g(u : Op) -> Nat { try { let _ = (u.run)()
        #| 1 } catch { _ => 0 } }
        #|lemma l(u : Op) -> g(u) === 1 { Refl }
        #|fn r() -> Nat raise Er { raise Er }
        #|lemma bad() -> 0 === 1 { l({ run: r }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:33: error: type mismatch
      #|  expected: g(u) === 1
      #|  actual:   ?862(u) === ?862(u)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|trait T { t(Self) -> Nat raise Er }
        #|fn[A : T] g(x : A) -> Nat { try { let _ = x.t()
        #| 1 } catch { _ => 0 } }
        #|lemma[A : T] l(x : A) -> g(x) === 1 { Refl }
        #|impl T for Nat with t(self) { raise Er }
        #|lemma bad() -> 0 === 1 { l((0 : Nat)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:39: error: type mismatch
      #|  expected: g(x) === 1
      #|  actual:   ?866(A, _inst_A, x) === ?866(A, _inst_A, x)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn[e] g(u : () -> Nat!e) -> Nat!e { let _ = u()
        #| 1 }
        #|lemma[e] l(u : () -> Nat!e) -> g(u) === 1 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:4:45: error: type mismatch
      #|  expected: g(u) === 1
      #|  actual:   ?865(e, u) === ?865(e, u)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn r() -> Nat raise Er { raise Er }
        #|lemma l(o : Option[() -> Nat raise Er]) -> (match o { None => 1
        #| Some(u) => try { let _ = u()
        #| 1 } catch { _ => 0 } }) === 1 { match o { None => Refl
        #| Some(_) => Refl } }
        #|lemma bad() -> 0 === 1 { l(Some(r)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:13: error: type mismatch
      #|  expected: (try { let _ = _(()); 1 } catch { _ => 0 }) === 1
      #|  actual:   ?865(_) === ?865(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn r() -> Nat raise Er { raise Er }
        #|fn g(u : () -> Nat raise Er) -> Int { let mut x = 0
        #| try { let mut i = 0
        #| while i < 1 { let _ = u()
        #| i = i + 1 }
        #| x = 1 } catch { _ => x = 2 }
        #| x }
        #|lemma l(u : () -> Nat raise Er) -> g(u) === 1 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:49: error: type mismatch
      #|  expected: g(u) === 1
      #|  actual:   ?864(u) === ?864(u)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn r() -> Nat raise Er { raise Er }
        #|fn g(u : (Nat) -> Nat raise Er, n : Nat) -> Nat { try { match n { Z => { let _ = u(n)
        #| 1 }
        #| S(_) => 1 } } catch { _ => 0 } }
        #|lemma l(u : (Nat) -> Nat raise Er, n : Nat) -> g(u, n) === 1 { match n { Z => Refl
        #| S(_) => Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:7:79: error: type mismatch
      #|  expected: g(u, 0) === 1
      #|  actual:   ?864(u) === ?864(u)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn[A, B, e] mp(f : (A) -> B!e, xs : List[A]) -> List[B]!e { match xs { Nil => Nil
        #| Cons(x, r) => { let y = f(x)
        #| Cons(y, mp(f, r)) } } }
        #|fn[A] len(xs : List[A]) -> Nat { match xs { Nil => 0
        #| Cons(_, r) => S(len(r)) } }
        #|lemma[A, B] mp_len(f : (A) -> B, xs : List[A]) -> len(mp(f, xs)) === len(xs) { match xs { Nil => Refl
        #| Cons(_, r) => Id::cong((n) => S(n), mp_len(f, r)) } }
        #|fn half(n : Nat) -> Nat raise Er { match n { Z => Z
        #| _ => raise Er } }
        #|fn g(u : (Nat) -> Nat raise Er) -> Nat { try { let _ = u(S(Z))
        #| 1 } catch { _ => 0 } }
        #|lemma a() -> g(half) === 0 { Refl }
        #|lemma b() -> g((_) => 3) === 1 { Refl }
        #|lemma c(u : (Nat) -> Nat raise Er) -> g(u) === g(u) { Refl }
        #|fn main { println(g(half).to_string()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// All proofs of a proposition are equal, so a part of a proof is not smaller than
/// it, unless its declared type says that it is one of the proofs being followed
/// (termination_proofs.mbt).
test "safe, attack: proofs have no size" {
  inspect(
    attack(
      "safe",
      (
        #|enum Box : (Prop) -> Prop { MkB[P : Prop](x : P) : Box(P) }
        #|enum Bad : Prop { Mk(f : (P : Prop) -> (P) -> Box(P)) }
        #|lemma lp(b : Bad) -> False { match b { Mk(f) => match f(Bad)(b) { MkB[_](x) => lp(x) } } }
        #|lemma bad() -> False { lp(Mk((P) => (x) => MkB(x))) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum G : Type { MkG(f : (P : Prop) -> (P) -> Box(P)) }
        #|enum Box : (Prop) -> Prop { MkB[P : Prop](x : P) : Box(P) }
        #|enum Bad : Prop { Mk(g : G) }
        #|lemma lp(b : Bad) -> False { match b { Mk(MkG(f)) => match f(Bad)(b) { MkB[_](x) => lp(x) } } }
        #|lemma bad() -> False { lp(Mk(MkG((P) => (x) => MkB(x)))) }
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Bad { Mk(f : (P : Prop) -> (P) -> Bad)
        #| Mk2[P : Prop](x : P) }
        #|enum Good : (Bad) -> Type(1) { G(f : (P : Prop) -> (P) -> Bad, e : (P : Prop) -> (x : P) -> f(P)(x) === Bad::Mk2[P](x)) : Good(Bad::Mk(f)) }
        #|enum GB : Prop { MkGB(b : Bad, h : Good(b)) }
        #|lemma lp(b : Bad, h : Good(b)) -> False {
        #|  match h { G(f, e) => go(f(GB)(MkGB(b, h)), e(GB)(MkGB(b, h))) }
        #|}
        #|lemma go(d : Bad, e : d === Bad::Mk2[GB](MkGB(b0(), h0()))) -> False { match d { Mk(_) => match e { }
        #| Mk2[p](x) => match e { Refl => match x { MkGB(b, h) => lp(b, h) } } } }
        #|fn b0() -> Bad { Bad::Mk((P) => (x) => Bad::Mk2[P](x)) }
        #|fn h0() -> Good(b0()) { G((P) => (x) => Bad::Mk2[P](x), (P) => (x) => Refl) }
        #|lemma bad() -> False { lp(b0(), h0()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that lp, go terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum IsBad : (Prop) -> Prop { Is(P : Prop, k : (P) -> False) : IsBad(P) }
        #|enum Dyn { D[P : Prop](x : P) }
        #|enum T : (Prop) -> Type { TI[P : Prop](x : P) : T(P) }
        #|enum Bad : Prop { Mk(f : (P : Prop) -> (P) -> T(P)) }
        #|lemma lp(b : Bad) -> False { match b { Mk(f) => match f(Bad)(b) { TI[_](x) => lp(x) } } }
        #|lemma bad() -> False { lp(Mk((P) => (x) => TI(x))) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Box : (Prop) -> Prop { MkB[P : Prop](x : P) : Box(P) }
        #|struct Bad0 { f : (P : Prop) -> (P) -> Box(P) }
        #|enum Bad : Prop { Mk(g : Bad0) }
        #|lemma lp(b : Bad) -> False { match b { Mk(g) => match (g.f)(Bad)(b) { MkB[_](x) => lp(x) } } }
        #|lemma bad() -> False { lp(Mk({ f: (P) => (x) => MkB(x) })) }
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Box : (Prop) -> Prop { MkB[P : Prop](x : P) : Box(P) }
        #|enum And(A : Prop, B : Prop) : Prop { Both(A, B) }
        #|enum Bad : Prop { Mk(f : (P : Prop) -> (P) -> And(Box(P), Bad))
        #| Stop }
        #|lemma lp(b : Bad) -> False { match b { Mk(f) => match f(Bad)(b) { Both(x, _) => match x { MkB[_](y) => lp(y) } }
        #| Stop => lp(b) } }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Box(P : Prop) : Prop { MkB(P) }
        #|enum And(A : Prop, B : Prop) : Prop { Both(A, B) }
        #|enum Bad : Prop { Mk(f : (P : Prop) -> (P) -> And(Box(P), Unit0)) }
        #|enum Unit0 : Prop { U0 }
        #|lemma lp(b : Bad) -> False { match b { Mk(f) => match f(Bad)(b) { Both(x, _) => match x { MkB(y) => lp(y) } } } }
        #|lemma bad() -> False { lp(Mk((_) => (x) => Both(MkB(x), U0))) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Ev : (Nat) -> Prop { E0 : Ev(0)
        #| E2[n : Nat](Ev(n)) : Ev(S(S(n))) }
        #|lemma ev[n : Nat](e : Ev(n)) -> True0 { match e { E0 => T0
        #| E2(r) => ev(r) } }
        #|enum True0 : Prop { T0 }
        #|enum Ac[A](R : (A) -> (A) -> Prop) : (A) -> Prop { AI[x : A](h : (y : A) -> (R(y)(x)) -> Ac[A](R)(y)) : Ac[A](R)(x) }
        #|lemma acc_t[A, R : (A) -> (A) -> Prop, x : A](a : Ac[A](R)(x)) -> True0 { T0 }
        #|enum And(A : Prop, B : Prop) : Prop { Both(A, B) }
        #|enum Tr : Prop { Nd(And(Tr, And(Tr, Tr)))
        #| Le }
        #|lemma tr(t : Tr) -> True0 { match t { Nd(Both(a, Both(b, _))) => match tr(a) { T0 => tr(b) }
        #| Le => T0 } }
        #|struct Wr { t : Tr
        #| n : Nat }
        #|lemma wr(w : Wr) -> True0 { tr(w.t) }
        #|enum WW : Prop { WI(f : (Nat) -> WW)
        #| WE }
        #|lemma ww(w : WW) -> True0 { match w { WI(f) => ww(f(0))
        #| WE => T0 } }
        #|enum Ord { OZ
        #| OL((Nat) -> Ord) }
        #|fn oh(o : Ord) -> Nat { match o { OZ => 0
        #| OL(f) => S(oh(f(0))) } }
        #|lemma[A, R : (A) -> (A) -> Prop, x : A] acc_ind(a : Ac[A](R)(x), P : (A) -> Prop, st : (z : A) -> ((y : A) -> (R(y)(z)) -> P(y)) -> P(z)) -> P(x) { match a { AI[z](h) => st(z)((y) => (r) => acc_ind(h(y)(r), P, st)) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A lemma takes its implicit arguments for values, and so does a match on a
/// constructor that has one: neither can be `raise e`.
test "safe, attack: implicit arguments are values" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Ex : (False) -> Prop { Mk[p : False] : Ex(p) }
        #|lemma bad() -> False { match (Mk : Ex((raise Er : False))) { Mk[p] => p } }
      ),
    ),
    content=(
      #|t.mbtpp:4:31: error: type mismatch
      #|  expected: Ex(raise Er)
      #|  actual:   Ex(?861(_))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|enum Ex : (Empty) -> Type { Mk[p : Empty] : Ex(p) }
        #|fn ex() -> Ex((raise Er : Empty)) { Mk }
        #|fn bad() -> Empty { match ex() { Mk[p] => p } }
        #|fn main { let _ = bad()
        #| println("unreachable") }
      ),
    ),
    content=(
      #|t.mbtpp:5:37: error: type mismatch
      #|  expected: Ex(raise Er)
      #|  actual:   Ex(?861(_))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn f(n : Nat) -> Nat raise Er { raise Er }
        #|lemma no(x : Nat, h : x === f(0)) -> False { match x { Z => match h { }
        #| S(_) => match h { } } }
        #|#opaque
        #|fn[x : Nat] no2(h : x === f(0)) -> False { no(x, h) }
        #|fn[p : False] getf(h : p === p) -> False { p }
        #|lemma bad() -> False { getf((Refl : no2[f(0)](Refl) === no2[f(0)](Refl))) }
      ),
    ),
    content=(
      #|t.mbtpp:9:40: error: an implicit argument is a value, but f(0) may raise an error
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|enum Ex { Mk[x : Empty](x === x) }
        #|fn z() -> Empty raise Er { raise Er }
        #|fn un(e : Ex) -> Empty { match e { Mk[x](_) => x } }
        #|fn bad() -> Empty { un(Ex::Mk((Refl : z() === z()))) }
      ),
    ),
    content=(
      #|t.mbtpp:9:37: error: type mismatch
      #|  expected: ?861(_) === ?861(_)
      #|  actual:   z(()) === z(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn z() -> Empty raise Er { raise Er }
        #|fn[A, x : A] idd(h : x === x) -> x === x { h }
        #|lemma ok() -> z() === z() { Refl }
        #|lemma ok2() -> z() === z() { idd(ok()) }
      ),
    ),
    content=(
      #|t.mbtpp:9:36: error: type mismatch
      #|  expected: ?865(_) === ?865(_)
      #|  actual:   z(()) === z(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
}

///|
/// The value of an operation may not exist: its handler may not resume, or there
/// may be none.
test "safe, attack: effects in types and in proofs" {
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|effect E { ctl Get() -> Empty }
        #|struct W { p : False }
        #|fn el(p : Empty) -> False { match p { } }
        #|fn[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn t() -> Option[W] { try { Some({ p: getf((Refl : perform Get() === perform Get())) }) } catch { Get() => None } }
        #|fn P(o : Option[W]) -> Prop { match o { Some(_) => False
        #| None => 0 === 0 } }
        #|lemma get(o : Option[W]) -> P(o) { match o { Some(w) => w.p
        #| None => Refl } }
        #|lemma bad() -> False { get(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:7:52: error: this performs E, which is not handled here and not in the effects of the function (add `!E` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|effect E { ctl Get() -> Empty }
        #|struct W { p : False }
        #|fn el(p : Empty) -> False { match p { } }
        #|fn[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn g(u : () -> Empty!E) -> W { { p: getf((Refl : u() === u())) } }
        #|fn t() -> Option[W] { try { Some(g(() => perform Get())) } catch { Get() => None } }
        #|fn P(o : Option[W]) -> Prop { match o { Some(_) => False
        #| None => 0 === 0 } }
        #|lemma get(o : Option[W]) -> P(o) { match o { Some(w) => w.p
        #| None => Refl } }
        #|lemma bad() -> False { get(t()) }
        #|fn main { println(match t() { Some(_) => "some"
        #| None => "none" }) }
      ),
    ),
    content=(
      #|t.mbtpp:7:48: error: type mismatch
      #|  expected: ?861(u) === ?861(u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { Get() -> Empty }
        #|fn u() -> Empty!E { perform Get() }
        #|lemma bad() -> False { getf((Refl : u() === u())) }
      ),
    ),
    content=(
      #|t.mbtpp:8:38: error: this call performs the effect E, which no enclosing `try` handles and the function does not declare
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { ctl Get() -> Empty }
        #|fn u() -> Empty!E { perform Get() }
        #|lemma bad() -> False { getf((Refl : u() === u())) }
      ),
    ),
    content=(
      #|t.mbtpp:8:38: error: this call performs the effect E, which no enclosing `try` handles and the function does not declare
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { Get() -> Empty }
        #|fn u(k : Int) -> Empty!E { perform Get() }
        #|fn v() -> False!E { getf((Refl : u(1) === u(1))) }
      ),
    ),
    content=(
      #|t.mbtpp:8:16: error: a function that returns a proof cannot have effects (proofs are erased at run time)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { Get() -> Empty }
        #|fn u() -> Empty!E { perform Get() }
        #|lemma bad(u : () -> Empty!E) -> False { getf((Refl : u() === u())) }
        #|lemma c() -> False { bad(u) }
      ),
    ),
    content=(
      #|t.mbtpp:8:52: error: type mismatch
      #|  expected: ?861(u) === ?861(u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { Get() -> Empty }
        #|fn u() -> Empty!E { perform Get() }
        #|lemma bad(u : () -> Empty!E) -> False { getf((Refl : u() === u())) }
        #|lemma c() -> False { bad(() => perform Get()) }
      ),
    ),
    content=(
      #|t.mbtpp:8:52: error: type mismatch
      #|  expected: ?861(u) === ?861(u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { Get() -> Empty }
        #|fn u() -> Empty!E { perform Get() }
        #|lemma bad(u : () -> Empty!E) -> False { getf((Refl : u() === u())) }
        #|struct H { f : () -> Empty!E }
        #|let h : H = { f: () => u() }
        #|lemma c() -> False { bad(h.f) }
      ),
    ),
    content=(
      #|t.mbtpp:8:52: error: type mismatch
      #|  expected: ?861(u) === ?861(u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { Get() -> Empty }
        #|fn u() -> Empty!E { perform Get() }
        #|lemma bad(u : () -> Empty!E) -> False { getf((Refl : u() === u())) }
        #|fn[e] ap(f : () -> Empty!e) -> False { getf((Refl : f() === f())) }
      ),
    ),
    content=(
      #|t.mbtpp:8:52: error: type mismatch
      #|  expected: ?861(u) === ?861(u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Empty { }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|effect E { ctl Get() -> Empty }
        #|lemma bad(u : () -> Empty!E) -> False { getf((Refl : u() === u())) }
      ),
    ),
    content=(
      #|t.mbtpp:7:52: error: type mismatch
      #|  expected: ?861(u) === ?861(u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
}

///|
/// `Nat raise E` cannot stand for a type variable.
test "safe, attack: a type with errors is not a type of values" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|lemma[R] l(f : () -> R) -> (try { let _ = f()
        #| 1 } catch { _ => 0 }) === 1 { Refl }
        #|fn r() -> Nat raise Er { raise Er }
        #|lemma bad() -> 0 === 1 { l(r) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in bad: Nat raise Er can only be the result of a function, not a type of values
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn r() -> Nat raise Er { raise Er }
        #|lemma[A] l(c : Code[A]) -> (try { let _ = c.run()
        #| 1 } catch { _ => 0 }) === 1 { Refl }
        #|lemma bad() -> 0 === 1 { l((code { r() } : Code[Nat raise Er])) }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
}

///|
/// The arms of a `try` are not checked against path constructors, nor without the
/// K rule.
test "safe, attack: catch does not look into cubical types" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Iv { Z0; O1; Sg : Path(Iv::Z0, Iv::O1) }
        #|suberror Er { Er(Iv) }
        #|fn g(x : Iv) -> Int { try { raise Er(x) } catch { Er(Z0) => 1
        #| _ => 2 } }
        #|lemma bad() -> 1 === 2 { Id::cong(g, Path::to_id(Iv::Sg)) }
        #|fn main { println(g(Z0))
        #| println(g(O1)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:51: error: a `catch` cannot look into a value of a type with path constructors
      #|hint: catch it as a variable, and `match` on that in the arm
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|enum Empty { }
        #|fn neg(b : Bool) -> Bool { match b { true => false
        #| false => true } }
        #|fn nn(b : Bool) -> Path(neg(neg(b)), b) { match b { true => Path::refl
        #| false => Path::refl } }
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: neg, g: neg, right: nn, left: nn })
        #|fn Cover(c : Circle) -> Type { match c { Base => Bool
        #| Loop(i) => Equiv::ua(ne)(i) } }
        #|fn tr(p : Circle::Base === Circle::Base) -> Bool { Id::subst[Circle, Circle::Base, Circle::Base](p, Cover, true) }
        #|fn TF(b : Bool) -> Type { match b { true => Empty
        #| false => Unit } }
        #|fn nope(h : false === true) -> Empty { match h { } }
        #|fn loop_ne(h : Path::to_id(Circle::Loop) === Refl) -> Empty { nope(Id::cong(tr, h)) }
        #|suberror Er { Er(x : Circle, p : x === x, nr : (p === Refl) -> Empty) }
        #|fn t(x : Circle, p : x === x, nr : (p === Refl) -> Empty) -> Empty { try { raise Er(x, p, nr) } catch { Er(_, Refl, nr) => nr(Refl) } }
        #|fn bad() -> Empty { t(Circle::Base, Path::to_id(Circle::Loop), loop_ne) }
        #|lemma no() -> False { match bad() { } }
        #|fn main { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:17:105: error: a `catch` cannot look into a value of a type with indices
      #|hint: catch it as a variable, and `match` on that in the arm
    ),
  )
}

///|
/// Such an arm is called as a plain function, which gives a value: it cannot
/// leave in another way (`ctl` operations, errors).
test "safe, attack: the arms of tail-resumptive operations" {
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|effect E { Get() -> Empty }
        #|effect A { ctl Abort() -> Empty }
        #|struct W { p : False }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn g(u : () -> Empty!E) -> W!E { { p: getf((Refl : u() === u())) } }
        #|fn[e] h(k : () -> Empty!e) -> W!e { try { g(() => perform Get()) } catch { Get() => resume(k()) } }
        #|fn t() -> Option[W] { try { Some(h(() => perform Abort())) } catch { Abort() => None } }
        #|fn P(o : Option[W]) -> Prop { match o { Some(_) => False
        #| None => 0 === 0 } }
        #|lemma get(o : Option[W]) -> P(o) { match o { Some(w) => w.p
        #| None => Refl } }
        #|lemma bad() -> False { get(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:8:50: error: type mismatch
      #|  expected: ?861(%cap:E, u) === ?861(%cap:E, u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|suberror Er { Er }
        #|effect E { Get() -> Empty }
        #|struct W { p : False }
        #|fn el(p : Empty) -> False { match p { } }
        #|#opaque
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn r() -> Empty raise Er { raise Er }
        #|fn g(u : () -> Empty!E) -> W!E { { p: getf((Refl : u() === u())) } }
        #|fn h(k : () -> Empty raise Er) -> W raise Er { try { g(() => perform Get()) } catch { Get() => resume(k()) } }
        #|fn P(o : Option[W]) -> Prop { match o { Some(_) => False
        #| None => 0 === 0 } }
        #|lemma get(o : Option[W]) -> P(o) { match o { Some(w) => w.p
        #| None => Refl } }
        #|fn t() -> Option[W] { try { Some(h(r)) } catch { Er => None } }
        #|lemma bad() -> False { get(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:10:50: error: type mismatch
      #|  expected: ?861(%cap:E, u) === ?861(%cap:E, u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|suberror Er { Er }
        #|effect E { Get() -> Empty }
        #|struct W { p : False }
        #|fn el(p : Empty) -> False { match p { } }
        #|#opaque
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn r() -> Empty raise Er { raise Er }
        #|fn g(u : () -> Empty!E) -> W!E { { p: getf((Refl : u() === u())) } }
        #|fn h2() -> W raise Er { try { g(() => perform Get()) } catch { Get() => resume(r()) } }
      ),
    ),
    content=(
      #|t.mbtpp:10:50: error: type mismatch
      #|  expected: ?861(%cap:E, u) === ?861(%cap:E, u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|effect E { Get() -> Empty }
        #|effect F { Get2() -> Empty }
        #|effect A { ctl Abort() -> Empty }
        #|struct W { p : False }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn g(u : () -> Empty!E) -> W!E { { p: getf((Refl : u() === u())) } }
        #|fn t() -> Option[W] { try { try { Some(try { g(() => perform Get()) } catch { Get() => resume(perform Get2()) }) } catch { Get2() => resume(perform Abort()) } } catch { Abort() => None } }
      ),
    ),
    content=(
      #|t.mbtpp:9:50: error: type mismatch
      #|  expected: ?861(%cap:E, u) === ?861(%cap:E, u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Empty { }
        #|effect E { Get() -> Empty }
        #|effect A { ctl Abort() -> Empty }
        #|struct W { p : False }
        #|fn el(p : Empty) -> False { match p { } }
        #|lemma[p : Empty] getf(h : p === p) -> False { el(p) }
        #|fn g(u : () -> Empty!E) -> W!E { { p: getf((Refl : u() === u())) } }
        #|fn t() -> Option[W] { try { let k = () => perform Abort()
        #|   Some(try { g(() => perform Get()) } catch { Get() => { let j = k
        #|     resume(j()) } }) } catch { Abort() => None } }
      ),
    ),
    content=(
      #|t.mbtpp:8:50: error: type mismatch
      #|  expected: ?861(%cap:E, u) === ?861(%cap:E, u)
      #|  actual:   u(()) === u(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
}

///|
/// What such a function computes would depend on the handlers that are there
/// when it is called.
test "safe, attack: functions that leave the `try` of their operations" {
  inspect(
    attack(
      "safe",
      (
        #|enum AB { A
        #| B }
        #|effect C { ctl Get() -> AB }
        #|enum Box { Bx(() -> AB!C) }
        #|fn mk3() -> Box { let mut n = 0
        #| match (try { perform Get() } catch { Get() => resume(AB::A) }) { A => n = 1
        #|  B => n = 2 }
        #| try { Bx(() => perform Get()) } catch { Get() => Bx(() => AB::A) } }
        #|fn use5(f : () -> AB!C) -> AB { try { 
        #|  try { f() } catch { Get() => AB::B } } catch { Get() => AB::A } }
        #|fn w(x : AB) -> AB { let mut n = 0
        #| match (try { perform Get() } catch { Get() => resume(AB::A) }) { A => n = 1
        #|  B => n = 2 }
        #| match x { A => AB::A
        #|  B => AB::B } }
        #|lemma wx(x : AB) -> w(x) === x { match x { A => Refl
        #| B => Refl } }
        #|fn T(b : Box) -> Prop { match b { Bx(f) => w(use5(f)) === use5(f) } }
        #|lemma R(b : Box) -> T(b) { match b { Bx(f) => wx(use5(f)) } }
        #|fn U(b : Box) -> AB { match b { Bx(f) => use5(f) } }
        #|fn V(b : Box) -> AB { match b { Bx(f) => w(use5(f)) } }
        #|lemma sh() -> AB::A === AB::B { R(mk3()) }
        #|lemma no(e : AB::A === AB::B) -> False { match e { } }
        #|lemma bad() -> False { no(sh()) }
      ),
    ),
    content=(
      #|t.mbtpp:9:2: error: the result of this try has the type Box, whose values may contain functions that perform C: a function performing an effect cannot leave the try that handles it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect C { ctl Get() -> Int }
        #|fn main { let mut f : Option[() -> Int!C] = None
        #| let b = try { f = Some(() => perform Get())
        #| 1 } catch { Get() => 2 }
        #| let r = try { match f { Some(f) => f()
        #| None => 0 } } catch { Get() => 5 }
        #| println(r) }
      ),
    ),
    content=(
      #|t.mbtpp:4:16: error: the variable f is outside of the `try` that handles C: a function performing an effect cannot leave the try that handles it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect C { ctl Get() -> Int }
        #|suberror Er { Er(() -> Int!C) }
        #|fn inner() -> Int raise Er { try { raise Er(() => perform Get()) } catch { Get() => 1 } }
        #|fn main { let r = try { inner() } catch { Er(f) => try { f() } catch { Get() => 5 } }
        #| println(r) }
      ),
    ),
    content=(
      #|t.mbtpp:5:59: error: f performs C where it was made, outside of this `try`, which does not handle it
      #|hint: add `!C` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum AB { A
        #| B }
        #|effect C { ctl Get() -> AB }
        #|effect P { ctl Put(() -> AB!C) -> Unit }
        #|struct Hold[T] { v : T }
        #|fn mk() -> Hold[() -> AB] { let mut n = 0
        #| n = 1
        #| try { try { perform Put(() => perform Get())
        #|   { v: () => AB::B } } catch { Get() => { v: () => AB::A } } } catch { Put(f) => { let r = resume(())
        #|     { v: () => try { f() } catch { Get() => AB::B } } } } }
        #|fn w(x : AB) -> AB { let mut n = 0
        #| match (try { perform Get() } catch { Get() => resume(AB::A) }) { A => n = 1
        #|  B => n = 2 }
        #| match x { A => AB::A
        #|  B => AB::B } }
        #|lemma wx(x : AB) -> w(x) === x { match x { A => Refl
        #| B => Refl } }
        #|fn main { println(match (mk().v)() { A => "A"
        #| B => "B" }) }
        #|lemma a() -> (mk().v)() === AB::A { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:11:24: error: f performs C where it was made, outside of this `try`, which does not handle it
      #|hint: add `!C` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum AB { A
        #| B }
        #|effect C { ctl Get() -> AB }
        #|struct Bx { f : () -> AB!C }
        #|effect P { ctl Put(Bx) -> Unit }
        #|fn mk3() -> Option[Bx] { let mut n = 0
        #| match (try { perform Get() } catch { Get() => resume(AB::A) }) { A => n = 1
        #|  B => n = 2 }
        #| try { let u = try { perform Put({ f: () => perform Get() })
        #|   1 } catch { Get() => 2 }
        #|   None } catch { Put(b) => Some(b) } }
        #|fn use5(b : Bx) -> AB { try {
        #|  try { (b.f)() } catch { Get() => AB::B } } catch { Get() => AB::A } }
        #|fn w(x : AB) -> AB { let mut n = 0
        #| match (try { perform Get() } catch { Get() => resume(AB::A) }) { A => n = 1
        #|  B => n = 2 }
        #| match x { A => AB::A
        #|  B => AB::B } }
        #|lemma wx(x : AB) -> w(x) === x { match x { A => Refl
        #| B => Refl } }
        #|fn T(b : Option[Bx]) -> Prop { match b { Some(f) => w(use5(f)) === use5(f)
        #| None => 0 === 0 } }
        #|lemma R(b : Option[Bx]) -> T(b) { match b { Some(f) => wx(use5(f))
        #| None => Refl } }
        #|lemma sh() -> AB::A === AB::B { R(mk3()) }
        #|lemma no(e : AB::A === AB::B) -> False { match e { } }
        #|lemma bad() -> False { no(sh()) }
      ),
    ),
    content=(
      #|t.mbtpp:13:25: error: b performs C where it was made, outside of this `try`, which does not handle it
      #|hint: add `!C` to the effects of the function, and handle it in the caller
    ),
  )
}

///|
/// Two calls of such a closure may give two values.
test "safe, attack: closures that read arrays and fields" {
  inspect(
    attack(
      "safe",
      (
        #|struct P2 { a : Int
        #| b : Int
        #| p : a === b }
        #|fn imp(x : P2) -> String { match x { { a: 0, b: 1, p } => match p { }
        #| _ => "other" } }
        #|let arr : Array[Int] = [0]
        #|let g : () -> Int = () => arr[0]
        #|fn bad() -> P2 { let a = g()
        #| arr[0] = 1
        #| let b = g()
        #| { a, b, p: Refl } }
        #|fn main { let x = bad()
        #| println("\{x.a} \{x.b}")
        #| println(imp(x)) }
      ),
    ),
    content=(
      #|t.mbtpp:12:13: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?864(_, a, b) === ?864(_, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct P2 { a : Int
        #| b : Int
        #| p : a === b }
        #|fn imp(x : P2) -> String { match x { { a: 0, b: 1, p } => match p { }
        #| _ => "other" } }
        #|struct Co { mut n : Int }
        #|fn gt(c : Co) -> Int { c.n }
        #|fn bad(c : Co) -> P2 { let f = gt
        #| let a = f(c)
        #| c.n = 1
        #| let b = f(c)
        #| { a, b, p: Refl } }
        #|fn main { let x = bad({ n: 0 })
        #| println("\{x.a} \{x.b}")
        #| println(imp(x)) }
      ),
    ),
    content=(
      #|t.mbtpp:13:13: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?864(c, a, b) === ?864(c, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct P2 { a : Int
        #| b : Int
        #| p : a === b }
        #|fn imp(x : P2) -> String { match x { { a: 0, b: 1, p } => match p { }
        #| _ => "other" } }
        #|struct Co { mut n : Int }
        #|struct Fs { f : () -> Int }
        #|fn bad(c : Co) -> P2 { let s : Fs = { f: () => c.n }
        #| let a = (s.f)()
        #| c.n = 1
        #| let b = (s.f)()
        #| { a, b, p: Refl } }
        #|fn main { let x = bad({ n: 0 })
        #| println("\{x.a} \{x.b}")
        #| println(imp(x)) }
      ),
    ),
    content=(
      #|t.mbtpp:13:13: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?864(c, a, b) === ?864(c, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
/// Hashes, and the text of large numbers.
test "safe, attack: what a program computes otherwise" {
  inspect(
    attack(
      "safe",
      (
        #|lemma neg() -> (1L.hash() < 0) === true { Refl }
        #|fn main {
        #|  match reflect(1L.hash() < 0) {
        #|    IsTrue(_) => println("negative")
        #|    IsFalse(p) => match Id::trans(Id::sym(neg()), p) { }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:2:43: error: type mismatch
      #|  expected: (Int64::hash(1L) < 0) === true
      #|  actual:   ?862(_) === ?862(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma wraps(n : Nat) -> n.to_string() === n.to_int().to_string() { Refl }
        #|fn f(n : Nat) -> String {
        #|  match String::deq(n.to_string(), n.to_int().to_string()) {
        #|    Yes(_) => "equal"
        #|    No(p) => absurd(p(wraps(n)))
        #|  }
        #|}
        #|fn main { println(f((2 : Nat).pow(40))) }
      ),
    ),
    content=(
      #|t.mbtpp:2:68: error: type mismatch
      #|  expected: Nat::to_string(n) === Int::to_string(Nat::to_int(n))
      #|  actual:   ?862(n) === ?862(n)
    ),
  )
}

///|
/// A `mut` field always has a value, so its type must have one.
test "safe, attack: `mut` fields of empty types" {
  inspect(
    attack(
      "safe",
      (
        #|struct Rf[T] { mut x : T }
        #|enum Empty { }
        #|fn mk() -> Rf[Empty] { abort("") }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in mk: abort may not return a value, and the type Rf[Empty] is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Rf[T] { mut x : T }
        #|enum Empty { }
        #|fn[T] rd(r : Rf[T]) -> T { r.x }
        #|#partial
        #|fn mk() -> Rf[Empty] { mk() }
        #|lemma bad() -> False { match rd(mk()) { } }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in mk: it is partial, and the type (Unit) -> Rf[Empty] is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Rf[T] { mut x : T }
        #|enum Empty { }
        #|fn mk(xs : Array[Rf[Empty]]) -> Rf[Empty] { xs[0] }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in mk: `xs[i]` may not return a value, and the type Rf[Empty] is not known to be inhabited
      #|hint: `xs.get(i)` gives an Option
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The code of a handler has no types that the kernel could check.
test "safe, attack: `ctl` handlers in types" {
  inspect(
    attack(
      "safe",
      (
        #|effect C { ctl Get() -> Int }
        #|fn f(x : Int) -> Int!C { perform Get() + x }
        #|lemma sh(x : Int) -> (try { f(x) } catch { Get() => 1 }) === (try { f(x) } catch { Get() => 1 }) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:4:23: error: a type cannot contain a `try` that handles `ctl` operations
      #|hint: put it in a function, and use the function in the type
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect C { ctl Get() -> Int }
        #|fn mk(b : Bool) -> (Int) -> Int { x => try { if b { perform Get() } else { x } } catch { Get() => 1 } }
        #|lemma sh(x : Bool) -> mk(x) === mk(x) { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `i || !i` is `i1` at both ends of `i`, but only the elements of types with
/// transport are equal then.
test "safe, attack: boundary separation of dimensions" {
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|fn[A : Type] total(u : Partial(i1, A)) -> A {
        #|  hcomp[A]((_) => u, _)
        #|}
        #|fn line(i : I) -> Bool {
        #|  let u : Partial(i || !i, Bool) = [i = i0 => true, i = i1 => false]
        #|  total(u)
        #|}
        #|fn tf() -> Path(true, false) {
        #|  (i) => line(i)
        #|}
        #|lemma no(p : true === false) -> False {
        #|  match p { }
        #|}
        #|lemma bad() -> False {
        #|  no(Path::to_id(tf()))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:7:9: error: type mismatch
      #|  expected: (IsOne(i1)) -> Bool
      #|  actual:   Partial(i || !i, Bool)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|fn P(b : Bool, i : I) -> PreType { match b { true => Partial(i || !i, Bool); false => Partial(i1, Bool) } }
        #|fn line(b : Bool, i : I, u : P(b, i)) -> P(b, i1) { u }
      ),
    ),
    content=(
      #|t.mbtpp:4:53: error: type mismatch
      #|  expected: P(b, i1)
      #|  actual:   P(b, i)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|fn sep(A : Type, x : A, y : A, p : Path(x, y), q : Path(x, y)) -> Path(p, q) { (i) => p }
        #|fn lam(A : Type, p : (I) -> A, q : Path(p(i0), p(i1))) -> Path((b : Bool) => p(i0), (b : Bool) => p(i1)) { (i) => (b) => q(i) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The elements of a datatype move along its indices: these are not dimensions,
/// and matches on them give types with transport.
test "safe, attack: matches into `PreType`" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Empty { }
        #|enum E : I -> Type {
        #|  A : E(i0)
        #|}
        #|fn a1() -> E(i1) {
        #|  transp((i) => E(i), i0, E::A)
        #|}
        #|fn f(i : I, e : E(i)) -> Partial(i, Empty) {
        #|  match e { A => [] }
        #|}
        #|fn[A : Type] total(u : Partial(i1, A)) -> A {
        #|  hcomp[A]((_) => u, _)
        #|}
        #|fn empty() -> Empty {
        #|  total(f(i1, a1()))
        #|}
        #|lemma bad() -> False {
        #|  match empty() { }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in E: an index of a datatype has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Empty { }
        #|enum E : I -> Type {
        #|  A : E(i0)
        #|}
        #|fn a1() -> E(i1) {
        #|  transp((i) => E(i), i0, E::A)
        #|}
        #|fn f(i : I, e : E(i)) -> Partial(i, Empty) {
        #|  match e { A => [] }
        #|}
        #|fn[A : Type] total(u : Partial(i1, A)) -> A {
        #|  hcomp[A]((_) => u, _)
        #|}
        #|fn empty() -> Empty {
        #|  total(f(i1, a1()))
        #|}
        #|lemma bad() -> False {
        #|  match empty() { }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in E: an index of a datatype has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn[A : Type, x : A, y : A] f(e : x === y, i : I, B : (A) -> Type, u : Partial(i, B(x))) -> Partial(i, B(y)) { match e { Refl => u } }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in f: a match on a higher inductive type or on a type with indices has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum EqT[A : Type(1)] : Partial(i1, Type(1)) -> Prop {
        #|  R : EqT[A]((_) => A)
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in EqT: an index of a datatype has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The ends of a path in a line of types can be equal and not connected.
test "safe, attack: partial functions that give a `PathP`" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|let swap : Iso(Bool, Bool) = {
        #|  f: (b) => not(b),
        #|  g: (b) => not(b),
        #|  right: (b) => match b { true => (_) => true; false => (_) => false },
        #|  left: (b) => match b { true => (_) => true; false => (_) => false },
        #|}
        #|fn sw(i : I) -> Type { Equiv::ua(Equiv::from_iso(swap))(i) }
        #|#partial
        #|fn p() -> PathP((i) => sw(i), true, true) { p() }
        #|fn q() -> Path(false, true) {
        #|  (i) => transp((j) => sw(i || j), i, p()(i))
        #|}
        #|lemma no(e : false === true) -> False { match e { } }
        #|lemma bad() -> False { no(Path::to_id(q())) }
      ),
    ),
    content=(
      #|t.mbtpp:10:1: error: in p: it is partial, and the type (Unit) -> PathP((i) => sw(i), true, true) is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|#partial
        #|fn f(x : Int) -> PathP((_) => Int, x, x) { f(x) }
        #|#partial
        #|fn g(x : Int) -> Path(x, x) { g(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `PreType` is not in `PreType`: it is closed under functions from any type
/// (Hurkens' paradox).
test "safe, attack: `PreType` in `PreType`" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn D0() -> PreType { Partial(i1, Unit) }
        #|fn d0() -> D0() { (_) => () }
        #|fn V(b : Bool) -> PreType { match b { true => PreType; false => D0() } }
        #|fn El(b : Bool, X : V(b)) -> PreType { match b { true => X; false => D0() } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in V: type mismatch
      #|  expected: PreType
      #|  actual:   the universe of `PreType`
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|trait T { ty(Self) -> PreType }
        #|enum A { A }
        #|impl T for A with ty(x) { PreType }
        #|fn[X : T] f(x : X) -> Bool { true }
        #|fn g() -> Bool { f(A::A) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in T::mk: an argument of T::mk has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|fn[A : Type(1)] id(x : A) -> A { x }
        #|fn V(b : Bool) -> PreType { id(PreType) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in V: type mismatch
      #|  expected: Type(1)
      #|  actual:   the universe of `PreType`
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn T(n : Nat) -> PreType { match n { Z => IsOne(i1); S(m) => (T(m)) -> IsOne(i1) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Running code twice may give two values: it may read arrays.
test "safe, attack: the values of unknown code" {
  inspect(
    attack(
      "safe",
      (
        #|struct P { a : Bool; b : Bool; p : a === b }
        #|fn gen(c : Code[Bool]) -> Code[P] {
        #|  code { { a: ${c}, b: ${c}, p: Refl } }
        #|}
        #|fn f(xs : Array[Bool]) -> P {
        #|  ${ gen(code { { xs[0] = !xs[0]; xs[0] } }) }
        #|}
        #|fn use(a : Bool, b : Bool, p : a === b) -> String {
        #|  match a {
        #|    true => match b { true => "both true"; false => match p { } }
        #|    false => match b { false => "both false"; true => match p { } }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in gen: type mismatch
      #|  expected: <unknown $c> === <unknown $c>
      #|  actual:   $c === $c
      #|hint: <unknown e> is what `e` gives when it runs, which types cannot say; `let x = e` gives it a name
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct P { a : Bool; b : Bool; p : a === b }
        #|fn g(c : Code[Bool]) -> P { { a: c.run(), b: c.run(), p: Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in g: type mismatch
      #|  expected: <unknown Code::run(c)> === <unknown Code::run(c)>
      #|  actual:   Code::run(c) === Code::run(c)
      #|hint: <unknown e> is what `e` gives when it runs, which types cannot say; `let x = e` gives it a name
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn inc(c : Code[Int]) -> Code[Int] { code { ${c} + 1 } }
        #|lemma inc_run(c : Code[Int]) -> inc(c).run() === c.run() + 1 { Refl }
        #|struct P { a : Int; b : Int; p : a === b }
        #|fn g(c : Code[Int]) -> P { let x = c.run()
        #|  { a: x, b: x, p: Refl } }
        #|fn h(c : Code[Int]) -> Code[P] { code { { let x = ${c}
        #|  { a: x, b: x, p: Refl } } } }
        #|fn k() -> P { { a: ${inc(code { 2 })}, b: ${inc(code { 2 })}, p: Refl } }
        #|fn m() -> P { ${h(code { 5 })} }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The boundaries of a match in a type are checked if the program has only types;
/// a case for a face that is never true needs no type.
test "safe, cubical: boundaries in types, and cases that never apply" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|enum K(c : Circle) { K(match c { Base => Int; Loop(i) => Bool }) }
      ),
    ),
    content=(
      #|t.mbtpp:3:24: error: the case of Loop(i) does not agree with its boundary when i = i0:
      #|  expected: Int
      #|  actual:   Bool
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct S { t : Type }
        #|fn back(a : S, b : S, p : Path(a, b), x : b.t) -> a.t { transport(p.cong((x) => x.t).sym(), x) }
        #|fn f(e : Equiv(S, S), s : S, x : e.f(s).t, h : (transport(Equiv::ua(e), s).t) -> Int) -> Int {
        #|  h(transport(Equiv::ua_beta(e, s).cong((x) => x.t).sym(), x))
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Only the impls that `derive` makes can be partial without `#partial`.
test "safe: an impl on the line of a `derive`" {
  inspect(
    attack(
      "safe",
      (
        #|trait Tr { m(Self) -> Nat }
        #|enum B { B } derive(Eq); impl Tr for B with m(self) { S(self.m()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:26: error: cannot show that impl Tr for B terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// `match x { a => .. }` defined `a` as `x`, also when `x` is a `let mut`
/// variable: `a` changed with it.
test "safe, attack: matches on what is only known when the program runs" {
  inspect(
    attack(
      "safe",
      (
        #|enum Next : (Nat, Nat) -> Type {
        #|  Nx[n : Nat] : Next(n, S(n))
        #|}
        #|enum Empty { }
        #|fn with_next(m : Nat, n : Nat, k : (Next(m, n)) -> Empty) -> Option[Empty] {
        #|  match m {
        #|    Z => match n {
        #|      S(Z) => Some(k(Nx))
        #|      _ => None
        #|    }
        #|    _ => None
        #|  }
        #|}
        #|fn is_some(o : Option[Empty]) -> Bool {
        #|  match o { Some(_) => true
        #|    None => false }
        #|}
        #|lemma never(o : Option[Empty], h : is_some(o) === true) -> False {
        #|  match o {
        #|    Some(e) => match e { }
        #|    None => match h { }
        #|  }
        #|}
        #|fn wrong() -> Option[Empty] {
        #|  let mut s : Nat = 0
        #|  match s {
        #|    a => {
        #|      s = 1
        #|      match s {
        #|        b => with_next(a, b, (h) => match h { })
        #|      }
        #|    }
        #|  }
        #|}
        #|lemma bad() -> False { never(wrong(), Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:31:37: error: match is not exhaustive; missing case(s):
      #|  h
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Next : (Nat, Nat) -> Type {
        #|  Nx[n : Nat] : Next(n, S(n))
        #|}
        #|fn with_next(m : Nat, n : Nat, k : (Next(m, n)) -> String) -> String {
        #|  match m {
        #|    Z => match n {
        #|      S(Z) => k(Nx)
        #|      _ => "no"
        #|    }
        #|    _ => "no"
        #|  }
        #|}
        #|fn bad() -> String {
        #|  let mut x : Nat = 0
        #|  let f : () -> Nat = () => x
        #|  let a = f()
        #|  x = 1
        #|  let b = f()
        #|  with_next(a, b, (h) => match h { })
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:20:26: error: match is not exhaustive; missing case(s):
      #|  h
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn two(s0 : Nat) -> Int {
        #|  let mut s : Nat = s0
        #|  match (s, { s = S(s)
        #|   1 }, s) {
        #|    (Z, _, Z) => 0
        #|    (S(_), _, S(_)) => 1
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:3: error: match is not exhaustive; missing case(s):
      #|  (0, _, S(_))
      #|  (S(_), _, 0)
    ),
  )
  inspect(
    attack(
      "type-in-type",
      (
        #|fn two(s0 : Nat) -> Int {
        #|  let mut s : Nat = s0
        #|  match (s, { s = S(s)
        #|   1 }, s) {
        #|    (Z, _, Z) => 0
        #|    (S(_), _, S(_)) => 1
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:3: error: match is not exhaustive; missing case(s):
      #|  (0, _, S(_))
      #|  (S(_), _, 0)
    ),
  )
}

///|
/// `Er` had a universe level as a parameter, which `Error` does not say:
/// `raise` and `catch` could take it at different levels.
test "safe, attack: the universe levels of errors" {
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|suberror Er {
        #|  Er(Has)
        #|}
        #|fn box() -> Box.{0} {
        #|  try { raise Er(large()) } catch { Er(h) => { h: h } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in box: type mismatch
      #|  expected: Has.{0}
      #|  actual:   Has.{1}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|suberror Er { Er(Box) }
        #|fn thrower() -> Unit raise Er { raise Er({ h: large() }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in thrower: type mismatch
      #|  expected: Box.{0}
      #|  actual:   Box.{?6}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|suberror Er { Er(Box.{1}) }
        #|fn f(b : Bool) -> Option[Box.{1}] { try { if b { raise Er({ h: large() }) }
        #| None } catch { Er(h) => Some(h) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The arms of a handler are checked at the levels at which the code that they
/// handle performs the operations, and give the result of the `try`.
test "safe, attack: the universe levels of handlers" {
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|effect Ask { ctl Ask() -> Box }
        #|fn ask() -> Box.{0}!Ask { perform Ask() }
        #|fn box() -> Box.{0} { try { ask() } catch { Ask() => resume({ h: large() }) } }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in box: type mismatch
      #|  expected: Ask.{0}
      #|  actual:   Ask.{?25}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|effect Stop { ctl Stop() -> Unit }
        #|fn go(b : Box.{0}) -> Box.{0}!Stop { perform Stop()
        #| b }
        #|fn box(b : Box.{0}) -> Box.{0} { try { go(b) } catch { Stop() => { h: large() } } }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in box: type mismatch
      #|  expected: Box.{0}
      #|  actual:   Box.{?18}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|effect Tell { ctl Tell(Box) -> Unit }
        #|fn tell() -> Option[Box.{0}]!Tell { perform Tell({ h: large() })
        #| None }
        #|fn box() -> Option[Box.{0}] { try { tell() } catch { Tell(b) => Some(b) } }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in box: type mismatch
      #|  expected: Tell.{1}
      #|  actual:   Tell.{?33}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|effect Ask { ctl Ask() -> Box.{0} }
        #|fn ask() -> Box.{0}!Ask { perform Ask() }
        #|fn mid() -> Box.{0}!Ask { try { ask() } catch { Ask() => resume(perform Ask()) } }
        #|fn box(b : Box.{0}) -> Box.{0} { try { mid() } catch { Ask() => resume(b) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|effect Ask { ctl Ask() -> Bool }
        #|fn ask() -> Prop!Ask { if perform Ask() { Has.{1} } else { Has.{1} } }
        #|fn which() -> Prop { try { ask() } catch { Ask() => resume(true) } }
        #|lemma one() -> Has.{1} === which() { Refl }
        #|lemma zero() -> which() === Has.{0} { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in one: type mismatch
      #|  expected: Has.{1} === which(())
      #|  actual:   Has.{?20} === Has.{?20}
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The ends of paths, the sides of compositions, the clauses of systems and the
/// boundaries of cases are at the same universe levels.
test "safe, attack: universe levels at boundaries" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|fn resize() -> Path[Prop](Has.{1}, Has.{0}) { (i) => Has.{1} }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in resize: type mismatch
      #|  expected: Path(Has.{1}, Has.{0})
      #|  actual:   Path(Has.{?10}, Has.{?11})
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|fn resize() -> Path[Prop](Has.{1}, Has.{0}) { (i) => Has.{1} }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in resize: type mismatch
      #|  expected: Path(Has.{1}, Has.{0})
      #|  actual:   Path(Has.{?10}, Has.{?11})
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|fn l(i : I) -> Prop { hcomp[Prop]((j) => [i = i0 => Has.{1}, i = i1 => Has.{0}], Has.{1}) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in l: the sides do not start at the base when i = i0 || i = i1:
      #|  Has.{0}
      #|  is not
      #|  Has.{1}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|fn l(i : I) -> Prop { comp((j) => Prop, (j) => [i = i0 => Has.{1}, i = i1 => Has.{0}], Has.{1}) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in l: the sides do not start at the base when i = i0 || i = i1:
      #|  Has.{0}
      #|  is not
      #|  Has.{1}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|fn l(i : I, j : I) -> Partial(i || j, Prop) { [i = i1 => Has.{1}, j = i1 => Has.{0}] }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in l: the clauses of the system disagree when i = i1 && j = i1:
      #|  Has.{1}
      #|  is not
      #|  Has.{0}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|fn l(i : I) -> Extension(Prop, i, [i = i1 => Has.{1}]) { inS(Has.{0}) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in l: type mismatch
      #|  expected: Extension(Prop, i, [i = i1 => Has.{1}])
      #|  actual:   Extension(Prop, i, (_) => Has.{0})
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|enum Seg { A
        #| B
        #| L : Path(A, B) }
        #|fn f(t : Seg) -> Prop { match t { A => Has.{1}
        #| B => Has.{0}
        #| L(i) => Has.{1} } }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in f: the case of L(i) does not agree with its boundary when i = i1:
      #|  expected: Has.{0}
      #|  actual:   Has.{1}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|enum Seg { A
        #| B
        #| L : Path(A, B) }
        #|fn f() -> (Seg) -> Prop { let h = (t : Seg) => (match t { A => Has.{1}
        #| B => Has.{0}
        #| L(i) => Has.{1} } : Prop)
        #| h }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in f: the case of L(i) does not agree with its boundary when i = i1:
      #|  expected: Has.{0}
      #|  actual:   Has.{1}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|struct Pair {
        #|  a : Nat
        #|  b : Nat
        #|  p : Path(a, b)
        #|}
        #|fn join(l : (I) -> Nat) -> Pair {
        #|  { a: l(i0), b: l(i1), p: (i) => l(i) }
        #|}
        #|fn bad() -> Pair {
        #|  let mut x : Nat = 0
        #|  let f = () => x
        #|  let a = f()
        #|  x = 1
        #|  let b = f()
        #|  join((i) => hcomp[Nat]((j) => [i = i0 => a, i = i1 => b], a))
        #|}
        #|fn differ(a : Nat, b : Nat, h : a === b) -> Unit {
        #|  match (a, b) {
        #|    (Z, S(k)) => match h { }
        #|    (Z, Z) => println("equal")
        #|    (S(_), _) => println("a is not 0")
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:16:15: error: hcomp: the sides do not start at the base when i = i0 || i = i1:
      #|  b
      #|  is not
      #|  a
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|fn p() -> Path[Prop](Has.{1}, Has.{1}) { (i) => Has.{1} }
        #|fn q() -> Path[Prop](Has.{1}, Has.{1}) { (i) => hcomp((j) => [i = i0 => p()(j), i = i1 => Has.{1}], Has.{1}) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Each call of a closure that shares a `let mut` variable, or reads an array,
/// may give another value, wherever the closure is.
test "safe, attack: calls of closures with state" {
  inspect(
    attack(
      "safe",
      (
        #|struct Pair {
        #|  a : Nat
        #|  b : Nat
        #|  p : a === b
        #|}
        #|fn counter() -> () -> Nat {
        #|  let mut x : Nat = 0
        #|  () => {
        #|    x = S(x)
        #|    x
        #|  }
        #|}
        #|fn bad() -> Pair {
        #|  let next = counter()
        #|  let a = next()
        #|  let b = next()
        #|  { a, b, p: Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:18:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(_, next, a, b) === ?862(_, next, a, b)
      #|hint: `next`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair {
        #|  a : Nat
        #|  b : Nat
        #|  p : a === b
        #|}
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn bad(xs : Array[Nat]) -> Pair {
        #|  let f = () => xs[0]
        #|  let a = f()
        #|  xs[0] = 1
        #|  let b = f()
        #|  { a, b, p: self(a) }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:13:18: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #|  x }
        #| { a: f(), b: f(), p: self(f(())) } }
      ),
    ),
    content=(
      #|t.mbtpp:9:27: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #|  x }
        #| match Some(f) { Some(g) => { let a = g()
        #|   let b = g()
        #|   { a, b, p: self(a) } }
        #|  None => { a: 0, b: 0, p: Refl } } }
      ),
    ),
    content=(
      #|t.mbtpp:11:19: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|struct Bx { f : () -> Nat }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let s : Bx = { f: () => { x = S(x)
        #|  x } }
        #| let a = (s.f)()
        #| let b = (s.f)()
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:12:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|struct Bx { f : () -> Nat }
        #|fn call(s : Bx) -> Nat { (s.f)() }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let s : Bx = { f: () => { x = S(x)
        #|  x } }
        #| let a = call(s)
        #| let b = call(s)
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:13:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let fs = [() => { x = S(x)
        #|  x }]
        #| let g = fs[0]
        #| let a = g()
        #| let b = g()
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:12:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn[A : Type] id2(x : A) -> A { x }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #|  x }
        #| let g = id2(f)
        #| let a = g()
        #| let b = g()
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:13:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #|  x }
        #| let g = (n : Nat) => S(f())
        #| let a = g(0)
        #| let b = g(0)
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:12:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #|  x }
        #| let c = true
        #| let a = (if c { f } else { () => 0 })()
        #| let b = (if c { f } else { () => 0 })()
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:12:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn add_state(k : Nat) -> (Nat) -> Nat { let mut x : Nat = k
        #| (y) => { x = S(x)
        #|  x } }
        #|fn bad() -> Pair {
        #| let g = add_state(0)
        #| let a = g(7)
        #| let b = g(7)
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:13:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|struct Bx { f : () -> Nat }
        #|fn mk() -> Option[Bx] { let mut x : Nat = 0
        #| Some({ f: () => { x = S(x)
        #|  x } }) }
        #|fn bad() -> Pair {
        #| match mk() { None => { a: 0, b: 0, p: Refl }
        #|  Some({ f }) => { let a = f()
        #|   let b = f()
        #|   { a, b, p: self(a) } } } }
      ),
    ),
    content=(
      #|t.mbtpp:14:19: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn twice(f : () -> Nat) -> Nat { S(f()) }
        #|fn bad() -> Pair { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #|  x }
        #| let a = twice(f)
        #| let b = twice(f)
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:12:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|struct C { f : () -> Nat }
        #|fn C::next(self : C) -> Nat { (self.f)() }
        #|fn C::new() -> C { let mut x : Nat = 0
        #| { f: () => { x = S(x)
        #|  x } } }
        #|fn bad() -> Pair { let c = C::new()
        #| let a = c.next()
        #| let b = c.next()
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:14:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn mk() -> (() -> Nat, Unit) { let mut x : Nat = 0
        #| (() => { x = S(x)
        #|  x }, ()) }
        #|fn bad() -> Pair { let (g, _) = mk()
        #| let a = g()
        #| let b = g()
        #| { a, b, p: self(a) } }
      ),
    ),
    content=(
      #|t.mbtpp:12:17: error: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
/// Whether a function reads arrays is not known before the functions that it
/// calls are.
test "safe, attack: a function that reads an array through a later one" {
  inspect(
    attack(
      "safe",
      (
        #|struct Pair {
        #|  a : Nat
        #|  b : Nat
        #|  p : a === b
        #|}
        #|fn first(xs : Array[Nat]) -> Nat {
        #|  second(xs)
        #|}
        #|fn bad(xs : Array[Nat]) -> Pair {
        #|  let a = first(xs)
        #|  xs[0] = S(Z)
        #|  let b = first(xs)
        #|  { a, b, p: Refl }
        #|}
        #|fn second(xs : Array[Nat]) -> Nat {
        #|  xs[0]
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:10:1: error: in bad: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// Programs with such values that are right.
test "safe: names for what is only known when the program runs" {
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn show_(q : Pair) -> Unit { println("\{q.a} \{q.b}") }
        #|fn mk() -> (() -> Nat, Unit) { let mut x : Nat = 0
        #| (() => { x = S(x)
        #|  x }, ()) }
        #|fn main { let (g, _) = mk()
        #| let a = g()
        #| let b = g()
        #| show_({ a: a, b: a, p: Refl })
        #| show_({ a: b, b: b, p: self(b) }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn show_(q : Pair) -> Unit { println("\{q.a} \{q.b}") }
        #|struct Bx { f : () -> Nat }
        #|fn call(s : Bx) -> Nat { (s.f)() }
        #|fn map2(f : (Nat) -> Nat, x : Nat) -> Nat { f(f(x)) }
        #|fn counter() -> () -> Nat { let mut x : Nat = 0
        #| () => { x = S(x)
        #|  x } }
        #|lemma m2() -> map2((x) => S(x), 1) === 3 { Refl }
        #|fn main { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #|  x }
        #| let s : Bx = { f, }
        #| let a = call(s)
        #| show_({ a: a, b: a, p: Refl })
        #| let c = map2((y) => S(f()), 3)
        #| show_({ a: c, b: c, p: Refl })
        #| let d = map2((x) => S(x), 1)
        #| show_({ a: d, b: 3, p: m2() })
        #| let next = counter()
        #| let e = next()
        #| match e { Z => println("z")
        #|   S(k) => show_({ a: S(k), b: S(k), p: Refl }) }
        #| let xs = [1, 2, 3]
        #| println(xs[0])
        #| let g = (x) => x + 1
        #| println(g(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|lemma self(x : Nat) -> x === x { Refl }
        #|fn show_(q : Pair) -> Unit { println("\{q.a} \{q.b}") }
        #|fn f(xs : Array[Nat]) -> Pair {
        #| let g = () => xs[0]
        #| let a = g()
        #| match (a, xs[0]) { (Z, _) => { a: a, b: a, p: Refl }
        #|   (S(k), n) => { a: n, b: n, p: Refl } } }
        #|fn main { show_(f([3])) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pair { a : Nat
        #| b : Nat
        #| p : a === b }
        #|fn f(xs : Array[Nat]) -> Pair {
        #| let a = xs[0]
        #| match a { Z => { a: a, b: a, p: Refl }
        #|   S(k) => { a: S(k), b: a, p: Refl } } }
        #|fn main { println(f([3]).a) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn count() -> Int { let mut n = 0
        #|  let inc = () => { n = n + 1 }
        #|  inc()
        #|  inc()
        #|  n }
        #|struct V(n : Int) { x : Int }
        #|fn mk(n : Int) -> V(n) { { x: n } }
        #|fn use_(n : Int, v : V(n)) -> Int { v.x + n }
        #|fn counter() -> () -> Int { let mut n = 0
        #|  () => { n = n + 1
        #|   n } }
        #|fn two() -> Int { let c = counter()
        #| let a = c()
        #| a + c() }
        #|effect Tick { Tick() -> Int }
        #|fn t3() -> Int { let mut s = 0
        #| try { perform Tick() + perform Tick() } catch { Tick() => { s = s + 1
        #|  resume(s) } } }
        #|lemma t3_ok() -> t3() === 3 { Refl }
        #|fn main {
        #|  match count() == 2 { true => println("two")
        #|    false => println("no") }
        #|  let n = count()
        #|  let v : V(n) = mk(n)
        #|  println(use_(n, v))
        #|  let k = two()
        #|  let v : V(k) = mk(k)
        #|  println(use_(k, v))
        #|  match Int::deq(count(), 2) { Yes(_) => println("yes")
        #|    No(_) => println("no") }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Eq2(a : Int) { MkEq2(a === a) }
        #|fn wrap(x : Int) -> Option[Eq2(x)] { if x == 0 { None } else { Some(MkEq2(Refl)) } }
        #|fn f(xs : Array[Int]) -> String {
        #|  let x = xs[0]
        #|  match wrap(x) { None => "none"
        #|    Some(_) => "some" }
        #|}
        #|fn main { println(f([1])) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A local function gets the variables around it, also the function that it is
/// in, which it may not use.
test "safe: recursive local functions in one another" {
  inspect(
    attack(
      "safe",
      (
        #|fn main {
        #|  fn outer(l : Nat, m0 : Nat) -> Int {
        #|    match l {
        #|      Z => 0
        #|      S(r) => {
        #|        fn inner(m : Nat) -> Int { match m { Z => 0
        #|          S(k) => 1 + inner(k) } }
        #|        inner(m0) + outer(r, m0)
        #|      }
        #|    }
        #|  }
        #|  println(outer(3, 2))
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn main {
        #|  fn outer(l : Nat) -> Int {
        #|    match l {
        #|      Z => 0
        #|      S(r) => {
        #|        fn inner(m : Nat) -> Int { match m { Z => outer(l)
        #|          S(k) => 1 + inner(k) } }
        #|        inner(1)
        #|      }
        #|    }
        #|  }
        #|  println(outer(3))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that the local function outer of main terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum F { }
        #|fn f(n : Nat) -> F {
        #|  fn h(g : (Nat) -> F, m : Nat) -> F { match m { Z => g(m)
        #|     S(k) => h(g, k) } }
        #|  h(f, n)
        #|}
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The type of a `ctl` operation does not show that its result has a value,
/// nor does that of `resume`: the rest of the body may raise an error.
test "safe, attack: values that only effects give" {
  inspect(
    attack(
      "safe",
      (
        #|effect Exc { ctl Throw() -> False }
        #|struct Box { p : (Nat) -> False }
        #|fn f() -> Box!Exc {
        #|  { p: (_) => abort("") }
        #|}
        #|fn h() -> Option[Box] { try { Some(f()) } catch { Throw() => None } }
        #|fn is_some(o : Option[Box]) -> Bool { match o { Some(_) => true
        #|  None => false } }
        #|lemma yes() -> is_some(h()) === true { Refl }
        #|lemma get(o : Option[Box], h : is_some(o) === true) -> False { match o { Some(b) => (b.p)(0)
        #|  None => match h { } } }
        #|lemma bad() -> False { get(h(), yes()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in f: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect Exc { ctl Throw() -> False }
        #|struct Box { p : (Nat) -> False }
        #|fn f() -> Box!Exc {
        #|  { p: (_) => abort("") }
        #|}
        #|fn h() -> Option[Box] { try { Some(f()) } catch { Throw() => None } }
        #|fn is_some(o : Option[Box]) -> Bool { match o { Some(_) => true
        #|  None => false } }
        #|lemma yes() -> is_some(h()) === true { Refl }
        #|lemma get(o : Option[Box], h : is_some(o) === true) -> False { match o { Some(b) => (b.p)(0)
        #|  None => match h { } } }
        #|lemma bad() -> False { get(h(), yes()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in f: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|effect Exc { ctl Throw() -> False }
        #|struct Box { p : (Nat) -> False }
        #|fn f() -> Box!Exc {
        #|  { p: (_) => abort("") }
        #|}
        #|fn h() -> Option[Box] { try { Some(f()) } catch { Throw() => None } }
        #|fn is_some(o : Option[Box]) -> Bool { match o { Some(_) => true
        #|  None => false } }
        #|lemma yes() -> is_some(h()) === true { Refl }
        #|lemma get(o : Option[Box], h : is_some(o) === true) -> False { match o { Some(b) => (b.p)(0)
        #|  None => match h { } } }
        #|lemma bad() -> False { get(h(), yes()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in f: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Err { MkErr(Nat) }
        #|effect Ask { ctl Ask() -> Nat }
        #|struct Box { p : (Nat) -> False }
        #|fn body() -> Box!Ask raise Err {
        #|  let _ = perform Ask()
        #|  raise MkErr(0)
        #|}
        #|fn h() -> Box raise Err {
        #|  try { body() } catch { Ask() => { p: (_) => abort("") } }
        #|}
        #|lemma eq(b : Box) -> (0 : Nat) === 1 { match (b.p)(0) { } }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: in h: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Err { MkErr(Nat) }
        #|effect Ask { ctl Ask() -> Nat }
        #|struct Box { p : (Nat) -> False }
        #|fn body() -> Box!Ask raise Err {
        #|  let _ = perform Ask()
        #|  raise MkErr(0)
        #|}
        #|fn h() -> Option[Box] {
        #|  try { Some(try { body() } catch { Ask() => { p: (_) => abort("") } }) } catch { MkErr(_) => None }
        #|}
        #|fn is_some(o : Option[Box]) -> Bool { match o { Some(_) => true
        #|  None => false } }
        #|lemma yes() -> is_some(h()) === true { Refl }
        #|lemma get(o : Option[Box], h : is_some(o) === true) -> False { match o { Some(b) => (b.p)(0)
        #|  None => match h { } } }
        #|lemma bad() -> False { get(h(), yes()) }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: in h: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The termination check skips the arguments that a function ignores: that a
/// type has a value may not rest on such a parameter.
test "safe, attack: ignored parameters as hypotheses" {
  inspect(
    attack(
      "safe",
      (
        #|lemma bad() -> False {
        #|  fn outer(n : Nat) -> False {
        #|    fn inner(m : Nat) -> False { match m { Z => abort("")
        #|      S(k) => inner(k) } }
        #|    match n { Z => inner(0)
        #|     S(k) => outer(k) }
        #|  }
        #|  outer(0)
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in the local function inner of bad: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn bad(z : Nat) -> 0 === 1 {
        #|  fn outer(n : Nat) -> 0 === 1 {
        #|    fn inner(m : Nat) -> 0 === 1 { match m { Z => abort("")
        #|      S(k) => inner(k) } }
        #|    match n { Z => inner(0)
        #|     S(k) => outer(k) }
        #|  }
        #|  outer(0)
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in the local function inner of bad: abort may not return a value, and the type 0 === 1 is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma ig(h : (Nat) -> False, n : Nat) -> False { abort("") }
        #|lemma a(n : Nat) -> False { b(n) }
        #|lemma b(n : Nat) -> False { ig(a, n) }
        #|lemma bad() -> False { a(0) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in ig: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|#partial
        #|lemma ig(h : (Nat) -> False, n : Nat) -> False { ig(h, n) }
        #|lemma a(n : Nat) -> False { b(n) }
        #|lemma b(n : Nat) -> False { ig(a, n) }
        #|lemma bad() -> False { a(0) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in ig: it is partial, and the type (h : (Nat) -> False, n : Nat) -> False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma ig(h : (Nat) -> False, n : Nat) -> False { abort("") }
        #|lemma a(n : Nat) -> False { ig(a, n) }
        #|lemma bad() -> False { a(0) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: cannot show that a terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// A value of an unknown type may be a closure with state, which an equation
/// shows later.
test "safe, attack: closures hidden by their types" {
  inspect(
    attack(
      "safe",
      (
        #|enum Fn : (Type) -> Type(1) { IsFn : Fn(() -> Nat) }
        #|struct Ex { A : Type
        #|  x : A
        #|  t : Fn(A) }
        #|struct Pair { a : Nat
        #|  b : Nat
        #|  p : a === b }
        #|fn mk() -> Ex { let mut x : Nat = 0
        #|  { A: () -> Nat, x: () => { x = S(x)
        #|   x }, t: IsFn } }
        #|fn bad() -> Pair {
        #|  let e = mk()
        #|  match e {
        #|    { A, x, t } => match t { IsFn => {
        #|      let a = x()
        #|      let b = x()
        #|      { a, b, p: Refl }
        #|    } }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:12:1: error: in bad: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Nat; b : Nat; p : a === b }
        #|struct Hid { T : Type; v : T; e : T === (() -> Nat) }
        #|fn[A : Type, B : Type] coe(e : A === B, x : A) -> B { match e { Refl => x } }
        #|fn mk() -> Hid { let mut x : Nat = 0
        #|  let f : () -> Nat = () => { let y = x
        #|    x = S(x)
        #|    y }
        #|  { T: () -> Nat, v: f, e: Refl } }
        #|fn two() -> Two { let h = mk()
        #|  let g = coe(h.e, h.v)
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:14:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?866(_, h, g, a, b) === ?866(_, h, g, a, b)
      #|hint: `h`, `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Nat; b : Nat; p : a === b }
        #|struct Hid { T : Type; v : T; e : T === (() -> Nat) }
        #|fn[A : Type, B : Type] coe(e : A === B, x : A) -> B { match e { Refl => x } }
        #|fn mk() -> Hid { let mut x : Nat = 0
        #|  let f : () -> Nat = () => { x = S(x)
        #|    x }
        #|  { T: () -> Nat, v: f, e: Refl } }
        #|fn two() -> Two { let h = mk()
        #|  let g = coe(h.e, h.v)
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:13:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?866(_, h, g, a, b) === ?866(_, h, g, a, b)
      #|hint: `h`, `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
/// An effect is not the type of its handlers.
test "effects are not types" {
  inspect(
    attack(
      "safe",
      (
        #|effect Exc { ctl Throw() -> False }
        #|lemma g(c : Exc) -> False { (c.Throw)() }
        #|struct Box { p : (Nat) -> False }
        #|fn f() -> Box!Exc { { p: (_) => g(_) } }
        #|fn f2() -> Exc!Exc { _ }
      ),
    ),
    content=(
      #|t.mbtpp:3:13: error: Exc is an effect, not a type
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Exc { ctl Throw() -> False }
        #|trait Q { q(Self) -> Nat }
        #|impl Q for Exc with q(_) { 1 }
      ),
    ),
    content=(
      #|t.mbtpp:4:12: error: Exc is an effect, not a type
    ),
  )
  inspect(
    attack(
      "axioms",
      (
        #|effect Exc { ctl Throw() -> Int }
        #|fn f(c : Exc) -> Int { 1 }
      ),
    ),
    content=(
      #|t.mbtpp:3:10: error: Exc is an effect, not a type
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect State[S] { Get() -> S
        #| Put(S) -> Unit }
        #|fn[S : Type] twice(f : (S) -> S) -> Unit!State[S] { perform Put(f(perform Get())) }
        #|fn run(n : Nat) -> Nat { let mut s = n
        #|  try { twice[Nat](x => x + 1)
        #|    perform Get() } catch { Get() => resume(s)
        #|    Put(x) => { s = x
        #|      resume(()) } } }
        #|lemma l() -> run(3) === 4 { Refl }
        #|fn main { println(run(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `return` in the arm of a tail-resumptive operation would only give the
/// result of the operation.
test "`return` in the arms of handlers" {
  inspect(
    attack(
      "safe",
      (
        #|effect Get { Get() -> Nat }
        #|fn u() -> Nat!Get { perform Get() + 1 }
        #|fn main { println(try { u() } catch { Get() => { return
        #|  resume(5) } })
        #|  println("after") }
      ),
    ),
    content=(
      #|t.mbtpp:4:50: error: the arm of a tail-resumptive operation ends with `resume`, it cannot `return`
      #|hint: declare the operation with `ctl`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Get { Get() -> Nat }
        #|fn u() -> Nat!Get { perform Get() + 1 }
        #|fn k(b : Bool) -> Nat { let r = try { u() } catch { Get() => { if b { return 5 }
        #|  resume(1) } }
        #|  r * 100 }
        #|fn main { println(k(true))
        #|  println(k(false)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:71: error: the arm of a tail-resumptive operation ends with `resume`, it cannot `return`
      #|hint: declare the operation with `ctl`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Get { ctl Get() -> Nat }
        #|fn u() -> Nat!Get { perform Get() + 1 }
        #|fn k(b : Bool) -> Nat { let r = try { u() } catch { Get() => { if b { return 5 }
        #|  resume(1) } }
        #|  r * 100 }
        #|fn main { println(k(true))
        #|  println(k(false)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The instances in a statement are known when its proof is checked.
test "trait methods in statements" {
  inspect(
    attack(
      "axioms",
      (
        #|trait T1 { val(Self) -> Int }
        #|struct B { x : Int }
        #|impl T1 for B with val(a) { a.x }
        #|lemma e(b : B) -> b.val() === b.x { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait T1 { val(Self) -> Int }
        #|struct B { x : Int }
        #|impl T1 for B with val(a) { a.x }
        #|lemma e(b : B) -> b.val() === b.x { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "axioms",
      (
        #|trait T1 { val(Self) -> Int }
        #|struct B { x : Int }
        #|impl T1 for B with val(a) { a.x }
        #|lemma e(b : B) -> T1::val(b) === b.x { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "axioms",
      (
        #|trait T1 { val(Self) -> Int }
        #|struct B { x : Int }
        #|impl T1 for B with val(a) { a.x }
        #|lemma e(b : B) -> b.x === b.val() { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "axioms",
      (
        #|trait T1 { val(Self) -> Int }
        #|struct B { x : Int }
        #|impl T1 for B with val(a) { a.x }
        #|fn e(b : B) -> b.val() === b.x { let r : b.x === b.x = Refl
        #|  r }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "axioms",
      (
        #|trait T1 { val(Self) -> Int }
        #|struct B { x : Int }
        #|impl T1 for B with val(a) { a.x }
        #|fn f(b : B) -> Unit { let r : b.val() === b.x = Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f() -> (Some(1) == Some(1)) === true { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `Pack` is in the second universe, which the interface does not say, or it
/// does not say what `Pack` is.
test "safe, attack: interfaces with other universe levels" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct Pack {
            #|  A : Type
            #|  up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A
            #|  down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|
            #|pub let pack : Option[Pack]
          ),
          (
            #|pub struct Pack {
            #|  A : Type(1)
            #|  up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A
            #|  down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|pub let pack : Option[Pack] = Some({ A: ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), up: (x) => x, down: (x) => x })
          ),
        ),
      ],
      (
        #|enum Has2.{u} : Prop { MkHas2(A : Type(u), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A, down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) }
        #|lemma small(p : @geo.Pack) -> Has2.{0} { MkHas2(p.A, p.up, p.down) }
      ),
    ),
    content=(
      #|t.mbtpp:3:17: error: @geo.Pack cannot be imported: the interface (.mbti) of its package does not say what it is (its source has other universe levels: its type there is Type(2))
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct Pack {
            #|  A : Type(1)
            #|  up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A
            #|  down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|
            #|pub let pack : Option[Pack]
          ),
          (
            #|pub struct Pack {
            #|  A : Type(1)
            #|  up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A
            #|  down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|pub let pack : Option[Pack] = Some({ A: ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), up: (x) => x, down: (x) => x })
          ),
        ),
      ],
      (
        #|enum Has2.{u} : Prop { MkHas2(A : Type(u), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A, down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) }
        #|lemma small(p : @geo.Pack) -> Has2.{0} { MkHas2(p.A, p.up, p.down) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in small: type mismatch
      #|  expected: Has2.{0}
      #|  actual:   Has2.{?4}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct Pack {
            #|  A : Type(1)
            #|  up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A
            #|  down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|
            #|pub let pack : Option[Pack]
          ),
          (
            #|pub struct Pack {
            #|  A : Type(1)
            #|  up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A
            #|  down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|pub let pack : Option[Pack] = Some({ A: ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), up: (x) => x, down: (x) => x })
          ),
        ),
      ],
      (
        #|enum Has2.{u} : Prop { MkHas2(A : Type(u), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A, down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) }
        #|lemma small(p : @geo.Pack) -> Has2.{1} { MkHas2(p.A, p.up, p.down) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct Pack {
            #|  u : Int
            #|}
            #|
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack]
            #|
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)]
          ),
          (
            #|pub struct Pack { u : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) }
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack] = Some((x) => { u: x })
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)] = Some((p) => p.u)
          ),
        ),
      ],
      (
        #|enum Has2.{u} { MkHas2(A : Type(u), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A, down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) }
        #|fn small() -> Option[Has2.{0}] { match (@geo.up, @geo.down) { (Some(f), Some(g)) => Some(MkHas2(@geo.Pack, f, g))
        #|  _ => None } }
      ),
    ),
    content=(
      #|t.mbtpp:3:97: error: @geo.Pack cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, mk has the type (u : (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) -> @geo.Pack)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack]
            #|
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)]
          ),
          (
            #|pub struct Pack { u : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) }
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack] = Some((x) => { u: x })
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)] = Some((p) => p.u)
          ),
        ),
      ],
      (
        #|enum Has2.{u} { MkHas2(A : Type(u), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A, down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) }
        #|fn small() -> Option[Has2.{0}] { match (@geo.up, @geo.down) { (Some(f), Some(g)) => Some(MkHas2(_, f, g))
        #|  _ => None } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: small uses @geo.Pack, which cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, its type is Type(1))
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The importer does not know `@low.Pack`, or it does.
test "safe, attack: interfaces that mention packages that are not imported" {
  inspect(
    imports(
      [
        (
          "low",
          (
            #|package "u/geo/low"
            #|
            #|pub(all) struct Pack {
            #|  u : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack]
            #|
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)]
          ),
          (
            #|pub(all) struct Pack { u : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) }
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack] = Some((x) => { u: x })
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)] = Some((p) => p.u)
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "u/geo/low",
            #|}
            #|
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> @low.Pack]
            #|
            #|pub let down : Option[(@low.Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)]
          ),
          (
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> @low.Pack] = Some((x) => { u: x })
            #|pub let down : Option[(@low.Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)] = Some((p) => p.u)
          ),
        ),
      ],
      only=Some(["lib"]),
      (
        #|enum Has2.{u} { MkHas2(A : Type(u), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A, down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) }
        #|fn small() -> Option[Has2.{0}] { match (@lib.up, @lib.down) { (Some(f), Some(g)) => Some(MkHas2(_, f, g))
        #|  _ => None } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: small uses @low.Pack, which cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, its type is Type(1))
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "low",
          (
            #|package "u/geo/low"
            #|
            #|pub(all) struct Pack {
            #|  u : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)
            #|}
            #|
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack]
            #|
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)]
          ),
          (
            #|pub(all) struct Pack { u : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) }
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> Pack] = Some((x) => { u: x })
            #|pub let down : Option[(Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)] = Some((p) => p.u)
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "u/geo/low",
            #|}
            #|
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> @low.Pack]
            #|
            #|pub let down : Option[(@low.Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)]
          ),
          (
            #|pub let up : Option[(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> @low.Pack] = Some((x) => { u: x })
            #|pub let down : Option[(@low.Pack) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)] = Some((p) => p.u)
          ),
        ),
      ],
      (
        #|enum Has2.{u} { MkHas2(A : Type(u), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> A, down : (A) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) }
        #|fn small() -> Option[Has2.{1}] { match (@lib.up, @lib.down) { (Some(f), Some(g)) => Some(MkHas2(@low.Pack, f, g))
        #|  _ => None } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The importer would take `Nat` and `not` for those of the Prelude.
test "safe, attack: interfaces that mention private names" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct W {
            #|  g : (x : Nat, y : Nat) -> x === y
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|enum Nat { Only }
            #|pub struct W { g : (x : Nat, y : Nat) -> x === y }
            #|pub let f : Option[W] = Some({ g: (x, y) => match x { Only => match y { Only => Refl } } })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|fn bad() -> Option[B] { match @geo.f { Some(w) => Some({ p: (w.g)(0, 1) })
        #|  None => None } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @geo.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions @geo.Nat, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct W {
            #|  g : (x : Bool) -> not(x) === true
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|fn not(x : Bool) -> Bool { true }
            #|pub struct W { g : (x : Bool) -> not(x) === true }
            #|pub let f : Option[W] = Some({ g: (x) => Refl })
          ),
        ),
      ],
      (
        #|struct B { p : not(true) === true }
        #|fn bad() -> Option[B] { match @geo.f { Some(w) => Some({ p: (w.g)(true) })
        #|  None => None } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @geo.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions @geo.not, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// `@x` is another package for the importer than in the interface.
test "safe, attack: aliases of packages in interfaces" {
  inspect(
    imports(
      [
        (
          "one",
          (
            #|package "u/geo/one"
            #|
            #|pub(all) enum T {
            #|  A
            #|}
          ),
          (
            #|pub(all) enum T {
            #|  A
            #|}
          ),
        ),
        (
          "two",
          (
            #|package "u/geo/two"
            #|
            #|pub(all) enum T {
            #|  A
            #|  B
            #|}
          ),
          (
            #|pub(all) enum T {
            #|  A
            #|  B
            #|}
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "u/geo/one" @x,
            #|}
            #|
            #|pub struct W {
            #|  g : (a : @x.T, b : @x.T) -> a === b
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|pub struct W { g : (a : @one.T, b : @one.T) -> a === b }
            #|pub let f : Option[W] = Some({ g: (a, b) => match a { A => match b { A => Refl } } })
          ),
        ),
      ],
      only=Some(["two", "lib"]),
      rename=a => if a == "two" { "x" } else { a },
      (
        #|struct B { p : @x.T::A === @x.T::B }
        #|fn bad() -> Option[B] { match @lib.f { Some(w) => Some({ p: (w.g)(@x.T::A, @x.T::B) })
        #|  None => None } }
      ),
    ),
    content=(
      #|t.mbtpp:3:67: error: type mismatch
      #|  expected: @one.T
      #|  actual:   @x.T
    ),
  )
}

///|
/// MoonBit++ has no `pub using`.
test "safe, attack: re-exports in interfaces" {
  inspect(
    imports(
      [
        (
          "one",
          (
            #|package "u/geo/one"
            #|
            #|pub struct W {
            #|  g : Bool
            #|}
            #|
            #|pub(all) enum T {
            #|  A
            #|}
            #|
            #|pub fn k() -> Option[W]
          ),
          (
            #|pub struct W { g : Bool }
            #|pub(all) enum T { A }
            #|pub fn k() -> Option[W] { None }
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "u/geo/one",
            #|}
            #|
            #|pub using @one {k}
          ),
          (
            #|pub fn k() -> Int { 5 }
          ),
        ),
      ],
      (
        #|fn bad() -> Option[@one.W] { @lib.k() }
      ),
    ),
    content=(
      #|t.mbtpp:2:30: error: @lib.k cannot be imported: the interface (.mbti) of its package does not say what it is (its source does not define it)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The type of `y` mentions the variable that `Refl` replaces by `f(y)`; a
/// case whose indices cannot be compared stays.
test "safe, attack: equations about the types of variables" {
  inspect(
    attack(
      "safe",
      (
        #|struct Box[n : Nat] { v : Nat }
        #|lemma bad0(x : Nat, f : (Box[x]) -> Nat, y : Box[x], h : x === f(y)) -> False {
        #|  match h { Refl => match y { } }
        #|}
        #|lemma bad() -> False {
        #|  bad0(0, (_) => 0, Box::mk(0), Refl)
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:13: error: cannot decide whether Refl matches x === f(y) (f(y) = x); use `match e as x in T return R`
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|struct Box[n : Nat] { v : Nat }
        #|lemma bad0(x : Nat, f : (Box[x]) -> Nat, y : Box[x], h : x === f(y)) -> False {
        #|  match h { Refl => match y { } }
        #|}
        #|lemma bad() -> False {
        #|  bad0(0, (_) => 0, Box::mk(0), Refl)
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:13: error: cannot decide whether Refl matches x === f(y) (f(y) = x); use `match e as x in T return R`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Box[n : Nat] { v : Nat }
        #|lemma bad0(x : Nat, f : (Box[x]) -> Nat, y : Box[x], h : x === f(y)) -> False {
        #|  match y { }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:3: error: match is not exhaustive; missing case(s):
      #|  y
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Box[n : Nat] { v : Nat }
        #|fn get2(x : Nat, y : Box[x]) -> Nat { y.v }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Without the K rule, `D(Bool, false)` has the element that `Mk` is
/// transported to; `N(Z)` still has none.
test "safe, attack: empty types without the K rule" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum D : (X : Type, x : X) -> Type(1) { Mk : D(Bool, true) }
        #|fn flip(b : Bool) -> Bool { match b { true => false
        #| false => true } }
        #|let flip_iso : Iso(Bool, Bool) = {
        #|  f: flip, g: flip,
        #|  right: (x) => match x { true => Path::refl
        #|    false => Path::refl },
        #|  left: (x) => match x { true => Path::refl
        #|    false => Path::refl },
        #|}
        #|let line : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(flip_iso))
        #|fn d() -> D(Bool, false) {
        #|  transp((i) => D(line(i), transp((j) => line(i && j), !i, true)), i0, Mk)
        #|}
        #|fn bad0(b : Bool, d : D(Bool, false)) -> False { match b { } }
        #|fn bad() -> False { bad0(true, d()) }
      ),
    ),
    content=(
      #|t.mbtpp:16:50: error: match is not exhaustive; missing case(s):
      #|  b
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum D : (X : Type, x : X) -> Type(1) { Mk : D(Bool, true) }
        #|fn f(b : Bool, d : D(Bool, false)) -> Int { match b { true => 1 } }
      ),
    ),
    content=(
      #|t.mbtpp:3:45: error: match is not exhaustive; missing case(s):
      #|  false
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum D : (X : Type, x : X) -> Type(1) { Mk : D(Bool, true) }
        #|fn f(b : Bool, d : D(Bool, false)) -> False { match b { } }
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
        #|enum V : Nat -> Type { Cons[n : Nat](Int) : V(S(n)) }
        #|fn f(b : Bool, v : V(Z)) -> False { match b { } }
        #|suberror Er
        #|fn g(p : (raise Er) === 0) -> False { match p { } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A datatype that has the level of a parameter in its fields is not the same
/// at all levels, though its type parameter does not say its level.
test "safe, attack: levels in the fields of a datatype" {
  inspect(
    attack(
      "safe",
      (
        #|enum Triv : Prop { Tt }
        #|enum Hide.{u}[A : Type(u)] : Type(u + 1) { MkHide(A, Type(u)) }
        #|fn[A : Type] unhide(h : Hide[A]) -> Type { match h { MkHide(_, x) => x } }
        #|fn Small() -> Type { unhide(MkHide(Tt, Type)) } // is `Type`, in `Type`
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in Small: type mismatch
      #|  expected: Hide.{0}[Triv]
      #|  actual:   Hide.{?2}[Triv]
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Triv : Prop { Tt }
        #|enum Hide.{u}[A : Type(u)] : Type(u + 1) { MkHide(A, Type(u)) }
        #|fn[A : Type(1)] unhide(h : Hide[A]) -> Type(1) { match h { MkHide(_, x) => x } }
        #|fn Small() -> Type(1) { unhide(MkHide(Tt, Type(1))) } // is `Type`, in `Type`
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in Small: type mismatch
      #|  expected: Hide.{1}[Triv]
      #|  actual:   Hide.{?2}[Triv]
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Triv : Prop { Tt }
        #|enum Fam.{u}[F : (Nat) -> Type(u)] : Type(u + 1) { MkF(F(Z), Type(u)) }
        #|fn[A : Type(u)] K.{u}(_ : Nat) -> Type(u) { A }
        #|fn[A : Type(1)] mk(a : A) -> Fam[K[A]] { Fam::MkF(a, Type) }
        #|fn[A : Type] un(h : Fam[K[A]]) -> Type { match h { MkF(_, t) => t } }
        #|fn Small() -> Type { un(mk(Tt)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in Small: type mismatch
      #|  expected: Fam.{0}[K]
      #|  actual:   Fam.{1}[K]
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Hide.{u}[A : Type(u)] : Type(u + 1) { MkHide(A, Type(u)) }
        #|fn[A : Type] unhide(h : Hide[A]) -> Type { match h { MkHide(_, x) => x } }
        #|fn small() -> Type { unhide(MkHide((1 : Nat), Nat)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `A : Type` may be a proposition.
test "safe, attack: proofs of an unknown type in termination" {
  inspect(
    attack(
      "safe",
      (
        #|enum Pt : Type(1) { P[A : Type](x : A) }
        #|enum Bad : Prop { Mk(f : (p : Pt) -> Ix(p)) }
        #|enum Ix : (p : Pt) -> Type(1) {
        #|  I[A : Type](x : A) : Ix(P(x))
        #|  J(b : Bad, p : Pt) : Ix(p)
        #|}
        #|lemma lp(b : Bad) -> False {
        #|  match b { Mk(f) => match f(P(b)) { I(x) => lp(x)
        #|    J(c, _) => lp(c) } }
        #|}
        #|lemma bad() -> False { lp(Mk((p) => match p { P(x) => Ix::I(x) })) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Pt : Type(1) { P[A : Prop](x : A) }
        #|enum Bad : Prop { Mk(f : (p : Pt) -> Ix(p)) }
        #|enum Ix : (p : Pt) -> Type(1) {
        #|  I[A : Prop](x : A) : Ix(P(x))
        #|  J(b : Bad, p : Pt) : Ix(p)
        #|}
        #|lemma lp(b : Bad) -> False {
        #|  match b { Mk(f) => match f(P(b)) { I(x) => lp(x)
        #|    J(c, _) => lp(c) } }
        #|}
        #|lemma bad() -> False { lp(Mk((p) => match p { P(x) => Ix::I(x) })) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: cannot show that lp terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Tree[A : Type] { Leaf(A); Node(Tree[A], Tree[A]) }
        #|fn[A : Type] size(t : Tree[A]) -> Nat { match t { Leaf(_) => 1; Node(l, r) => size(l) + size(r) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The constructors of `D` are not all declared yet.
test "safe, attack: a match in the type of a constructor" {
  inspect(
    attack(
      "safe",
      (
        #|enum D { A
        #|  B(x : D, p : (match x { A => Unit }))
        #|  C }
      ),
    ),
    content=(
      #|t.mbtpp:3:17: error: cannot match on a value of D: its constructors are still being declared
    ),
  )
}

///|
/// The ends of a path constructor at the levels of its datatype.
test "safe, attack: path constructors at a universe level" {
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum H.{u} : Type(u + 1) {
        #|  B(Type(u))
        #|  L : Path[H.{u}](H::B(Unit), H::B(Unit))
        #|}
        #|fn f(h : H.{0}) -> Type(2) { match h { B(_) => (Type(1)) -> Type
        #|  L(i) => (Type(1)) -> Type(1) } }
      ),
    ),
    content=(
      #|t.mbtpp:4:3: error: in H::L: type mismatch
      #|  expected: Type(u)
      #|  actual:   Type
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum H : Type(1) {
        #|  B(Type)
        #|  L : Path[H](H::B(Unit), H::B(Unit))
        #|}
        #|fn f(h : H) -> Type(2) { match h { B(_) => (Type(1)) -> Type
        #|  L(i) => (Type(1)) -> Type(1) } }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in f: the case of L(i) does not agree with its boundary when i = i0:
      #|  expected: (Type(1)) -> Type
      #|  actual:   (Type(1)) -> Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum H : Type(1) {
        #|  B(Type)
        #|  N
        #|  L : Path[H](H::N, H::B(Type))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:5:3: error: in H::L: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum H.{u} : Type(u + 1) {
        #|  B(Type(u))
        #|  N(Nat)
        #|  L(x : Type(u)) : Path[H.{u}](H::B(x), H::N(0))
        #|}
        #|fn f(h : H.{1}) -> Nat { match h { B(_) => 0
        #|  N(x) => x
        #|  L(_, i) => 0 } }
        #|fn p() -> Path[H.{0}](H::B(Unit), H::N(0)) { H::L(Unit) }
        #|fn q() -> Path[H.{1}](H::B(Type), H::N(0)) { (i) => H::L(Type, i) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The eta rule and written functions as parameters, at a universe level.
test "safe: datatypes at a universe level" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct Pointed.{u} {
        #|  carrier : Type(u)
        #|  pt : carrier
        #|}
        #|fn eta(m : Pointed.{0}) -> Path[Pointed.{0}](m, { carrier: m.carrier, pt: m.pt }) { (_) => m }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Fam.{u}[F : (Nat) -> Type(u)] : Type(u) { MkF(F(Z)) }
        #|fn un(h : Fam[(_ : Nat) => Nat]) -> Nat { match h { MkF(x) => x } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Levels are small numbers.
test "safe, attack: large universe levels" {
  inspect(
    attack(
      "safe",
      (
        #|enum D : Type { C(Type(2147483647)) }
      ),
    ),
    content=(
      #|t.mbtpp:2:24: parse error: a universe level cannot be greater than 1000, found number 2147483647
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f() -> Type(1001) { Type(1000) }
      ),
    ),
    content=(
      #|t.mbtpp:2:16: parse error: a universe level cannot be greater than 1000, found number 1001
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum D.{u} : Type { C(Type(u + 2147483647)) }
      ),
    ),
    content=(
      #|t.mbtpp:2:32: parse error: a universe level cannot be greater than 1000, found number 2147483647
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f() -> Type(1000) { Type(999) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A `match` on a stuck expression replaces it in the goal, where `Type` is not
/// `Type(1)` and `0.0` is not `-0.0`.
test "safe, attack: what a match replaces in the goal" {
  inspect(
    attack(
      "safe",
      (
        #|enum W { MkW(Prop) }
        #|lemma q(f : (Prop) -> W) ->
        #|  f((Q : Prop) -> ((S : Type(1)) -> (c : (Type) -> S) -> (d : (S) -> Type) -> ((A : Type) -> d(c(A)) === A) -> Q) -> Q) ===
        #|  f((Q : Prop) -> ((S : Type(1)) -> (c : (Type(1)) -> S) -> (d : (S) -> Type(1)) -> ((A : Type(1)) -> d(c(A)) === A) -> Q) -> Q) {
        #|  match f((Q : Prop) -> ((S : Type(1)) -> (c : (Type) -> S) -> (d : (S) -> Type) -> ((A : Type) -> d(c(A)) === A) -> Q) -> Q) { MkW(_) => Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in q: type mismatch
      #|  expected: MkW(_) === f((Q : Prop) -> ((S : Type(1)) -> (c : (Type(1)) -> S) -> (d : (S) -> Type(1)) -> ((A : Type(1)) -> d(c(A)) === A) -> Q) -> Q)
      #|  actual:   MkW(_) === MkW(_)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma q(f : (Double) -> Bool) -> f(0.0) === f(-0.0) {
        #|  match f(0.0) { true => Refl
        #|    false => Refl }
        #|}
        #|fn pos(x : Double) -> Bool { 1.0 / x > 0.0 }
        #|lemma bad() -> false === true { Id::sym(q((x) => pos(x))) }
        #|lemma no(h : false === true) -> False { match h { } }
        #|lemma worse() -> False { no(bad()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:26: error: type mismatch
      #|  expected: true === f(-0)
      #|  actual:   ?862(f) === ?862(f)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn w(b : Bool) -> Bool { b }
        #|lemma q(f : (Double) -> Bool) -> f(0.0) === w(f(0.0)) {
        #|  match f(0.0) { true => Refl; false => Refl }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The pattern `0.0F` matches `-0.0F`.
test "safe, attack: patterns of the type Float" {
  inspect(
    attack(
      "safe",
      (
        #|struct B { v : Float; p : v === 0.0F }
        #|fn f(x : Float) -> B {
        #|  match x {
        #|    0.0F => { v: x, p: Refl }
        #|    _ => { v: 0.0F, p: Refl }
        #|  }
        #|}
        #|fn neg0() -> Float { -(0.0F) }
        #|lemma z() -> neg0() === 0.0F { f(neg0()).p }
        #|fn pos(x : Float) -> Bool { 1.0F / x > 0.0F }
        #|lemma ft(h : false === true) -> False { match h { } }
        #|lemma l1() -> pos(neg0()) === false { Refl }
        #|lemma l2() -> pos(0.0F) === true { Refl }
        #|lemma bad() -> False { ft(Id::cong(pos, z())) }
      ),
    ),
    content=(
      #|t.mbtpp:5:24: error: type mismatch
      #|  expected: x === 0F
      #|  actual:   ?862(x) === ?862(x)
    ),
  )
}

///|
/// What the methods of an unknown instance give may depend on a state.
test "safe, attack: methods of unknown instances" {
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : String; b : String; p : a === b }
        #|fn[T : Show] two(x : T, xs : Array[Int]) -> Two {
        #|  let a = x.to_string()
        #|  xs.push(2)
        #|  let b = x.to_string()
        #|  { a, b, p: Refl }
        #|}
        #|fn check(t : Two) -> Int {
        #|  match String::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in two: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|struct M { mut v : Int }
        #|trait Get { get(Self) -> Int }
        #|impl Get for M with get(self) { self.v }
        #|fn two(m : &Get, r : M) -> Two {
        #|  let a = m.get()
        #|  r.v = 7
        #|  let b = m.get()
        #|  { a, b, p: Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:12:1: error: in two: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait Val { val(Self) -> Nat }
        #|impl Val for Bool with val(_) { c.push(0)
        #| c.size() }
        #|fn[X : Val] h(x : X) -> Unit {
        #|  let a = Val::val(x)
        #|  let b = Val::val(x)
        #|  let p : a === b = Refl
        #|  match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in h: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Val { val(Self) -> Nat }
        #|impl Val for Bool with val(b) { if b { 1 } else { 0 } }
        #|let p : Val::val(true) === 1 = Refl
        #|fn[T : Val] f(x : T) -> Nat { x.val() + x.val() }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Values that depend on a state: the text of an error, code with a splice,
/// and closures with a state in constants, errors and operations.
test "safe, attack: more values that depend on a state" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er(Array[Int]) }
        #|struct Two { a : String; b : String; p : a === b }
        #|fn two(xs : Array[Int], e : Error) -> Two {
        #|  let a = e.to_string()
        #|  xs.push(2)
        #|  let b = e.to_string()
        #|  { a, b, p: Refl }
        #|}
        #|fn check(t : Two) -> Int {
        #|  match String::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:8:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?863(xs, e, a, b) === ?863(xs, e, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|fn two(c : Code[Int], xs : Array[Int]) -> Two {
        #|  let d = code { ${c} + 0 }
        #|  let a = d.run()
        #|  xs[0] = 5
        #|  let b = d.run()
        #|  { a, b, p: Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:14:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?868(c, xs, d, a, b) === ?868(c, xs, d, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|let cnt : () -> Int = { let mut n = 0; () => { n = n + 1; n } }
        #|fn g() -> Int { cnt() }
        #|fn two() -> Two {
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:14:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(_, a, b) === ?862(_, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|suberror Er { Er(() -> Int) }
        #|fn two() -> Two {
        #|  let mut n = 0
        #|  try { raise Er(() => { n = n + 1; n }) } catch {
        #|    Er(f) => { let a = f(); let b = f(); { a, b, p: Refl } }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:13:53: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(_, n, f, a, b) === ?862(_, n, f, a, b)
      #|hint: `f`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|effect S { Send(() -> Int) -> Unit }
        #|fn two() -> Two {
        #|  let mut n = 0
        #|  let mut r : Two = { a: 0, b: 0, p: Refl }
        #|  try { perform Send(() => { n = n + 1; n }) } catch {
        #|    Send(f) => { let a = f(); let b = f(); r = { a, b, p: Refl }; resume() }
        #|  }
        #|  r
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:10:1: error: in two: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The implicit arguments that are found in the arm of a handler.
test "implicit arguments in the arms of handlers" {
  inspect(
    attack(
      "safe",
      (
        #|effect E0 { ctl Nop() -> Unit }
        #|effect D { ctl Down(Type(1)) -> Type }
        #|fn[A : Type] low(p : Id[Type](A)(A)) -> Type { A }
        #|fn shrink(X : Type(1)) -> Type {
        #|  try { perform Down(X) } catch { Nop() => resume(()); Down(x) => { let g = (y : Type(1)) => low((Refl : Id[Type](y)(y))); g(x) } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in shrink: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct B { a : Int; b : Int; p : a === a }
        #|effect T { ctl Send(Int) -> B }
        #|fn two(n : Int) -> B { try { perform Send(1) } catch { Send(f) => { a: f, b: n, p: Refl } } }
        #|fn main { println(two(1).b) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The names of the methods are not those of the parts of a trait object.
test "trait objects with a method `val`" {
  inspect(
    attack(
      "safe",
      (
        #|trait Val { val(Self) -> Nat }
        #|impl Val for Bool with val(_) { 1 }
        #|fn h(x : &Val) -> Nat { x.val() }
        #|fn main { println(h((true : &Val)).to_string()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `0.0 == -0.0`, but they are not the same: the pattern `0.0` says nothing about
/// the value, so it cannot be mixed with path constructors either.
test "safe, attack: float literals and equal floats" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Empty0 {}
        #|enum E[A : Type] : (Type) -> Type(1) { R : E[A](A) }
        #|fn flip(b : Bool) -> Bool { match b { true => false
        #| false => true } }
        #|let flip_iso : Iso(Bool, Bool) = {
        #|  f: flip, g: flip,
        #|  right: (x) => match x { true => Path::refl
        #|    false => Path::refl },
        #|  left: (x) => match x { true => Path::refl
        #|    false => Path::refl },
        #|}
        #|let line : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(flip_iso))
        #|fn pos(x : Float) -> Bool { 1.0F / x > 0.0F }
        #|fn sel(b : Bool, B : Type) -> Type { match b { true => Bool
        #|  false => B } }
        #|fn base0(b : Bool) -> sel(b, Bool) { match b { true => true
        #|  false => true } }
        #|fn f(x : Float, B : Type, e : E[Bool](B)) -> sel(pos(x), B) {
        #|  match (x, e) {
        #|    (0.0F, R) => base0(pos(x))
        #|    (_, R) => base0(pos(x))
        #|  }
        #|}
        #|fn wrong() -> Bool { f(-0.0F, Bool, transp((i) => E[Bool](line(i)), i0, R)) }
        #|fn right() -> Bool { transp((i) => sel(pos(-0.0F), line(i)), i0, base0(pos(-0.0F))) }
        #|fn lhs(B : Type, p : Path(Bool, B)) -> B { f(-0.0F, B, transp((i) => E[Bool](p(i)), i0, R)) }
        #|fn rhs(B : Type, p : Path(Bool, B)) -> B { transp((i) => p(i), i0, true) }
        #|fn thm0() -> Path(lhs(Bool, Path::refl), rhs(Bool, Path::refl)) {
        #|  Path::trans((i) => f(-0.0F, Bool, transp((_) => E[Bool](Bool), i, R)), (i) => transp((_) => Bool, !i, true))
        #|}
        #|fn thm(B : Type, p : Path(Bool, B)) -> Path(lhs(B, p), rhs(B, p)) {
        #|  Path::j(p, (B, p) => Path(lhs(B, p), rhs(B, p)), thm0())
        #|}
        #|fn w() -> Path(lhs(Bool, line), true) { Path::refl }
        #|fn r() -> Path(rhs(Bool, line), false) { Path::refl }
        #|fn T(b : Bool) -> Type { match b { true => Unit
        #|  false => Empty0 } }
        #|fn tf() -> Path(true, false) { Path::trans(Path::sym(w()), Path::trans(thm(Bool, line), r())) }
        #|fn bad0() -> Empty0 { transp((i) => T(tf()(i)), i0, ()) }
        #|lemma bad() -> False { match bad0() { } }
      ),
    ),
    content=(
      #|t.mbtpp:35:41: error: type mismatch
      #|  expected: Path(lhs(Bool, line), true)
      #|  actual:   Path(?1162(_), ?1162(_))
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct FI { x : Float }
        #|enum S1 { Base
        #|  Lp : Path(Base, Base) }
        #|fn f(x : Float, s : S1) -> Int { match (x, s) { (0.0F, Base) => 1
        #|  (0.0F, Lp(_)) => 1
        #|  (_, Base) => 2
        #|  (_, Lp(_)) => 2 } }
        #|lemma a() -> f(0.0F, Base) === 1 { Refl }
        #|lemma b() -> f(-0.0F, Base) === 1 { Refl }
        #|lemma c() -> f(1.5F, Base) === 2 { Refl }
        #|fn main { println(f(-0.0F, Base)) }
      ),
    ),
    content=(
      #|t.mbtpp:5:34: error: the case of Lp(i) does not agree with its boundary when i = i0:
      #|  expected: 1
      #|  actual:   match x { 0F => 1; _ => 2 }
    ),
  )
}

///|
/// Their ends have the levels of the instance of the datatype, and may determine
/// that a use must say them.
test "safe, attack: the levels of path constructors" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|// Hurkens for a small type `A` with `sigma` and `tau`
        #|fn P(X : Type(_)) -> Type(_) { (X) -> Prop }
        #|
        #|lemma lem0(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  p : (A) -> Prop, h : (x : A) -> (sigma(x)(p)) -> p(x)) -> p(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x))) {
        #|  h(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x)))(
        #|    bwd((p) => (x : A) -> (sigma(x)(p)) -> p(x), p, (x) => (s) => h(tau(sigma(x)))(bwd(sigma(x), p, s))))
        #|}
        #|
        #|lemma hurkens(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  fwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, sigma(tau(t))(p)) -> t((a) => p(tau(sigma(a))))) -> False {
        #|  let delta : (A) -> Prop = (y) => ((p : (A) -> Prop) -> (sigma(y)(p)) -> p(tau(sigma(y)))) -> False
        #|  let om : ((A) -> Prop) -> Prop = (p) => (x : A) -> (sigma(x)(p)) -> p(x)
        #|  lem0(A, sigma, tau, bwd, delta,
        #|    (x) => (h2) => (h3) => h3(delta)(h2)((p) => (s) => h3((y) => p(tau(sigma(y))))(fwd(sigma(x), p, s))))(
        #|    (p) => (h) => lem0(A, sigma, tau, bwd, (y) => p(tau(sigma(y))), fwd(om, p, h)))
        #|}
        #|
        #|// the universe of Hurkens; it is in `Type(1)`
        #|let U : Type(1) = (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop
        #|
        #|// a type of `Type(u)` has `U` as a retract
        #|enum Has.{u} : Prop {
        #|  MkHas(A : Type(u), up : (U) -> A, down : (A) -> U,
        #|    to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))),
        #|    from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x))
        #|}
        #|
        #|lemma large() -> Has.{1} {
        #|  MkHas(U, (x) => x, (x) => x, (q, x, h) => h, (q, x, h) => h)
        #|}
        #|
        #|fn wrap(a : Type, down : (a) -> U, t : ((a) -> Prop) -> Prop) -> U {
        #|  (X) => (k) => (p) => t((y) => p(k(down(y)(X)(k))))
        #|}
        #|
        #|fn Tau(a : Type, up : (U) -> a, down : (a) -> U) -> (((a) -> Prop) -> Prop) -> a { (t) => up(wrap(a, down, t)) }
        #|
        #|fn Sigma(a : Type, up : (U) -> a, down : (a) -> U) -> (a) -> ((a) -> Prop) -> Prop { (y) => down(y)(a)(Tau(a, up, down)) }
        #|
        #|fn At(a : Type, up : (U) -> a, down : (a) -> U, p : (a) -> Prop) -> (U) -> Prop { (w) => w(a)(Tau(a, up, down))(p) }
        #|
        #|lemma small(h : Has.{0}) -> False {
        #|  match h {
        #|    MkHas(a, up, down, to, from) => {
        #|      hurkens(a, Sigma(a, up, down), Tau(a, up, down),
        #|        (t, p, h) => to(At(a, up, down, p), wrap(a, down, t), h),
        #|        (t, p, h) => from(At(a, up, down, p), wrap(a, down, t), h))
        #|    }
        #|  }
        #|}
        #|
        #|enum H.{u} : Type(1) {
        #|  B(Prop)
        #|  N
        #|  L : Path[H.{u}](H::B((Q : Prop) -> ((A : Type(u), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q), H::N)
        #|}
        #|// the end of `L` in `H.{1}` is `B(.. Type(1) ..)`; the kernel takes `B(.. Type(u) ..)`, where `u` is now the level of `f`
        #|fn f.{u}(h : H.{1}) -> Prop {
        #|  match h {
        #|    B(x) => x
        #|    N => (Q : Prop) -> ((A : Type(u), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
        #|    L(i) => (Q : Prop) -> ((A : Type(u), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
        #|  }
        #|}
        #|let l1 : Path[H.{1}](H::B((Q : Prop) -> ((A : Type(1), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q), H::N) = H::L
        #|lemma big() -> (Q : Prop) -> ((A : Type(1), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q { (_) => (k) => k(U, (x) => x, (x) => x, (q, x, h) => h, (q, x, h) => h) }
        #|fn tr(x : H.{1}, y : H.{1}, p : Path[H.{1}](x, y), h : f.{0}(x)) -> f.{0}(y) { transp((i) => f.{0}(p(i)), i0, h) }
        #|fn end() -> (Q : Prop) -> ((A : Type(0), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q { tr(H::B.{1}((Q : Prop) -> ((A : Type(1), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q), H::N.{1}, l1, big()) }
        #|lemma bad() -> False { small(end()(Has.{0})((a, up, down, to, from) => MkHas(a, up, down, to, from))) }
      ),
    ),
    content=(
      #|t.mbtpp:62:1: error: in f: the case of L.{1}(i) does not agree with its boundary when i = i0:
      #|  expected: (Q : Prop) -> ((A : Type(1), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
      #|  actual:   (Q : Prop) -> ((A : Type(u), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum H.{u} {
        #|  B(Prop)
        #|  N
        #|  L : Path[H.{u}](H::B((Q : Prop) -> ((S : Type(1)) -> (c : (Type(u)) -> S) -> (d : (S) -> Type(u)) -> ((A : Type(u)) -> d(c(A)) === A) -> Q) -> Q), H::N)
        #|}
        #|fn f.{v}(h : H.{v}) -> Prop {
        #|  match h {
        #|    B(x) => x
        #|    N => (Q : Prop) -> ((S : Type(1)) -> (c : (Type(v)) -> S) -> (d : (S) -> Type(v)) -> ((A : Type(v)) -> d(c(A)) === A) -> Q) -> Q
        #|    L(i) => (Q : Prop) -> ((S : Type(1)) -> (c : (Type(v)) -> S) -> (d : (S) -> Type(v)) -> ((A : Type(v)) -> d(c(A)) === A) -> Q) -> Q
        #|  }
        #|}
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
        #|// Hurkens for a small type `A` with `sigma` and `tau`
        #|fn P(X : Type(_)) -> Type(_) { (X) -> Prop }
        #|
        #|lemma lem0(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  p : (A) -> Prop, h : (x : A) -> (sigma(x)(p)) -> p(x)) -> p(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x))) {
        #|  h(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x)))(
        #|    bwd((p) => (x : A) -> (sigma(x)(p)) -> p(x), p, (x) => (s) => h(tau(sigma(x)))(bwd(sigma(x), p, s))))
        #|}
        #|
        #|lemma hurkens(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  fwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, sigma(tau(t))(p)) -> t((a) => p(tau(sigma(a))))) -> False {
        #|  let delta : (A) -> Prop = (y) => ((p : (A) -> Prop) -> (sigma(y)(p)) -> p(tau(sigma(y)))) -> False
        #|  let om : ((A) -> Prop) -> Prop = (p) => (x : A) -> (sigma(x)(p)) -> p(x)
        #|  lem0(A, sigma, tau, bwd, delta,
        #|    (x) => (h2) => (h3) => h3(delta)(h2)((p) => (s) => h3((y) => p(tau(sigma(y))))(fwd(sigma(x), p, s))))(
        #|    (p) => (h) => lem0(A, sigma, tau, bwd, (y) => p(tau(sigma(y))), fwd(om, p, h)))
        #|}
        #|
        #|// the universe of Hurkens; it is in `Type(1)`
        #|let U : Type(1) = (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop
        #|
        #|// a type of `Type(u)` has `U` as a retract
        #|enum Has.{u} : Prop {
        #|  MkHas(A : Type(u), up : (U) -> A, down : (A) -> U,
        #|    to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))),
        #|    from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x))
        #|}
        #|
        #|lemma large() -> Has.{1} {
        #|  MkHas(U, (x) => x, (x) => x, (q, x, h) => h, (q, x, h) => h)
        #|}
        #|
        #|fn wrap(a : Type, down : (a) -> U, t : ((a) -> Prop) -> Prop) -> U {
        #|  (X) => (k) => (p) => t((y) => p(k(down(y)(X)(k))))
        #|}
        #|
        #|fn Tau(a : Type, up : (U) -> a, down : (a) -> U) -> (((a) -> Prop) -> Prop) -> a { (t) => up(wrap(a, down, t)) }
        #|
        #|fn Sigma(a : Type, up : (U) -> a, down : (a) -> U) -> (a) -> ((a) -> Prop) -> Prop { (y) => down(y)(a)(Tau(a, up, down)) }
        #|
        #|fn At(a : Type, up : (U) -> a, down : (a) -> U, p : (a) -> Prop) -> (U) -> Prop { (w) => w(a)(Tau(a, up, down))(p) }
        #|
        #|lemma small(h : Has.{0}) -> False {
        #|  match h {
        #|    MkHas(a, up, down, to, from) => {
        #|      hurkens(a, Sigma(a, up, down), Tau(a, up, down),
        #|        (t, p, h) => to(At(a, up, down, p), wrap(a, down, t), h),
        #|        (t, p, h) => from(At(a, up, down, p), wrap(a, down, t), h))
        #|    }
        #|  }
        #|}
        #|
        #|enum Triv : Prop { Tt }
        #|enum H.{u}[A : Type(u)] : Type(max(u, 1)) {
        #|  B(Prop)
        #|  N
        #|  L : Path[H[A]](H::B((Q : Prop) -> ((A : Type(u), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q), H::N)
        #|}
        #|// `H[Triv]` is one type for all `u`: the level is only in the end of `L`
        #|fn[A : Type] f.{u}(a : A, h : H[A]) -> Prop {
        #|  match h {
        #|    B(x) => x
        #|    N => (Q : Prop) -> ((A : Type(u), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
        #|    L(i) => (Q : Prop) -> ((A : Type(u), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
        #|  }
        #|}
        #|fn[A : Type(1)] l1(a : A) -> Path[H[A]](H::B((Q : Prop) -> ((A : Type(1), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q), H::N) { H::L }
        #|lemma big() -> (Q : Prop) -> ((A : Type(1), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q { (_) => (k) => k(U, (x) => x, (x) => x, (q, x, h) => h, (q, x, h) => h) }
        #|fn[A : Type] tr(a : A, x : H[A], y : H[A], p : Path[H[A]](x, y), h : f.{0}(a, x)) -> f.{0}(a, y) { transp((i) => f.{0}(a, p(i)), i0, h) }
        #|fn end() -> (Q : Prop) -> ((A : Type(0), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q { tr(Tt, H::B((Q : Prop) -> ((A : Type(1), up : (U) -> A, down : (A) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q), H::N, l1(Tt), big()) }
        #|lemma bad() -> False { small(end()(Has.{0})((a, up, down, to, from) => MkHas(a, up, down, to, from))) }
      ),
    ),
    content=(
      #|t.mbtpp:63:1: error: in f: the case of L.{?15}(i) does not agree with its boundary when i = i0:
      #|  expected: (Q : Prop) -> ((A1 : Type, up : (U) -> A1, down : (A1) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
      #|  actual:   (Q : Prop) -> ((A1 : Type(u), up : (U) -> A1, down : (A1) -> U, to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))), from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x)) -> Q) -> Q
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum H.{u} : Type(u + 1) {
        #|  B(Type(u))
        #|  N
        #|  L(X : Type(u)) : Path(B(X), N)
        #|}
        #|fn q0(i : I) -> H.{1} { H::L.{1}(Type)(i) }
        #|fn q1(i : I) -> H.{0} { H::L(Nat)(i) }
        #|fn q2(i : I) -> H.{1} { H::L.{1}(Type, i) }
        #|enum Tr.{u}[A : Type(u)] : Type(u) { In(A)
        #|  Sq(x : Tr[A], y : Tr[A]) : Path(x, y) }
        #|fn[A : Type, B : Type] mp(f : (A) -> B, t : Tr[A]) -> Tr[B] { match t { In(x) => In(f(x))
        #|  Sq(x, y, i) => Sq(mp(f, x), mp(f, y), i) } }
        #|fn big(t : Tr[Type]) -> Tr[Type] { t }
        #|enum T2 { Pt
        #|  P : Path(Pt, Pt)
        #|  S : Path[Path[T2](Pt, Pt)](P, P) }
        #|fn t2(t : T2) -> Int { match t { Pt => 1
        #|  P(_) => 1
        #|  S(_, _) => 1 } }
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
        #|enum T2 { Pt
        #|  P : Path(Pt, Pt)
        #|  S : Path[Path[T2](Pt, Pt)](P, P) }
        #|let a : Path[Path[T2](T2::Pt, T2::Pt)]((i) => T2::P(i), (i) => T2::P(i)) = T2::S
        #|fn t2(t : T2) -> Int { match t { Pt => 1
        #|  P(_) => 1
        #|  S(_, _) => 1 } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// What an instance computes to must not depend on a solution that is taken back,
/// and its constructors are those of the other instances of the datatype.
test "safe, attack: instances whose levels are not known yet" {
  inspect(
    attack(
      "safe",
      (
        #|// Hurkens for a small type `A` with `sigma` and `tau`
        #|fn P(X : Type(_)) -> Type(_) { (X) -> Prop }
        #|
        #|lemma lem0(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  p : (A) -> Prop, h : (x : A) -> (sigma(x)(p)) -> p(x)) -> p(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x))) {
        #|  h(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x)))(
        #|    bwd((p) => (x : A) -> (sigma(x)(p)) -> p(x), p, (x) => (s) => h(tau(sigma(x)))(bwd(sigma(x), p, s))))
        #|}
        #|
        #|lemma hurkens(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  fwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, sigma(tau(t))(p)) -> t((a) => p(tau(sigma(a))))) -> False {
        #|  let delta : (A) -> Prop = (y) => ((p : (A) -> Prop) -> (sigma(y)(p)) -> p(tau(sigma(y)))) -> False
        #|  let om : ((A) -> Prop) -> Prop = (p) => (x : A) -> (sigma(x)(p)) -> p(x)
        #|  lem0(A, sigma, tau, bwd, delta,
        #|    (x) => (h2) => (h3) => h3(delta)(h2)((p) => (s) => h3((y) => p(tau(sigma(y))))(fwd(sigma(x), p, s))))(
        #|    (p) => (h) => lem0(A, sigma, tau, bwd, (y) => p(tau(sigma(y))), fwd(om, p, h)))
        #|}
        #|
        #|// the universe of Hurkens; it is in `Type(1)`
        #|let U : Type(1) = (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop
        #|
        #|// a type of `Type(u)` has `U` as a retract
        #|enum Has.{u} : Prop {
        #|  MkHas(A : Type(u), up : (U) -> A, down : (A) -> U,
        #|    to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))),
        #|    from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x))
        #|}
        #|
        #|lemma large() -> Has.{1} {
        #|  MkHas(U, (x) => x, (x) => x, (q, x, h) => h, (q, x, h) => h)
        #|}
        #|
        #|fn wrap(a : Type, down : (a) -> U, t : ((a) -> Prop) -> Prop) -> U {
        #|  (X) => (k) => (p) => t((y) => p(k(down(y)(X)(k))))
        #|}
        #|
        #|fn Tau(a : Type, up : (U) -> a, down : (a) -> U) -> (((a) -> Prop) -> Prop) -> a { (t) => up(wrap(a, down, t)) }
        #|
        #|fn Sigma(a : Type, up : (U) -> a, down : (a) -> U) -> (a) -> ((a) -> Prop) -> Prop { (y) => down(y)(a)(Tau(a, up, down)) }
        #|
        #|fn At(a : Type, up : (U) -> a, down : (a) -> U, p : (a) -> Prop) -> (U) -> Prop { (w) => w(a)(Tau(a, up, down))(p) }
        #|
        #|lemma small(h : Has.{0}) -> False {
        #|  match h {
        #|    MkHas(a, up, down, to, from) => {
        #|      hurkens(a, Sigma(a, up, down), Tau(a, up, down),
        #|        (t, p, h) => to(At(a, up, down, p), wrap(a, down, t), h),
        #|        (t, p, h) => from(At(a, up, down, p), wrap(a, down, t), h))
        #|    }
        #|  }
        #|}
        #|
        #|// `F.{?m}` is an instance whose level is not found yet. The unifier first compares the arguments of the two `G(..)`:
        #|// it takes ?m = 0, unfolds `F.{?m}`, which gives the global `F0.{?m}` the body `Has.{0}`, and fails at `true` / `false`.
        #|// It goes back, finds ?m = 1, but `F0.{?m}` is still `Has.{0}`.
        #|fn F0.{u}(_ : Nat) -> Prop { Has.{u} }
        #|fn F.{u}(n : Nat) -> Prop { F0.{u}(n) }
        #|enum And2[A : Prop, B : Prop] : Prop { MkAnd(A, B) }
        #|enum Imp[B : Prop, A : Prop] : Prop { MkImp((A) -> B) }
        #|fn G(a : Prop, b : Prop, s : Bool, c : Prop) -> Prop { match s { true => And2[c, b]
        #|  false => And2[a, b] } }
        #|lemma src.{u}() -> Imp[G((x : Type(u)) -> (0 : Nat) === 0, F.{u}(0), false, (x : Type(1)) -> (0 : Nat) === 0), F.{u}(0)] {
        #|  MkImp((h) => MkAnd((x) => Refl, h))
        #|}
        #|lemma tgt() -> Imp[G((x : Type(0)) -> (0 : Nat) === 0, Has.{0}, true, (x : Type(1)) -> (0 : Nat) === 0), F.{1}(0)] { src() }
        #|lemma bad() -> False { match tgt() { MkImp(k) => match k(large()) { MkAnd(_, h) => small(h) } } }
      ),
    ),
    content=(
      #|t.mbtpp:68:1: error: in tgt: type mismatch
      #|  expected: Imp[G((x : Type) -> 0 === 0, Has.{0}, true, (x : Type(1)) -> 0 === 0), F.{1}(0)]
      #|  actual:   Imp[G((x : Type) -> 0 === 0, F.{?18}(0), false, (x : Type(1)) -> 0 === 0), F.{?18}(0)]
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// Hurkens for a small type `A` with `sigma` and `tau`
        #|fn P(X : Type(_)) -> Type(_) { (X) -> Prop }
        #|
        #|lemma lem0(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  p : (A) -> Prop, h : (x : A) -> (sigma(x)(p)) -> p(x)) -> p(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x))) {
        #|  h(tau((p) => (x : A) -> (sigma(x)(p)) -> p(x)))(
        #|    bwd((p) => (x : A) -> (sigma(x)(p)) -> p(x), p, (x) => (s) => h(tau(sigma(x)))(bwd(sigma(x), p, s))))
        #|}
        #|
        #|lemma hurkens(A : Type, sigma : (A) -> ((A) -> Prop) -> Prop, tau : (((A) -> Prop) -> Prop) -> A,
        #|  bwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, t((a) => p(tau(sigma(a))))) -> sigma(tau(t))(p),
        #|  fwd : (t : ((A) -> Prop) -> Prop, p : (A) -> Prop, sigma(tau(t))(p)) -> t((a) => p(tau(sigma(a))))) -> False {
        #|  let delta : (A) -> Prop = (y) => ((p : (A) -> Prop) -> (sigma(y)(p)) -> p(tau(sigma(y)))) -> False
        #|  let om : ((A) -> Prop) -> Prop = (p) => (x : A) -> (sigma(x)(p)) -> p(x)
        #|  lem0(A, sigma, tau, bwd, delta,
        #|    (x) => (h2) => (h3) => h3(delta)(h2)((p) => (s) => h3((y) => p(tau(sigma(y))))(fwd(sigma(x), p, s))))(
        #|    (p) => (h) => lem0(A, sigma, tau, bwd, (y) => p(tau(sigma(y))), fwd(om, p, h)))
        #|}
        #|
        #|// the universe of Hurkens; it is in `Type(1)`
        #|let U : Type(1) = (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop
        #|
        #|// a type of `Type(u)` has `U` as a retract
        #|enum Has.{u} : Prop {
        #|  MkHas(A : Type(u), up : (U) -> A, down : (A) -> U,
        #|    to : (q : (U) -> Prop, x : U, q(x)) -> q(down(up(x))),
        #|    from : (q : (U) -> Prop, x : U, q(down(up(x)))) -> q(x))
        #|}
        #|
        #|lemma large() -> Has.{1} {
        #|  MkHas(U, (x) => x, (x) => x, (q, x, h) => h, (q, x, h) => h)
        #|}
        #|
        #|fn wrap(a : Type, down : (a) -> U, t : ((a) -> Prop) -> Prop) -> U {
        #|  (X) => (k) => (p) => t((y) => p(k(down(y)(X)(k))))
        #|}
        #|
        #|fn Tau(a : Type, up : (U) -> a, down : (a) -> U) -> (((a) -> Prop) -> Prop) -> a { (t) => up(wrap(a, down, t)) }
        #|
        #|fn Sigma(a : Type, up : (U) -> a, down : (a) -> U) -> (a) -> ((a) -> Prop) -> Prop { (y) => down(y)(a)(Tau(a, up, down)) }
        #|
        #|fn At(a : Type, up : (U) -> a, down : (a) -> U, p : (a) -> Prop) -> (U) -> Prop { (w) => w(a)(Tau(a, up, down))(p) }
        #|
        #|lemma small(h : Has.{0}) -> False {
        #|  match h {
        #|    MkHas(a, up, down, to, from) => {
        #|      hurkens(a, Sigma(a, up, down), Tau(a, up, down),
        #|        (t, p, h) => to(At(a, up, down, p), wrap(a, down, t), h),
        #|        (t, p, h) => from(At(a, up, down, p), wrap(a, down, t), h))
        #|    }
        #|  }
        #|}
        #|
        #|// `F.{?m}` is an instance whose level is not found yet. The unifier first compares the arguments of the two `G(..)`:
        #|// it takes ?m = 0, unfolds `F.{?m}`, which gives the global `F0.{?m}` the body `Has.{0}`, and fails at `true` / `false`.
        #|// It goes back, finds ?m = 1, but `F0.{?m}` is still `Has.{0}`.
        #|fn F0.{u}(_ : Nat) -> Prop { Has.{u} }
        #|fn F.{u}(n : Nat) -> Prop { F0.{u}(n) }
        #|enum And2[A : Prop, B : Prop] : Prop { MkAnd(A, B) }
        #|enum Imp[B : Prop, A : Prop] : Prop { MkImp((A) -> B) }
        #|fn G(a : Prop, b : Prop, s : Bool, c : Prop) -> Prop { match s { true => And2[c, b]
        #|  false => And2[a, b] } }
        #|lemma src.{u}() -> Imp[G((x : Type(u)) -> (0 : Nat) === 0, F.{u}(0), false, (x : Type(1)) -> (0 : Nat) === 0), F.{u}(0)] {
        #|  MkImp((h) => MkAnd((x) => Refl, h))
        #|}
        #|lemma tgt() -> Imp[G((x : Type(0)) -> (0 : Nat) === 0, Has.{1}, true, (x : Type(1)) -> (0 : Nat) === 0), F.{1}(0)] { src() }
        #|lemma good() -> (0 : Nat) === 0 { match tgt() { MkImp(k) => match k(large()) { MkAnd(_, h) => Refl } } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum D.{u} : (Nat) -> Type(u + 1) { C(Type(u)) : D.{u}(0) }
        #|fn f.{u}(n : Nat, d : D.{u}(n)) -> Nat { match d { C(_) => 5 } }
        #|lemma l() -> f.{0}(0, D::C.{0}(Nat)) === 5 { Refl }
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
        #|enum H.{u} : Type(u + 1) { C(Type(u))
        #| N
        #| L : Path[H.{u}](H::N, H::N) }
        #|fn f.{u}(d : H.{u}) -> Nat { match d { C(_) => 5
        #|  N => 4
        #|  L(i) => 4 } }
        #|fn l() -> Path(f.{0}(H::C.{0}(Nat)), 5) { Path::refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum D.{u} : (Nat) -> Type(u + 1) { C(Type(u)) : D.{u}(0)
        #| E : D.{u}(0) }
        #|fn F() -> Type(2) { let x : D.{0}(0) = D::C(Nat)
        #| match x { C(_) => (Type(0)) -> Type(1)
        #|  _ => (Type(1)) -> Type(0) } }
        #|// false: `F()` takes the first case
        #|lemma l() -> F() === ((Type(1)) -> Type(0)) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in l: type mismatch
      #|  expected: F(()) === ((Type(1)) -> Type)
      #|  actual:   F(()) === F(())
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum D.{u} : Type(u + 1) { C(Type(u))
        #| E }
        #|fn f() -> Nat { let x : D.{0} = D::C(Nat)
        #| match x { C(_) => 1
        #|  E => 2 } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// In a match with a `return` clause, by an error, by a function that they are
/// given, in a constant, and from a function that is defined later.
test "safe, attack: closures that tell the state of the program" {
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|fn main { let t = two(); println(t.a); println(t.b); println(check(t)) }
        #|fn mk() -> Option[() -> Int] { let mut x = 0; Some(() => { x = x + 1; x }) }
        #|// without `return Two` it is rejected (B1_control)
        #|fn two() -> Two {
        #|  match mk() return Two {
        #|    Some(g) => { let a = g(); let b = g(); { a, b, p: Refl } }
        #|    None => { a: 0, b: 0, p: Refl }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:12:1: error: in two: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|fn main { let t = two(); println(t.a); println(t.b); println(check(t)) }
        #|suberror E1 { E1 }
        #|fn mk() -> () -> Unit raise E1 {
        #|  let mut x = 0
        #|  () => { x = x + 1; if x == 2 { raise E1 } }
        #|}
        #|fn h(g : () -> Unit raise E1) -> Int { try { g(); 1 } catch { _ => 0 } }
        #|fn two() -> Two {
        #|  let g = mk()
        #|  let a = h(g)
        #|  let b = h(g)
        #|  { a, b, p: Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:20:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?895(_, g, a, b) === ?895(_, g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|fn main { let t = two(); println(t.a); println(t.b); println(check(t)) }
        #|fn mk() -> ((Int) -> Unit) -> Unit {
        #|  let mut x = 0
        #|  k => { x = x + 1; k(x) }
        #|}
        #|fn h(g : ((Int) -> Unit) -> Unit) -> Int { let mut r = 0; g(v => { r = v }); r }
        #|fn two() -> Two {
        #|  let g = mk()
        #|  let a = h(g)
        #|  let b = h(g)
        #|  { a, b, p: Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:19:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?895(_, g, a, b) === ?895(_, g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|fn main { let t = two(); println(t.a); println(t.b); println(check(t)) }
        #|let xs : Array[Int] = [0]
        #|fn bump() -> Int { xs[0] = xs[0] + 1; xs[0] }
        #|let c1 : Int = bump()
        #|let c2 : Int = bump()
        #|fn two() -> Two { { a: c1, b: c2, p: Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:14:38: error: type mismatch
      #|  expected: c1 === c2
      #|  actual:   ?895(_) === ?895(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check(t : Two) -> Int {
        #|  match Int::deq(t.a, t.b) {
        #|    Yes(_) => 0
        #|    No(n) => match n(t.p) { }
        #|  }
        #|}
        #|fn main { let t = two(); println(t.a); println(t.b); println(check(t)) }
        #|fn two() -> Two {
        #|  let g = mk()
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
        #|// declared before `two`, it is rejected (B2_control is of this shape)
        #|fn mk() -> () -> Int { let mut x = 0; () => { x = x + 1; x } }
      ),
    ),
    content=(
      #|t.mbtpp:10:1: error: in two: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// Proofs are erased: they cannot `return` or `break`, nor be what an operation
/// gives.
test "safe, attack: proofs that leave the function" {
  // (a function that gives a proof is erased with all its `return`s)
  inspect(
    attack(
      "safe",
      (
        #|fn even(n : Nat, m : Nat, h : n === m) -> n === m {
        #|  if n.to_int() > 3 { return h }
        #|  let k : n === m = match Nat::deq(m, 0) { Yes(_) => return h; No(_) => h }
        #|  return k
        #|}
        #|lemma same(n : Nat) -> n === n { return Refl }
        #|fn main {
        #|  let f : (Nat) -> 0 === 0 = _ => { return Refl }
        #|  let p = f(1)
        #|  println(1)
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Q { n : Int; p : n === 5 }
        #|fn check(q : Q) -> Int {
        #|  match Int::deq(q.n, 5) { Yes(_) => 0; No(ne) => match ne(q.p) { } }
        #|}
        #|fn h(n : Int) -> Int {
        #|  let p : n === 5 = match Int::deq(n, 5) { Yes(e) => e; No(_) => return -1 }
        #|  let q : Q = { n, p }
        #|  println(q.n)
        #|  check(q)
        #|}
        #|fn main { println(h(5)); println(h(1)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:3: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn g8(n : Int) -> Int { let p : n === 5 = { return 3 }; n }
        #|fn g9(n : Int) -> Int {
        #|  let mut r = 0
        #|  while r < 2 { r = r + 1; let p : n === 5 = { break }; r = 10 }
        #|  r
        #|}
        #|fn h1(n : Int) -> Int {
        #|  let mut r = 0
        #|  for i = 0; i < 3; i = i + 1 { r = r + 1; let p : n === 5 = { continue }; r = r + 100 }
        #|  r
        #|}
        #|lemma l8() -> g8(1) === 3 { Refl }
        #|lemma l9() -> g9(1) === 1 { Refl }
        #|lemma l1() -> h1(1) === 3 { Refl }
        #|fn main { println(g8(1)); println(g9(1)); println(h1(1)) }
      ),
    ),
    content=(
      #|t.mbtpp:2:25: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ab { Ab() -> 1 === 1 }
        #|fn g(n : Int) -> Int {
        #|  let mut x = n
        #|  let r = try { match perform Ab() { Refl => 100 } } catch {
        #|    Ab() => { x = x + 1; resume(Refl) }
        #|  }
        #|  r + x
        #|}
        #|lemma l() -> g(1) === 102 { Refl }
        #|fn main {
        #|  println(g(1))
        #|  println(match Int::deq(g(1), 102) { Yes(_) => 0; No(n) => match n(l()) { } })
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:5:23: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ab { ctl Ab(Int) -> 1 === 2 }
        #|fn g(n : Int) -> Int { try { match perform Ab(n) { p => 100 } } catch { Ab(k) => k + 10 } }
        #|fn main { println(g(1)) }
      ),
    ),
    content=(
      #|t.mbtpp:3:36: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
}

///|
/// Of a variable, or given to a function. Functions that are not known are taken
/// to do what their types say.
test "safe, attack: proofs that call lambdas" {
  inspect(
    attack(
      "safe",
      (
        #|fn main { let mut x = 0; let g = () => { x = x + 1; x }; let p : 1 === 1 = { let _ = g(); Refl }; println(x) }
      ),
    ),
    content=(
      #|t.mbtpp:2:58: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn ap(g : () -> Int) -> Int { g() }
        #|fn main {
        #|  let xs = [0]
        #|  let p : 1 === 1 = { let _ = ap(() => { xs[0] = 5; 1 }); Refl }
        #|  println(xs[0])
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:5:3: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn two(f : () -> Int raise Failure) -> Int raise Failure { f() }
        #|fn even(n : Nat) -> Bool { match n { Z => true; S(m) => odd(m) } }
        #|fn odd(n : Nat) -> Bool { match n { Z => false; S(m) => even(m) } }
        #|lemma e4() -> even(4) === true { Refl }
        #|fn[A, B] mp(f : (A) -> B, xs : List[A]) -> List[B] { match xs { Nil => Nil; Cons(x, r) => Cons(f(x), mp(f, r)) } }
        #|fn[A] len(xs : List[A]) -> Nat { match xs { Nil => 0; Cons(_, r) => S(len(r)) } }
        #|lemma[A, B] mp_len(f : (A) -> B, xs : List[A]) -> len(mp(f, xs)) === len(xs) { match xs { Nil => Refl; Cons(x, r) => Id::cong((n) => S(n), mp_len(f, r)) } }
        #|lemma use(f : (Int) -> Int, xs : List[Int]) -> len(mp(f, xs)) === len(xs) { mp_len(f, xs) }
        #|let k : Int = 3
        #|let k2 : Int = k + 1
        #|lemma kk() -> k2 === 4 { Refl }
        #|struct Mon { op : (Int, Int) -> Int; e : Int; l : (x : Int) -> op(e, x) === x }
        #|fn um(m : Mon, x : Int) -> Int { let p : (m.op)(m.e, x) === x = (m.l)(x); let q : (m.op)(m.e, m.e) === m.e = (m.l)((m.e)); x }
        #|let fs : Option[(Int) -> Int] = Some((x) => x + 1)
        #|lemma ff() -> (match fs { Some(f) => f(1); None => 0 }) === 2 { Refl }
        #|fn main { println(um({ op: (x, y) => y, e: 0, l: (x) => Refl }, 5)); println(k2) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Sg { op(Self, Self) -> Self }
        #|impl Sg for Int with op(a, b) { a + b }
        #|struct Law[T : Sg] { assoc : (a : T, b : T, c : T) -> Sg::op(Sg::op(a, b), c) === Sg::op(a, Sg::op(b, c)) }
        #|fn[T : Sg] g(l : Law[T], a : T, b : T) -> T {
        #|  let p : Sg::op(Sg::op(a, b), Sg::op(a, b)) === Sg::op(a, Sg::op(b, Sg::op(a, b))) = (l.assoc)(a, b, Sg::op(a, b))
        #|  a
        #|}
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Their constructors are.
test "safe: what is known of values with closures" {
  inspect(
    attack(
      "safe",
      (
        #|let table : Array[Int] = [7]
        #|fn first() -> Int { table[0] }
        #|let hook : Option[() -> Int] = Some(first)
        #|fn main {
        #|  match hook { Some(f) => println(f()); None => println(0) }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn main {
        #|  let add = (y : Int) => (x : Int) => x + y
        #|  let a = add(1)(3)
        #|  let q : a === 4 = Refl
        #|  println(a)
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(pb : Bool) -> Int {
        #|  let q : Option[(Int, Int)] = Some({ let mut m : (Int, Int) = (1, 2); if pb { m = (3, 4) }; m })
        #|  match q { Some((3, 7)) => 1;  _ => 3 }
        #|}
        #|fn main { println(f(true)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// It doubled with each one.
test "the time to check a chain of `+`" {
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Int) -> Int { n + 1 }
        #|fn t() -> String {
        #|  "\{f(0)},\{f(1)},\{f(2)},\{f(3)},\{f(4)},\{f(5)},\{f(6)},\{f(7)},\{f(8)},\{f(9)},\{f(10)},\{f(11)},"
        #|}
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The new functions are not known to terminate because the old ones do.
test "safe, attack: a package replaces a type of the Prelude and its functions" {
  inspect(
    attack(
      "safe",
      (
        #|enum List[A] { Nil2; Cons2(A, List[A]) }
        #|fn List::rev_append(n : Nat) -> False { List::map(n) }
        #|fn List::map(n : Nat) -> False { List::rev_append(n) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: cannot show that List::rev_append, List::map terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum List[A] { Fn((A) -> False) }
        #|enum Bad { MkBad(List[Bad]) }
      ),
    ),
    content=(
      #|t.mbtpp:3:12: error: Bad is not strictly positive: the constructor MkBad takes Bad as an argument of List, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn Nat::pow(n : Nat, m : Nat) -> Nat { match m { Z => 0
        #|  S(k) => Nat::pow(n, k) } }
        #|lemma l() -> Nat::pow(3, 1) === 0 { Refl }
        #|fn[A : Eq] same(x : A, y : A) -> Bool { let f = () => x == y
        #|  f() }
        #|let k : Bool = same(1, 1)
        #|lemma kk() -> k === true { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: types that may contain closures" {
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E(() -> Nat) }
        #|fn mk() -> Error { let mut n : Nat = 0
        #|  try { raise E(() => { n = n + 1
        #|    n }) } catch { e => e } }
        #|fn ask(e : Error) -> Nat { try { raise e } catch { E(f) => f()
        #|  _ => 0 } }
        #|fn t() -> Unit {
        #|  let e = mk()
        #|  let a = ask(e)
        #|  let b = ask(e)
        #|  let p : a === b = Refl
        #|  match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
        #|fn main { t() }
      ),
    ),
    content=(
      #|t.mbtpp:12:21: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(_, e, a, b) === ?862(_, e, a, b)
      #|hint: `e`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct D { b : Bool; v : match b { true => () -> Nat; false => Nat } }
        #|fn get(b : Bool, v : match b { true => () -> Nat; false => Nat }) -> Nat { match b { true => v(); false => v } }
        #|fn ask(d : D) -> Nat { get(d.b, d.v) }
        #|fn mk() -> D { let mut n : Nat = 0
        #|  { b: true, v: () => { n = n + 1
        #|    n } } }
        #|fn t() -> Unit {
        #|  let e = mk()
        #|  let a = ask(e)
        #|  let b = ask(e)
        #|  let p : a === b = Refl
        #|  match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
        #|fn main { t() }
      ),
    ),
    content=(
      #|t.mbtpp:12:21: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?864(_, e, a, b) === ?864(_, e, a, b)
      #|hint: `e`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe, attack: defaults that are never used" {
  inspect(
    attack(
      "safe",
      (
        #|pub fn f(n : Nat, x~ : False = abort("")) -> False { x }
      ),
    ),
    content=(
      #|t.mbtpp:2:5: error: in the default of x in f: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// Whether `Option`'s `==` gives the same value each time depends on that of its
/// elements.
test "safe: known instances of known functions" {
  inspect(
    attack(
      "safe",
      (
        #|let z : Bool = Some(3) == Some(4)
        #|lemma l() -> z === false { Refl }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait R { rd(Self) -> Nat }
        #|struct Box { xs : Array[Nat] }
        #|impl R for Box with rd(b) { b.xs[0] }
        #|fn[A : R] both(x : A) -> Unit {
        #|  let f = () => R::rd(x)
        #|  let a = f()
        #|  let c = f()
        #|  let p : a === c = Refl
        #|  match Nat::deq(a, c) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in both: type mismatch
      #|  expected: a === c
      #|  actual:   a === a
      #|hint: `a`, `c` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait R { rd(Self) -> Nat }
        #|struct Box { xs : Array[Nat] }
        #|impl R for Box with rd(b) { b.xs[0] }
        #|fn[A : R] mk(x : A) -> () -> Nat { () => R::rd(x) }
        #|fn t(b : Box) -> Unit {
        #|  let f = mk(b)
        #|  let a = f()
        #|  b.xs[0] = 1
        #|  let c = f()
        #|  let p : a === c = Refl
        #|  match Nat::deq(a, c) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
        #|fn main { t({ xs: [0] }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in t: type mismatch
      #|  expected: a === c
      #|  actual:   a === a
      #|hint: `a`, `c` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// An element of `D(x)` can be moved to `D(y)` along any equivalence of `x` and `y`,
/// and remembers it.
test "safe, attack: datatypes smaller than their indices, with univalence" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|
        #|// a "small" equality: its index is in Type(2), it is in Type
        #|enum Small[A : Type(2), x : A] : A -> Type(0) {
        #|  R : Small[A, x](x)
        #|}
        #|fn[X : Type(1), Y : Type(1)] conv(s : Small[Type(1), X](Y), x : X) -> Y {
        #|  match s { R => x }
        #|}
        #|fn[X : Type(1), Y : Type(1)] small(p : Path(X, Y)) -> Small[Type(1), X](Y) {
        #|  transp((i) => Small[Type(1), X](p(i)), i0, R)
        #|}
        #|fn[X : Type(1), Y : Type(1)] conv_small(p : Path(X, Y), x : X) -> Path(conv(small(p), x), transport(p, x)) {
        #|  Path::j(p, (Z, q) => Path(conv(small(q), x), transport(q, x)), Path::trans(Path::cong(transport_refl(R), (s : Small[Type(1), X](X)) => conv(s, x)), Path::sym(transport_refl(x))))
        #|}
        #|
        #|// ---- stable propositions, up to equality ----
        #|enum Box[P : Prop] : Type { In(P) }
        #|struct Om {
        #|  X : Type
        #|  pr : IsProp(X)
        #|  st : (((X) -> False) -> False) -> X
        #|}
        #|fn[X : Type] set_of(h : IsProp(X), a : X, b : X, p : Path(a, b), q : Path(a, b)) -> Path(p, q) {
        #|  (j) => (i) => hcomp((k) => [i = i0 => h(a, a)(k), i = i1 => h(a, b)(k), j = i0 => h(a, p(i))(k), j = i1 => h(a, q(i))(k)], a)
        #|}
        #|fn[X : Type] prop_prop(f : IsProp(X), g : IsProp(X)) -> Path(f, g) {
        #|  (i) => (a, b) => set_of(f, a, b, f(a, b), g(a, b))(i)
        #|}
        #|fn om_eq(A : Om, B : Om, f : (A.X) -> B.X, g : (B.X) -> A.X) -> Path(A, B) {
        #|  let l : Path(A.X, B.X) = Equiv::ua(Equiv::from_iso({ f: f, g: g, right: (y) => B.pr(f(g(y)), y), left: (x) => A.pr(g(f(x)), x) }))
        #|  let pr : PathP((i) => IsProp(l(i)), A.pr, B.pr) = IsProp::path[(i) => IsProp(l(i))]((i) => (p, q) => prop_prop(p, q), A.pr, B.pr)
        #|  let st : PathP((i) => (((l(i)) -> False) -> False) -> l(i), A.st, B.st) =
        #|    IsProp::path[(i) => (((l(i)) -> False) -> False) -> l(i)]((i) => (p, q) => (j) => (n) => pr(i)(p(n), q(n))(j), A.st, B.st)
        #|  (i) => { X: l(i), pr: pr(i), st: st(i) }
        #|}
        #|fn no_eq(a : False, b : False) -> Path(a, b) { match a { } }
        #|// the negation of P
        #|fn neg(P : Prop) -> Om {
        #|  {
        #|    X: Box[(P) -> False],
        #|    pr: (a, b) => match a { In(p) => match b { In(q) => (i) => In((x : P) => no_eq(p(x), q(x))(i)) } },
        #|    st: (n) => In((x : P) => n((b) => match b { In(p) => p(x) })),
        #|  }
        #|}
        #|
        #|// exclusive or
        #|fn xor(A : Om, B : Om) -> Om { neg((((A.X) -> B.X) -> ((B.X) -> A.X) -> False) -> False) }
        #|fn x_in(A : Om, B : Om, h : ((A.X) -> B.X) -> ((B.X) -> A.X) -> False) -> xor(A, B).X { In((k) => k(h)) }
        #|lemma x_out(A : Om, B : Om, x : xor(A, B).X, u : (A.X) -> B.X, v : (B.X) -> A.X) -> False {
        #|  match x { In(n) => n((h) => h(u)(v)) }
        #|}
        #|fn[A : Type] no(f : False) -> A { match f { } }
        #|fn xor_xor(A : Om, F : Om) -> Path(xor(xor(A, F), F), A) {
        #|  om_eq(xor(xor(A, F), F), A,
        #|    (n) => A.st((na) => x_out(xor(A, F), F, n,
        #|      (m) => F.st((nf) => x_out(A, F, m, (a) => no(na(a)), (f) => no(nf(f)))),
        #|      (f) => x_in(A, F, (u) => (v) => na(v(f))))),
        #|    (a) => x_in(xor(A, F), F, (u) => (v) => {
        #|      let nf : (F.X) -> False = (f) => x_out(A, F, v(f), (_) => f, (_) => a)
        #|      nf(u(x_in(A, F, (u2) => (_) => nf(u2(a)))))
        #|    }))
        #|}
        #|
        #|// ---- Hurkens' universe ----
        #|fn P(X : Type) -> Type(1) { (X) -> Prop }
        #|fn PP(X : Type) -> Type(1) { (P(X)) -> Prop }
        #|fn T() -> Type(1) { (X : Type) -> ((PP(X)) -> X) -> (P(X)) -> Om }
        #|fn U() -> Type(1) { (X : Type) -> ((PP(X)) -> X) -> PP(X) }
        #|
        #|fn flip(F : T(), t : T()) -> T() { (X) => (f) => (p) => xor(t(X)(f)(p), F(X)(f)(p)) }
        #|fn flip_flip(F : T(), t : T()) -> Path(flip(F, flip(F, t)), t) {
        #|  (i) => (X) => (f) => (p) => xor_xor(t(X)(f)(p), F(X)(f)(p))(i)
        #|}
        #|fn flips(F : T()) -> Iso(T(), T()) {
        #|  { f: (t) => flip(F, t), g: (t) => flip(F, t), right: (t) => flip_flip(F, t), left: (t) => flip_flip(F, t) }
        #|}
        #|
        #|// the small type
        #|let S0 : Type = Small[Type(1), T()](T())
        #|let bot : T() = (_) => (_) => (_) => neg((False) -> False)
        #|fn into(u : U()) -> S0 {
        #|  small(Equiv::ua(Equiv::from_iso(flips((X) => (f) => (p) => neg((u(X)(f)(p)) -> False)))))
        #|}
        #|fn[X : Type(1), x : X, y : X] psubst(p : Path(x, y), m : (X) -> Prop, h : m(x)) -> m(y) { transp((i) => m(p(i)), i0, h) }
        #|fn pos(A : Om) -> Prop { ((A.X) -> False) -> False }
        #|fn out(s : S0) -> U() { (X) => (f) => (p) => pos(conv(s, bot)(X)(f)(p)) }
        #|fn F_of(u : U()) -> T() { (X) => (f) => (p) => neg((u(X)(f)(p)) -> False) }
        #|fn val(u : U()) -> Path(conv(into(u), bot), flip(F_of(u), bot)) {
        #|  Path::trans(conv_small(Equiv::ua(Equiv::from_iso(flips(F_of(u)))), bot), Equiv::ua_beta(Equiv::from_iso(flips(F_of(u))), bot))
        #|}
        #|fn b_of(X : Type, f : (PP(X)) -> X, p : P(X)) -> Om { bot(X)(f)(p) }
        #|lemma pos_of(u : U(), X : Type, f : (PP(X)) -> X, p : P(X), h : u(X)(f)(p)) -> out(into(u))(X)(f)(p) {
        #|  psubst(Path::sym(val(u)), (t : T()) => pos(t(X)(f)(p)),
        #|    (n) => n(x_in(b_of(X, f, p), F_of(u)(X)(f)(p), (_) => (v) => match v(In((k) => k(h))) { In(z) => z((q) => q) })))
        #|}
        #|lemma of_pos(u : U(), X : Type, f : (PP(X)) -> X, p : P(X), h : out(into(u))(X)(f)(p)) -> ((u(X)(f)(p)) -> False) -> False {
        #|  (nu) => psubst(val(u), (t : T()) => pos(t(X)(f)(p)), h)((x) =>
        #|    x_out(b_of(X, f, p), F_of(u)(X)(f)(p), x, (b) => no(match b { In(k) => k((q) => q) }), (y) => no(match y { In(k) => k(nu) })))
        #|}
        #|
        #|// Hurkens, A simplification of Girard's paradox, for the small type S0
        #|fn u_of(t : PP(S0)) -> U() { (X) => (f) => (p) => t((x) => p(f(out(x)(X)(f)))) }
        #|fn tau(t : PP(S0)) -> S0 { into(u_of(t)) }
        #|fn sigma(s : S0) -> PP(S0) { out(s)(S0)((t : PP(S0)) => tau(t)) }
        #|fn ts(p : P(S0)) -> P(S0) { (x) => p(tau(sigma(x))) }
        #|lemma e_in(t : PP(S0), p : P(S0), h : t(ts(p))) -> sigma(tau(t))(p) {
        #|  pos_of(u_of(t), S0, (t : PP(S0)) => tau(t), p, h)
        #|}
        #|lemma e_out(t : PP(S0), p : P(S0), h : sigma(tau(t))(p)) -> ((t(ts(p))) -> False) -> False {
        #|  of_pos(u_of(t), S0, (t : PP(S0)) => tau(t), p, h)
        #|}
        #|fn om(p : P(S0)) -> Prop { (x : S0) -> (sigma(x)(p)) -> p(x) }
        #|let omega : S0 = tau(om)
        #|fn delta(y : S0) -> Prop { ((p : P(S0)) -> (sigma(y)(p)) -> ((p(tau(sigma(y)))) -> False) -> False) -> False }
        #|lemma lem0(p : P(S0), h : (x : S0) -> (sigma(x)(p)) -> p(x)) -> p(omega) {
        #|  h(omega)(e_in(om, p, (x) => (k) => h(tau(sigma(x)))(e_in(sigma(x), p, k))))
        #|}
        #|lemma lem2(d : (p : P(S0)) -> (sigma(omega)(p)) -> ((p(tau(sigma(omega)))) -> False) -> False) -> False {
        #|  lem0(delta, (x) => (h2) => (h3) => h3(delta)(h2)((dl) => dl((p) => (h) => (n) =>
        #|    e_out(sigma(x), p, h)((k) => h3(ts(p))(k)(n)))))(d)
        #|}
        #|lemma bad() -> False {
        #|  lem2((p) => (h) => (n) => e_out(om, p, h)((k) => n(lem0(ts(p), k))))
        #|}
        #|fn main { println("ok") }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in Small: the universe level 2 is not below 0: Small has an index of type A, which is in Type(2), so it cannot be in Type (with cubical, it has copies of the equations between the indices)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|// should be rejected: the index is in Type(1), the datatype in Type
        #|enum Small[A : Type(1), x : A] : A -> Type(0) {
        #|  R : Small[A, x](x)
        #|}
        #|let copy_of_the_equivalences_of_a_large_type : Type = Small[Type, Nat](Bool)
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in Small: the universe level 1 is not below 0: Small has an index of type A, which is in Type(1), so it cannot be in Type (with cubical, it has copies of the equations between the indices)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum D : Prop -> Type { K : D(False) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in D: the universe level 1 is not below 0: D has an index of type Prop, which is in Type(1), so it cannot be in Type (with cubical, it has copies of the equations between the indices)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum D : Prop -> Type(1) { K : D(False) }
        #|enum V[A] : A -> Type { W(x : A) : V[A](x) }
        #|enum Fib[A, B, f : (A) -> B] : B -> Type { F(n : A) : Fib[A, B, f](f(n)) }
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
        #|enum Id2[A : Type(1)] : (A, A) -> Type(1) { Rf[x : A] : Id2[A](x, x) }
        #|lemma s[A : Type(1)](x : A, y : A, p : Id2[A](x, y)) -> Id2[A](y, x) { match p { Rf => Rf } }
        #|struct W2 { a : Type; b : Type; e : Id2[Type](a, b) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The accessibility predicate can be defined with a parameter. With an
/// impredicative `Prop`, `(A : Prop) -> (A) -> A` may give back what it is in.
test "safe: recursion through functions that change the parameters" {
  inspect(
    attack(
      "safe",
      (
        #|enum N[x : Nat] { Mk(h : (y : Nat) -> N[y]); Le }
        #|fn f(x : Nat, a : N[x]) -> Nat { match a { Mk(h) => f(0, h(0)); Le => 0 } }
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Lt : (Nat, Nat) -> Prop { L(n : Nat) : Lt(n, S(n)) }
        #|enum Acc[A : Type, R : (A, A) -> Prop, x : A] : Prop { Mk(h : (y : A) -> (R(y, x)) -> Acc[A, R, y]) }
        #|fn[A : Type, R : (A, A) -> Prop, P : (A) -> Type] wf(step : (x : A) -> ((y : A) -> (R(y, x)) -> P(y)) -> P(x), x : A, a : Acc[A, R, x]) -> P(x) { match a { Mk(h) => step(x)((y) => (r) => wf[A, R, P](step, y, h(y)(r))) } }
        #|lemma acc(n : Nat) -> Acc[Nat, (a, b) => Lt(a, b), n] { match n {
        #|  Z => Mk((y) => (r) => match r { })
        #|  S(m) => Mk((y) => (r) => match r { L(_) => acc(m) }) } }
        #|fn down(n : Nat) -> Nat { wf[Nat, (a, b) => Lt(a, b), (_) => Nat]((x) => (rec) => match x { Z => 0
        #|  S(m) => rec(m)(L(m)) + 2 }, n, acc(n)) }
        #|lemma four() -> down(2) === 4 { Refl }
        #|fn main { println(down(3).to_string()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Q : Prop { Mk(f : (A : Prop) -> (A) -> A) }
        #|fn g(q : Q) -> False { match q { Mk(f) => g(f(Q)(q)) } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: cannot show that g terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Box[A : Prop] : Prop { B(A) }
        #|enum Q[X : Type(1), F : (X) -> Prop] : Prop { Mk(f : (x : X) -> (F(x)) -> Box[F(x)]) }
        #|fn g(q : Q[Prop, (x) => x]) -> False { match q { Mk(f) => match f(Q[Prop, (x) => x])(q) { B(r) => g(r) } } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: cannot show that g terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Box[A : Prop] : Prop { B(A) }
        #|enum Q : Prop { Mk(f : (x : Prop) -> (x) -> Box[x]) }
        #|fn g(q : Q) -> False { match q { Mk(f) => match f(Q)(q) { B(r) => g(r) } } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: cannot show that g terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// Only the arms of a handler are not closures.
test "safe, attack: a closure as the argument of an operation" {
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check_(t : Two) -> String {
        #|  match t { { a: 1, b: 2, p } => match p { }; _ => "fine" }
        #|}
        #|effect Pk { Pk(() -> Int) -> (() -> Int) }
        #|fn mk() -> () -> Int {
        #|  let mut x = 0
        #|  try { perform Pk(() => { x = x + 1; x }) } catch { Pk(g) => resume(g) }
        #|}
        #|fn two() -> Two {
        #|  let g = mk()
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
        #|fn main { println(check_(two())) }
      ),
    ),
    content=(
      #|t.mbtpp:15:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(_, g, a, b) === ?862(_, g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check_(t : Two) -> String {
        #|  match t { { a: 1, b: 2, p } => match p { }; _ => "fine" }
        #|}
        #|effect Pk { ctl Pk(() -> Int) -> (() -> Int) }
        #|fn mk() -> () -> Int {
        #|  let mut x = 0
        #|  try { perform Pk(() => { x = x + 1; x }) } catch { Pk(g) => resume(g) }
        #|}
        #|fn two() -> Two {
        #|  let g = mk()
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
        #|fn main { println(check_(two())) }
      ),
    ),
    content=(
      #|t.mbtpp:15:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(_, g, a, b) === ?862(_, g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|effect Pk { Pk(() -> Int) -> (() -> Int) }
        #|fn mk() -> () -> Int {
        #|  let mut x = 0
        #|  try { perform Pk(() => { x = x + 1; x }) } catch { Pk(g) => resume(g) }
        #|}
        #|fn two() -> Two {
        #|  let mut z = 0 // (so that the type checker runs it)
        #|  let g = mk()
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
        #|lemma no(p : (1 : Int) === 2) -> False { match p { } }
        #|lemma bad() -> False { no(two().p) }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:13:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(_, z, g, a, b) === ?862(_, z, g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe, attack: what is known of a function does not depend on the order" {
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check_(t : Two) -> String {
        #|  match t { { a: 1, b: 2, p } => match p { }; _ => "fine" }
        #|}
        #|fn two() -> Two {
        #|  let g = mk()
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
        #|fn mk() -> () -> Int { mk1() }
        #|fn mk1() -> () -> Int { let mut x = 0; () => { x = x + 1; x } }
        #|fn main { println(check_(two())) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in two: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check_(t : Two) -> String {
        #|  match t { { a: 1, b: 2, p } => match p { }; _ => "fine" }
        #|}
        #|let cnt : () -> Int = mk()
        #|fn two() -> Two {
        #|  let a = cnt()
        #|  let b = cnt()
        #|  { a, b, p: Refl }
        #|}
        #|fn mk() -> () -> Int { let mut x = 0; () => { x = x + 1; x } }
        #|fn main { println(check_(two())) }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in two: type mismatch
      #|  expected: a === b
      #|  actual:   mk((), ()) === mk((), ())
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, attack: closures that leave a function by an error or an operation" {
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check_(t : Two) -> String {
        #|  match t { { a: 1, b: 2, p } => match p { }; _ => "fine" }
        #|}
        #|suberror Er { Er(() -> Int) }
        #|fn f() -> Int raise Er {
        #|  let mut x = 0
        #|  raise Er(() => { x = x + 1; x })
        #|}
        #|fn conv() -> () -> Int { try { ignore(f()); () => 0 } catch { Er(g) => g } }
        #|fn two() -> Two {
        #|  let g = conv()
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
        #|fn main { println(check_(two())) }
      ),
    ),
    content=(
      #|t.mbtpp:16:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?863(_, g, a, b) === ?863(_, g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int; p : a === b }
        #|fn check_(t : Two) -> String {
        #|  match t { { a: 1, b: 2, p } => match p { }; _ => "fine" }
        #|}
        #|effect Snd { ctl Snd(() -> Int) -> Unit }
        #|fn f() -> Unit!Snd {
        #|  let mut x = 0
        #|  let h : () -> Int = () => { x = x + 1; x }
        #|  perform Snd(h)
        #|}
        #|fn conv() -> () -> Int { try { f(); () => 0 } catch { Snd(g) => g } }
        #|fn two() -> Two {
        #|  let g = conv()
        #|  let a = g()
        #|  let b = g()
        #|  { a, b, p: Refl }
        #|}
        #|fn main { println(check_(two())) }
      ),
    ),
    content=(
      #|t.mbtpp:17:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?863(_, g, a, b) === ?863(_, g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe: the type of a block does not mention its variables" {
  inspect(
    attack(
      "safe",
      (
        #|struct Two { a : Int; b : Int;p : a === b }
        #|fn pr(x : Int) -> x === x { Refl }
        #|fn f(y : Int) -> Int { let p = { let mut b = 3; pr(b) }; 1 }
        #|fn main { println(f(3)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:34: error: the type of this block depends on its local variables: b === b
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|#extension(purity)
        #|fn pr(x : Int) -> x === x { Refl }
        #|fn f(y : Int) -> Int { match { let mut b = 3; pr(b) } { Refl => 1 } }
        #|fn main { println(f(3)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:32: error: the type of this block depends on its local variables: b === b
    ),
  )
}

///|
test "safe: values that are only known when the program runs, in proofs" {
  inspect(
    attack(
      "safe",
      (
        #|lemma pr(x : Int) -> x === x { Refl }
        #|fn f(y : Int) -> Int { let b = later(y); let p = pr(b); b }
        #|fn later(y : Int) -> Int { let a = [y]; a[0] }
        #|fn main { println(f(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma l(x : Int) -> x === x { Refl }
        #|fn main {
        #|  let mut n = 0
        #|  let g = () => { n = n + 1; n }
        #|  let v = g()
        #|  let p = l(v) // v is a number
        #|  println(v)
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E(Int) }
        #|fn f(o : Bool) -> Int { if (try { raise E(1) } catch { E(k) if o => true; _ => false }) { 1 } else { 2 } }
        #|fn main { println(f(true)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A parameter that the definition of a datatype changes tells nothing about the
/// fields of a part.
test "safe, attack: calls whose changed parameters give back the function" {
  inspect(
    attack(
      "safe",
      (
        #|enum D[P : Prop] : Prop {
        #|  Leaf(x : P)
        #|  Mk(f : (Q : Prop) -> (Q) -> D[Q])
        #|}
        #|lemma k(d : D[False]) -> False {
        #|  match d {
        #|    Leaf(x) => x
        #|    Mk(f) => g(f(D[False])(Mk(f)))
        #|  }
        #|}
        #|lemma g(d : D[D[False]]) -> False {
        #|  match d {
        #|    Leaf(x) => k(x)
        #|    Mk(f) => k(Mk(f))
        #|  }
        #|}
        #|lemma bad() -> False {
        #|  k(Mk((Q) => (q) => Leaf(q)))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that k, g terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Box[A : Type] : Prop { B(a : A) }
        #|enum T[A : Prop] : Type { Leaf(x : A)
        #| Mk(f : (P : Prop) -> (P) -> T[P]) }
        #|lemma k(d : T[False]) -> False { match d { Leaf(x) => x
        #| Mk(f) => g(f(Box[T[False]])(B(Mk(f)))) } }
        #|lemma g(d : T[Box[T[False]]]) -> False { match d { Leaf(x) => match x { B(t) => k(t) }
        #| Mk(f) => k(Mk(f)) } }
        #|lemma bad() -> False { k(Mk((Q) => (q) => Leaf(q))) }
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: cannot show that k, g terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum D : Prop { Mk(f : (Q : Prop) -> (Q) -> D) }
        #|lemma k(d : D) -> False { match d { Mk(f) => k(Mk(f)) } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: cannot show that k terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, attack: positivity in the types of indices and in the ends of paths" {
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum C { Mk(p : Path[(C) -> Bool]((_) => false, (_) => true)) }
      ),
    ),
    content=(
      #|t.mbtpp:2:10: error: C is not strictly positive: the constructor Mk takes C to the left of an arrow
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum True : Prop { I0 }
        #|enum V[A : Type] : ((A) -> Bool) -> Type {
        #|  Vf : V[A]((_) => false)
        #|}
        #|enum C {
        #|  Mk(p : V[C]((_) => true))
        #|}
        #|fn is_t(b : Bool) -> Prop { match b { true => True
        #|  false => False } }
        #|lemma at[A : Type, g : (A) -> Bool](p : V[A](g), x : A) -> is_t(g(x)) -> False {
        #|  match p { Vf => (h) => h }
        #|}
        #|lemma no(x : C) -> False {
        #|  match x { Mk(p) => at(p, x)(I0) }
        #|}
        #|fn[A] ex(f : False) -> A { match f { } }
        #|fn all() -> Path[(C) -> Bool]((_) => false, (_) => true) {
        #|  (i) => (x) => ex[Path[Bool](false, true)](no(x))(i)
        #|}
        #|fn p() -> V[C]((_) => true) { transp((i) => V[C](all()(i)), i0, Vf) }
        #|lemma bad() -> False { no(Mk(p())) }
      ),
    ),
    content=(
      #|t.mbtpp:7:3: error: C is not strictly positive: the constructor Mk takes C as an argument of V, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum True : Prop { I0 }
        #|enum V[A : Type] : ((A) -> Bool) -> Type {
        #|  Vf : V[A]((_) => false)
        #|}
        #|enum C {
        #|  Mk(p : V[C]((_) => true))
        #|}
        #|fn is_t(b : Bool) -> Prop { match b { true => True
        #|  false => False } }
        #|lemma at[A : Type, g : (A) -> Bool](p : V[A](g), x : A) -> is_t(g(x)) -> False {
        #|  match p { Vf => (h) => h }
        #|}
        #|lemma no(x : C) -> False {
        #|  match x { Mk(p) => at(p, x)(I0) }
        #|}
        #|fn[A] ex(f : False) -> A { match f { } }
        #|fn all() -> Path[(C) -> Bool]((_) => false, (_) => true) {
        #|  (i) => (x) => ex[Path[Bool](false, true)](no(x))(i)
        #|}
        #|fn p() -> V[C]((_) => true) { transp((i) => V[C](all()(i)), i0, Vf) }
        #|lemma bad() -> False { no(Mk(p())) }
      ),
    ),
    content=(
      #|t.mbtpp:7:3: error: C is not strictly positive: the constructor Mk takes C as an argument of V, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum H[A : Type(1)] : Type(1) {
        #|  El(P : Prop)
        #|  E1(h : (A) -> False)
        #|}
        #|enum C : Type(1) {
        #|  Mk(p : Path[H[C]](H::El(False), H::El(False)))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:7:3: error: C is not strictly positive: the constructor Mk takes C as an argument of H, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum True : Prop { I0 }
        #|enum H[A : Type(1)] : Type(1) {
        #|  El(P : Prop)
        #|  E1
        #|  E2
        #|  L1 : Path(H::E1, H::El((A) -> False))
        #|  L2 : Path(H::E2, H::El((A) -> True))
        #|}
        #|enum C : Type(1) {
        #|  Mk(p : Path[H[C]](H::E1, H::E2))
        #|}
        #|fn[A : Type(1)] code(h : H[A]) -> Prop {
        #|  match h {
        #|    El(q) => q
        #|    E1 => (A) -> False
        #|    E2 => (A) -> True
        #|    L1(i) => (A) -> False
        #|    L2(i) => (A) -> True
        #|  }
        #|}
        #|fn[A : Type(1)] cast(p : Path[H[A]](H::E1, H::E2), h : (A) -> True) -> (A) -> False {
        #|  transp((i) => code(p(!i)), i0, h)
        #|}
        #|lemma no(x : C) -> False {
        #|  match x { Mk(p) => cast[C](p, (_) => I0)(x) }
        #|}
        #|fn[A : Type(1)] ex(f : False) -> A { match f { } }
        #|fn fam() -> Path[(C) -> Prop]((_) => False, (_) => True) {
        #|  (i) => (x) => ex[Path[Prop](False, True)](no(x))(i)
        #|}
        #|fn mid() -> Path[H[C]](H::El((C) -> False), H::El((C) -> True)) {
        #|  (i) => H::El((x : C) -> fam()(i)(x))
        #|}
        #|fn p() -> Path[H[C]](H::E1, H::E2) {
        #|  Path::trans(H::L1, Path::trans(mid(), Path::sym(H::L2)))
        #|}
        #|lemma bad() -> False { no(Mk(p())) }
      ),
    ),
    content=(
      #|t.mbtpp:11:3: error: C is not strictly positive: the constructor Mk takes C as an argument of H, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum True : Prop { I0 }
        #|enum H[A : Type] : Type {
        #|  El(P : Prop)
        #|  E1
        #|  E2
        #|  L1 : Path(H::E1, H::El((A) -> False))
        #|  L2 : Path(H::E2, H::El((A) -> True))
        #|}
        #|enum C : Type {
        #|  Mk(p : Path[H[C]](H::E1, H::E2))
        #|}
        #|fn[A : Type] code(h : H[A]) -> Prop {
        #|  match h {
        #|    El(q) => q
        #|    E1 => (A) -> False
        #|    E2 => (A) -> True
        #|    L1(i) => (A) -> False
        #|    L2(i) => (A) -> True
        #|  }
        #|}
        #|fn[A : Type] cast(p : Path[H[A]](H::E1, H::E2), h : (A) -> True) -> (A) -> False {
        #|  transp((i) => code(p(!i)), i0, h)
        #|}
        #|lemma no(x : C) -> False {
        #|  match x { Mk(p) => cast[C](p, (_) => I0)(x) }
        #|}
        #|fn[A : Type] ex(f : False) -> A { match f { } }
        #|fn fam() -> Path[(C) -> Prop]((_) => False, (_) => True) {
        #|  (i) => (x) => ex[Path[Prop](False, True)](no(x))(i)
        #|}
        #|fn mid() -> Path[H[C]](H::El((C) -> False), H::El((C) -> True)) {
        #|  (i) => H::El((x : C) -> fam()(i)(x))
        #|}
        #|fn p() -> Path[H[C]](H::E1, H::E2) {
        #|  Path::trans(H::L1, Path::trans(mid(), Path::sym(H::L2)))
        #|}
        #|lemma bad() -> False { no(Mk(p())) }
      ),
    ),
    content=(
      #|t.mbtpp:11:3: error: C is not strictly positive: the constructor Mk takes C as an argument of H, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|// here A occurs strictly positively in the end of L
        #|enum Em : Type {}
        #|enum Box[A : Prop] : Type { In(A) }
        #|enum H[A : Prop] : Type(1) {
        #|  El(T : Type)
        #|  E1
        #|  L : Path(H::E1, H::El(Box[A]))
        #|}
        #|enum C : Prop {
        #|  Mk(p : Path[H[C]](H::E1, H::El(Em)))
        #|}
        #|fn[A : Prop] code(h : H[A]) -> Type {
        #|  match h {
        #|    El(t) => t
        #|    E1 => Box[A]
        #|    L(i) => Box[A]
        #|  }
        #|}
        #|fn[A : Prop] cast(p : Path[H[A]](H::E1, H::El(Em)), x : Box[A]) -> Em {
        #|  transp((i) => code(p(i)), i0, x)
        #|}
        #|lemma no(x : C) -> False {
        #|  match x { Mk(p) => match cast[C](p, In(x)) { } }
        #|}
        #|fn iso() -> Iso(Box[C], Em) {
        #|  { f: (b) => match b { In(x) => match no(x) { } }, g: (y) => match y { }, right: (y) => match y { }, left: (b) => match b { In(x) => match no(x) { } } }
        #|}
        #|fn p() -> Path[H[C]](H::E1, H::El(Em)) {
        #|  Path::trans(H::L, (i) => H::El(Equiv::ua(Equiv::from_iso(iso()))(i)))
        #|}
        #|lemma bad() -> False { no(Mk(p())) }
      ),
    ),
    content=(
      #|t.mbtpp:11:3: error: C is not strictly positive: the constructor Mk takes C as an argument of H, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// Transport along a constant line gives its argument, once this has a value.
test "safe, attack: errors in the arguments of transport" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror E1 { A1 }
        #|fn t(u : (Unit) -> Nat raise E1) -> ((Unit) -> Nat raise E1) { transp((_) => (Unit) -> Nat raise E1, i0, u) }
        #|fn k(u : (Unit) -> Nat raise E1) -> Nat { try { let _ = u(())
        #| 1 } catch { A1 => 0 } }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|lemma one(u : (Unit) -> Nat raise E1) -> k(u) === 1 { Refl }
        #|lemma zero() -> k(g) === 0 { Refl }
        #|lemma no(p : (0 : Nat) === 1) -> False { match p { } }
        #|lemma bad() -> False { no(one(g)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:55: error: type mismatch
      #|  expected: k(u) === 1
      #|  actual:   ?1126(u) === ?1126(u)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror E1 { A1 }
        #|fn t(u : (Unit) -> Nat raise E1) -> ((Unit) -> Nat raise E1) { transp((_) => (Unit) -> Nat raise E1, i0, u) }
        #|fn k(u : (Unit) -> Nat raise E1) -> Nat { try { let _ = t(u)(())
        #| 1 } catch { A1 => 0 } }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|lemma one(u : (Unit) -> Nat raise E1) -> k(u) === 1 { Refl }
        #|lemma zero() -> k(g) === 0 { Refl }
        #|lemma no(p : (0 : Nat) === 1) -> False { match p { } }
        #|lemma bad() -> False { no(one(g)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:55: error: type mismatch
      #|  expected: k(u) === 1
      #|  actual:   ?1126(u) === ?1126(u)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror E1 { A1 }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|fn k(p : Path[(Unit) -> Nat raise E1](g, g), i : I) -> Nat { try { let _ = p(i)(())
        #| 1 } catch { A1 => 0 } }
        #|lemma one(p : Path[(Unit) -> Nat raise E1](g, g), i : I) -> k(p, i) === 1 { Refl }
        #|lemma no(p : (0 : Nat) === 1) -> False { match p { } }
        #|lemma bad() -> False { no(one((_) => g, i0)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:77: error: type mismatch
      #|  expected: k(p, i) === 1
      #|  actual:   ?1126(p, i) === ?1126(p, i)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror E1 { A1 }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|fn k(p : Path[(Unit) -> Nat raise E1](g, g), i : I) -> Nat { try { let _ = p(i)(())
        #| 1 } catch { A1 => 0 } }
        #|lemma one(p : Path[(Unit) -> Nat raise E1](g, g), i : I) -> k(p, i) === 1 { Refl }
        #|lemma no(p : (0 : Nat) === 1) -> False { match p { } }
        #|lemma bad() -> False { no(one((_) => g, i0)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:77: error: type mismatch
      #|  expected: k(p, i) === 1
      #|  actual:   ?922(p, i) === ?922(p, i)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror E1 { A1 }
        #|fn t(u : (Unit) -> Nat raise E1) -> ((Unit) -> Nat raise E1) { transp((_) => (Unit) -> Nat raise E1, i0, u) }
        #|fn k(u : (Unit) -> Nat raise E1) -> Nat { try { let _ = t(u)(())
        #| 1 } catch { A1 => 0 } }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|lemma one(u : (Unit) -> Nat raise E1) -> k(u) === 1 { Refl }
        #|lemma zero() -> k(g) === 0 { Refl }
        #|fn main { println(k(g)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:55: error: type mismatch
      #|  expected: k(u) === 1
      #|  actual:   ?1126(u) === ?1126(u)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror E1 { A1 }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|fn k(u : (Unit) -> Nat raise E1, i : I) -> Nat { try { let _ = transp((_) => Nat, i, u(()))
        #| 1 } catch { A1 => 0 } }
        #|lemma one(u : (Unit) -> Nat raise E1, i : I) -> k(u, i) === 1 { Refl }
        #|lemma no(p : (0 : Nat) === 1) -> False { match p { } }
        #|lemma bad() -> False { no(one(g, i1)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:65: error: type mismatch
      #|  expected: k(u, i) === 1
      #|  actual:   ?1126(u, i) === ?1126(u, i)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror E1 { A1 }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|fn k(u : (Unit) -> Nat raise E1, i : I) -> Nat { try { let _ = transp((_) => Nat, i, u(()))
        #| 1 } catch { A1 => 0 } }
        #|lemma one(u : (Unit) -> Nat raise E1, i : I) -> k(u, i) === 1 { Refl }
        #|lemma no(p : (0 : Nat) === 1) -> False { match p { } }
        #|lemma bad() -> False { no(one(g, i1)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:65: error: type mismatch
      #|  expected: k(u, i) === 1
      #|  actual:   ?922(u, i) === ?922(u, i)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror E1 { A1 }
        #|fn g(_x : Unit) -> Nat raise E1 { raise A1 }
        #|fn k(u : (Unit) -> Nat raise E1, i : I) -> Nat { try { let _ = transp((_) => Nat, i, u(()))
        #| 1 } catch { A1 => 0 } }
        #|lemma one(u : (Unit) -> Nat raise E1, i : I) -> k(u, i) === 1 { Refl }
        #|lemma l() -> k(g, i0) === 1 { one(g, i0) }
        #|fn main { println(k(g, i0)); println(k(g, i1)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:65: error: type mismatch
      #|  expected: k(u, i) === 1
      #|  actual:   ?922(u, i) === ?922(u, i)
    ),
  )
}

///|
test "safe, attack: composition of types without the equivalences of the Prelude" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum True : Prop { I0 }
        #|fn not_(b : Bool) -> Bool { match b { true => false
        #| false => true } }
        #|fn same(b : Bool) -> Bool { b }
        #|fn u(k : I) -> Bool { transp((i) => hcomp((j) => [i = i0 => Bool, i = i1 => Bool, k = i0 => Bool], Bool), i0, true) }
        #|fn q() -> Path[Bool](true, false) { (k) => u(k) }
        #|fn is_t(b : Bool) -> Prop { match b { true => True
        #| false => False } }
        #|lemma bad() -> False { transp((i) => is_t(q()(i)), i0, I0) }
      ),
    ),
    content=(
      #|t.mbtpp:7:37: error: this path does not have the expected end at k = i1:
      #|  expected: false
      #|  actual:   u(i1)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum True : Prop { I0 }
        #|fn not_(b : Bool) -> Bool { match b { true => false
        #| false => true } }
        #|fn same(b : Bool) -> Bool { b }
        #|struct Equiv(A : Type, B : Type) { f : (Bool) -> Bool
        #| is_equiv : (y : Bool) -> Contr(Fiber(Bool, Bool, same, y)) }
        #|fn center(y : Bool) -> Contr(Fiber(Bool, Bool, same, y)) { { center: { point: y, path: (_) => y },
        #| paths: (z) => (i) => { point: z.path(!i), path: (j) => z.path(!i || j) } } }
        #|fn Equiv::from_line(L : (I) -> Type) -> Equiv(L(i0), L(i1)) { { f: not_, is_equiv: center } }
        #|fn u(k : I) -> Bool { transp((i) => hcomp((j) => [i = i0 => Bool, i = i1 => Bool, k = i0 => Bool], Bool), i0, true) }
        #|fn q() -> Path[Bool](true, false) { (k) => u(k) }
        #|fn is_t(b : Bool) -> Prop { match b { true => True
        #| false => False } }
        #|lemma bad() -> False { transp((i) => is_t(q()(i)), i0, I0) }
      ),
    ),
    content=(
      #|t.mbtpp:12:37: error: this path does not have the expected end at k = i1:
      #|  expected: false
      #|  actual:   u(i1)
    ),
  )
}

///|
test "safe, attack: proofs with effects, where the type is found later" {
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Int) -> String {
        #|  let q : n === 5 = match Int::deq(n, 5) { Yes(e) => e; No(_) => return "left" }
        #|  match (n, q) { (6, r) => match r { }; _ => "ok" }
        #|}
        #|fn main { println(f(6)) }
      ),
    ),
    content=(
      #|t.mbtpp:3:3: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma no(p : (0 : Int) === 1) -> False { match p { } }
        #|// the type of `q` is a metavariable when `check_let` asks whether it is a proof
        #|fn f() -> Int {
        #|  let mut o = None
        #|  let q = match o { Some(q) => q; None => return -1 }
        #|  match no(q) { }
        #|}
        #|fn main { println(f().to_string()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:3: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma no(p : (0 : Int) === 1) -> False { match p { } }
        #|fn[P : Prop] ex(p : P, h : (P) -> False) -> Int { match h(p) { } }
        #|fn f() -> Int {
        #|  let mut o = None
        #|  ex(match o { Some(q) => q; None => return -1 }, no)
        #|}
        #|fn main { println(f().to_string()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:5: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E }
        #|lemma no(p : (0 : Int) === 1) -> False { match p { } }
        #|fn f() -> Int raise E {
        #|  let mut o = None
        #|  let q = match o { Some(q) => q; None => raise E }
        #|  match no(q) { }
        #|}
        #|fn main { println((try { f() } catch { _ => -7 }).to_string()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:3: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma no(p : (0 : Int) === 1) -> False { match p { } }
        #|fn f() -> Int {
        #|  let mut o = None
        #|  for i = 0; i < 1; i = i + 1 {
        #|    let q = match o { Some(q) => q; None => break }
        #|    let z : Int = match no(q) { }
        #|    println(z.to_string())
        #|  }
        #|  3
        #|}
        #|fn main { println(f().to_string()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:5: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E }
        #|lemma no(p : (0 : Int) === 1) -> False { match p { } }
        #|fn[T] get(o : Option[T]) -> T raise E { match o { Some(x) => x; None => raise E } }
        #|fn f() -> Int raise E {
        #|  let q = get(None) // `let q : (0 : Int) === 1 = get(None)` is rejected
        #|  match no(q) { }
        #|}
        #|fn g() -> Int { try { f() } catch { E => 9 } }
        #|lemma nine() -> g() === 9 { Refl }
        #|fn main { println(g()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:14: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Int) -> String {
        #|  let mut o = None
        #|  let q = match o { Some(q) => q; None => return "left" }
        #|  let r : n === 5 = q
        #|  match (n, r) { (6, r) => match r { }; _ => "n is 5" }
        #|}
        #|fn main { println(f(7)); println(f(6)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:3: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma no(p : (0 : Int) === 1) -> False { match p { } }
        #|fn f() -> Int {
        #|  let mut k = 0
        #|  for i = 0; i < 3; i = i + 1 {
        #|    let mut o = None
        #|    let q = match o { Some(q) => q; None => { k = k + 1; continue } }
        #|    match no(q) { }
        #|  }
        #|  k
        #|}
        #|lemma three() -> f() === 3 { Refl }
        #|fn main { println(f()) }
      ),
    ),
    content=(
      #|t.mbtpp:7:5: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// the same with the function instead of the method
        #|fn f(n : Int) -> String {
        #|  match Id::sym(match Int::deq(n, 5) { Yes(e) => e; No(_) => return "left" }) {
        #|    p => match (n, p) { (6, p) => match p { }; _ => "n is 5" }
        #|  }
        #|}
        #|fn main { println(f(6)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:16: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Int) -> String {
        #|  match (match Int::deq(n, 5) { Yes(e) => e; No(_) => return "left" }).sym() {
        #|    p => match (n, p) { (6, p) => match p { }; _ => "n is 5" }
        #|  }
        #|}
        #|fn main { println(f(5)); println(f(7)); println(f(6)) }
      ),
    ),
    content=(
      #|t.mbtpp:3:72: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E }
        #|enum Is5 : Int -> Prop { Is5[n : Int](n === 5) : Is5(n) }
        #|fn[n : Int] Is5::go(self : Is5(n)) -> Int { 5 }
        #|fn f(n : Int) -> Int raise E {
        #|  (match Int::deq(n, 5) { Yes(e) => Is5(e); No(_) => raise E }).go()
        #|}
        #|fn g() -> Int { try { f(6) } catch { E => 9 } }
        #|lemma nine() -> g() === 9 { Refl }
        #|fn main { println(g()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:65: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Is5 : Int -> Prop { Is5[n : Int](n === 5) : Is5(n) }
        #|fn[n : Int] Is5::go(self : Is5(n)) -> String { "n is 5" }
        #|fn f(n : Int) -> String {
        #|  (match Int::deq(n, 5) { Yes(e) => Is5(e); No(_) => return "left" }).go()
        #|}
        #|fn main { println(f(6)) }
      ),
    ),
    content=(
      #|t.mbtpp:5:71: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect A { A(Int) -> Int }
        #|fn f(n : Int) -> Int { let mut k = 0; match { k = 1; (Refl : n === n) }.sym() { Refl => k } }
        #|fn g(n : Int) -> Int {
        #|  let mut k = 0
        #|  try { match { let z = perform A(3); (Refl : n === n) }.sym() { Refl => k } } catch { A(x) => { k = x; resume(1) } }
        #|}
        #|lemma f1() -> f(6) === 1 { Refl }
        #|lemma g3() -> g(6) === 3 { Refl }
        #|fn main { println(f(6)); println(g(6)) }
      ),
    ),
    content=(
      #|t.mbtpp:3:73: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Is5 : Int -> Prop { Is5[n : Int](n === 5) : Is5(n) }
        #|fn[n : Int] Is5::op_add(self : Is5(n), k : Int) -> String { "n is 5" }
        #|fn f(n : Int) -> String { (match Int::deq(n, 5) { Yes(e) => Is5(e); No(_) => return "left" }) + 1 }
        #|lemma left() -> f(6) === "left" { Refl }
        #|fn main { println(f(6)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:95: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
}

///|
test "safe, attack: proofs written in place read the state" {
  inspect(
    attack(
      "safe",
      (
        #|let gar : Array[Int] = [0]
        #|fn tick() -> Int { gar[0] = gar[0] + 1; gar[0] }
        #|fn f() -> Int {
        #|  let x : Int = tick()
        #|  let y : Int = tick()
        #|  let p : x === y = Refl
        #|  x - y
        #|}
        #|fn main { println(f()) }
      ),
    ),
    content=(
      #|t.mbtpp:7:21: error: type mismatch
      #|  expected: x === y
      #|  actual:   ?865(_, x, y) === ?865(_, x, y)
      #|hint: `x`, `y` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// rejected, but only by the kernel, when the false equation is used
        #|fn f(n : Int) -> String {
        #|  let mut k = n
        #|  let x : Int = proof { exact k }
        #|  k = 5
        #|  let y : Int = proof { exact k }
        #|  let p : x === y = Refl
        #|  match Int::deq(x, y) { Yes(_) => "same"; No(h) => match h(p) { } }
        #|}
        #|fn main { println(f(1)) }
      ),
    ),
    content=(
      #|t.mbtpp:8:21: error: type mismatch
      #|  expected: x === y
      #|  actual:   ?864(n, k, x, y) === ?864(n, k, x, y)
      #|hint: `x`, `y` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let gar : Array[Int] = [0]
        #|fn tick() -> Int { gar[0] = gar[0] + 1; gar[0] }
        #|fn f() -> Int {
        #|  let x : Int = proof { exact tick() }
        #|  let y : Int = proof { exact tick() }
        #|  let p : x === y = Refl
        #|  x - y
        #|}
        #|fn main { println(f()) }
      ),
    ),
    content=(
      #|t.mbtpp:5:25: error: type mismatch
      #|  expected: ?864(_)
      #|  actual:   tick(())
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Int) -> Int {
        #|  let mut k = n
        #|  let x : Int = proof { exact k }
        #|  k = 5
        #|  let y : Int = proof { exact k }
        #|  let p : x === y = Refl
        #|  x - y
        #|}
        #|fn main { println(f(1)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:21: error: type mismatch
      #|  expected: x === y
      #|  actual:   ?864(n, k, x, y) === ?864(n, k, x, y)
      #|hint: `x`, `y` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn ap(f : (Int) -> Int, x : Int) -> Int { f(x) }
        #|fn f(a : Array[Int]) -> Int {
        #|  // with `let g = i => a[i]` and `ap(g, 0)` twice it is rejected
        #|  let g = (i : Int) => a[i]
        #|  let x = ap(g, 0)
        #|  a[0] = 5
        #|  let y = ap(g, 0)
        #|  let p : x === y = Refl
        #|  x - y
        #|}
        #|fn main { println(f([1])) }
      ),
    ),
    content=(
      #|t.mbtpp:9:21: error: type mismatch
      #|  expected: x === y
      #|  actual:   ?869(a, g, x, y) === ?869(a, g, x, y)
      #|hint: `g`, `x`, `y` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn ap(f : (Int) -> Int, x : Int) -> Int { f(x) }
        #|fn f(a : Array[Int]) -> Int {
        #|  // with `let g = i => a[i]` and `ap(g, 0)` twice it is rejected
        #|  let x = ap(i => a[i], 0)
        #|  a[0] = 5
        #|  let y = ap(i => a[i], 0)
        #|  let p : x === y = Refl
        #|  x - y
        #|}
        #|fn main { println(f([1])) }
      ),
    ),
    content=(
      #|t.mbtpp:8:21: error: type mismatch
      #|  expected: x === y
      #|  actual:   ?868(a, x, y) === ?868(a, x, y)
      #|hint: `x`, `y` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe: values that come out of blocks with effects" {
  inspect(
    attack(
      "safe",
      (
        #|// the same with a pure value is accepted
        #|fn f(n : Int) -> Int {
        #|  let a = match n { 1 => 2; _ => 3 }
        #|  match Int::deq(a, 3) { Yes(p) => { let q = Id::sym(p); 1 }; No(_) => 0 }
        #|}
        #|fn main { println(f(2)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Small { v : Int; ok : (v > 0) === true }
        #|fn f(o : Option[Int]) -> Option[Small] {
        #|  let mut c = match o { Some(k) => k; None => return None }
        #|  let a = c
        #|  match reflect(a > 0) { IsTrue(p) => Some({ v: a, ok: p }); IsFalse(_) => None }
        #|}
        #|fn main { println(match f(Some(3)) { Some(s) => s.v; None => 0 }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn[P : Prop, T] use_(p : P, x : T) -> T { let q = p; x }
        #|fn f(n : Int) -> Int {
        #|  let a : Int = { let mut m = n; m = m + 1; m }
        #|  match Int::deq(a, 3) { Yes(p) => use_(p, 1); No(_) => 0 }
        #|}
        #|fn main { println(f(2)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E(Int) }
        #|fn r(x : Int) -> Int raise E { if x > 2 { raise E(x) } else { x } }
        #|fn f(n : Int) -> Int {
        #|  let a = try { r(n) } catch { E(k) => k }
        #|  match Int::deq(a, 2) { Yes(p) => { let q = Id::sym(p); 1 }; No(_) => 0 }
        #|}
        #|fn main { println(f(2)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Small { v : Int; ok : (v > 0) === true }
        #|fn f(o : Option[Int]) -> Option[Small] {
        #|  let a = match o { Some(k) => k; None => return None }
        #|  match reflect(a > 0) { IsTrue(p) => Some({ v: a, ok: p }); IsFalse(_) => None }
        #|}
        #|fn main { println(match f(Some(3)) { Some(s) => s.v; None => 0 }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Int) -> Int {
        #|  let a = for i = 0; i < 3; i = i + 1 { if i == n { break i } } else { 7 }
        #|  let q : a === a = Refl
        #|  a
        #|}
        #|fn main { println(f(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f() -> Int {
        #|  let l = Cons(() => 3, Nil)
        #|  let a = match l.map(h => h()) { Cons(x, _) => x; Nil => 0 }
        #|  let p : a === 3 = Refl
        #|  a
        #|}
        #|fn main { println(f()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f() -> Int {
        #|  let g = (x : Int) => x + 1 // with `let g : (Int) -> Int = ..` it is accepted
        #|  let a = g(2) * 2
        #|  let p : a === 6 = Refl
        #|  a
        #|}
        #|fn main { println(f()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: functions that only raise are values" {
  inspect(
    attack(
      "safe",
      (
        #|suberror E1 { A1 }
        #|struct S { f : (Bool) -> Nat raise E1 }
        #|fn s0() -> S { { f: (_b) => raise A1 } }
        #|fn h(s : S) -> Nat { try (s.f)(true) catch { A1 => 7 } }
        #|lemma direct() -> h({ f: (_b) => raise A1 }) === 7 { Refl }
        #|lemma through() -> h(s0()) === 7 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E1 { A1 }
        #|fn g() -> Bool raise E1 { raise A1 }
        #|fn k() -> Nat raise E1 { match g() { true => 1
        #| false => 2 } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn k(u : (Unit) -> Bool) -> Nat { match true || u(()) { true => 1
        #| false => 2 } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E1 { A1 }
        #|struct S { f : (Bool) -> Nat raise E1 }
        #|fn s0() -> S { { f: (_b) => raise A1 } }
        #|fn g(s : S) -> Nat raise E1 { (s.f)(true) }
        #|fn h(s : S) -> Nat { try (s.f)(true) catch { A1 => 7 } }
        #|fn hh(s : S) -> Nat { try g(s) catch { A1 => 7 } }
        #|fn ff(s : S) -> ((Bool) -> Nat raise E1) { s.f }
        #|fn hf(f : (Bool) -> Nat raise E1) -> Nat { try f(true) catch { A1 => 7 } }
        #|lemma t() -> hh(s0()) === 7 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn k(u : (Unit) -> Bool) -> Nat {
        #|  let x = u(())
        #|  let p : x === u(()) = Refl
        #|  1
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:25: error: type mismatch
      #|  expected: x === u(())
      #|  actual:   ?863(e, u, x) === ?863(e, u, x)
      #|hint: `x` is only known when the program runs, so types have no equation about it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn[e] k(u : (Unit) -> Bool!e) -> Nat!e {
        #|  let x = u(())
        #|  let p : x === x = Refl
        #|  1
        #|}
        #|fn[e] k2(u : (Unit) -> Bool!e) -> Nat!e {
        #|  let x = u(())
        #|  let y = u(())
        #|  let p : x === y = Refl
        #|  1
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:10:21: error: type mismatch
      #|  expected: x === y
      #|  actual:   ?866(e, u, x, y) === ?866(e, u, x, y)
      #|hint: `x`, `y` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn k(u : (Unit) -> Bool!pure) -> Nat {
        #|  let x = u(())
        #|  let y = u(())
        #|  let p : x === y = Refl
        #|  1
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: recursion on the points of the paths of a constructor" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum St[A : Type] { Inc(A)
        #| Trn(x : St[A], y : St[A], p : Path(x, y), q : Path(x, y)) : Path(p, q) }
        #|fn[A : Type, B : Type] mp(f : (A) -> B, s : St[A]) -> St[B] { match s { Inc(a) => Inc(f(a))
        #| Trn(x, y, p, q, i, j) => St::Trn(mp(f, x), mp(f, y), (k) => mp(f, p(k)), (k) => mp(f, q(k)))(i)(j) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: fields of structs and number literals" {
  inspect(
    attack(
      "safe",
      (
        #|let v : (Nat, Nat) = (1, 2)
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Nat { S(Nat) }
        #|let three : Nat = 0
      ),
    ),
    content=(
      #|t.mbtpp:3:19: error: the number 0 is made of the constructors Z and S, which the type Nat of this package does not have
    ),
  )
}

///|
test "safe, attack: impls whose types do not agree" {
  inspect(
    attack(
      "safe",
      (
        #|trait Tr {
        #|  a(Self) -> Nat
        #|  b(Self) -> Nat
        #|}
        #|impl Tr for List[Nat] with a(x) { 1 }
        #|impl Tr for List[Nat] with b(x) { 2 }
        #|lemma l() -> Tr::b((Nil : List[Bool])) === 2 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:8:19: error: no instance of Tr(List[Bool])
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Tr { a(Self) -> Nat; b(Self) -> Nat }
        #|impl Tr for List[Nat] with a(x) { 1 }
        #|impl Tr for List[Bool] with b(x) { 2 }
        #|lemma l() -> Tr::b((Nil : List[Nat])) === 2 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: this impl is for another type than the one of a, for List[Nat]
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let arr : Array[Nat] = [0]
        #|trait Tr { m(Self) -> Int }
        #|struct Box { x : Int }
        #|impl Tr for Box with m(x) { arr.length() }
        #|fn need(x : Int, y : Int, p : x === y) -> Unit { match Int::deq(x, y) { Yes(_) => println("equal"); No(n) => match n(p) { } } }
        #|fn main { t({ x: 1 }) }
        #|fn[A : Tr] u(b : A) -> Unit { let x = Tr::m(b)
        #| arr.push(1)
        #| let y = Tr::m(b)
        #| need(x, y, Refl) }
        #|fn t(b : Box) -> Unit { u(b) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in u: type mismatch
      #|  expected: x === y
      #|  actual:   x === x
      #|hint: `x`, `y` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let arr : Array[Nat] = [0]
        #|trait Tr { m(Self) -> Int }
        #|struct Box { x : Int }
        #|impl Tr for Box with m(x) { arr.length() }
        #|fn need(x : Int, y : Int, p : x === y) -> Unit { match Int::deq(x, y) { Yes(_) => println("equal"); No(n) => match n(p) { } } }
        #|fn main { t({ x: 1 }) }
        #|fn[A : Tr] u(b : A) -> Unit { match _inst_A { { m } => { let x = m(b)
        #| arr.push(1)
        #| let y = m(b)
        #| need(x, y, Refl) } } }
        #|fn t(b : Box) -> Unit { u(b) }
      ),
    ),
    content=(
      #|t.mbtpp:8:37: error: unknown name _inst_A
    ),
  )
}

///|
test "safe, attack: names of constructors and of traits" {
  inspect(
    attack(
      "safe",
      (
        #|enum E {
        #|  Brk2
        #|  Go
        #|}
        #|let e = Brk2
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum E {
        #|  Brk
        #|  Go
        #|}
        #|let e = Brk
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Oq[A] {
        #|  No
        #|  So(A)
        #|}
        #|impl Monad for Oq with pure(x) { So(x) }
        #|impl Monad for Oq with bind(m, f) {
        #|  match m {
        #|    No => No
        #|    So(x) => f(x)
        #|  }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Op[A] {
        #|  No
        #|  So(A)
        #|}
        #|impl Monad for Op with pure(x) { So(x) }
        #|impl Monad for Op with bind(m, f) {
        #|  match m {
        #|    No => No
        #|    So(x) => f(x)
        #|  }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait A2 {
        #|  m(Self) -> Nat
        #|}
        #|fn[A, x : A] f(p : x === x) -> A { x }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait A {
        #|  m(Self) -> Nat
        #|}
        #|fn[A, x : A] f(p : x === x) -> A { x }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Eq2 { no(Self) -> False }
        #|fn[A : Compare] f(x : A) -> False { Eq2::no(x) }
      ),
    ),
    content=(
      #|t.mbtpp:3:44: error: no instance of Eq2(A)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Eq { no(Self) -> False }
        #|fn[A : Compare] f(x : A) -> False { Eq::no(x) }
      ),
    ),
    content=(
      #|t.mbtpp:3:8: error: Compare cannot be used here: it needs a type of the Prelude that this package replaces
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Ap { fn[A, B] ap(Self, A, (A) -> B) -> B }
        #|fn[F : Ap, A] tw(s : F, x : A, f : (A) -> A!pure) -> A { Ap::ap(s, Ap::ap(s, x, f), f) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: large nested types" {
  inspect(
    attack(
      "safe",
      (
        #|enum Nest[A] { L(A); N(Nest[(A, A)]) }
        #|fn mk(x : Nat) -> Nest[Nat] { L(x) }
        #|fn t() -> Nat {
        #|  let _b = mk(2)
        #|  1
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Nest[A] { L(A); N(Nest[List[A]]) }
        #|fn mk(x : Nat) -> Nest[Nat] { L(x) }
        #|fn t() -> Nat {
        #|  let _b = mk(2)
        #|  1
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: lambdas written in place, with a `let mut` variable in scope" {
  inspect(
    attack(
      "safe",
      (
        #|fn map2(f : (Nat) -> Nat, x : Nat) -> Nat { f(f(x)) }
        #|fn a1() -> Unit { let d = map2((x) => S(x), 1)
        #| let p : d === 3 = Refl }
        #|fn a2() -> Unit { let mut x : Nat = 0
        #| let d = map2((y) => S(y), 1)
        #| let p : d === 3 = Refl }
        #|fn a3() -> Unit { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #| x }
        #| let d = map2((y) => S(y), 1)
        #| let p : d === 3 = Refl }
        #|fn a4() -> Unit { let mut x : Nat = 0
        #| let f = () => { x = S(x)
        #| x }
        #| let a = f()
        #| let d = map2((y) => S(y), 1)
        #| let p : d === 3 = Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn ap(f : (Nat) -> Nat, x : Nat) -> Nat { f(x) }
        #|fn[e] ape(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
        #|fn a2() -> Unit { let mut x : Nat = 0
        #| let d = ap((y) => { x = S(x)
        #| x }, 1)
        #| let p : d === d = Refl
        #| let e = ap((y) => x, 1)
        #| let g = ap((y) => x, 1)
        #| let p : e === g = Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:20: error: type mismatch
      #|  expected: e === g
      #|  actual:   ?869(_, x, d, e, g) === ?869(_, x, d, e, g)
      #|hint: `d`, `e`, `g` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe: the parameters of an impl have names of their own" {
  inspect(
    attack(
      "safe",
      (
        #|struct P[A, B] { x : A; y : B }
        #|trait Tr { f(Self) -> Nat; g(Self) -> Nat }
        #|impl[A, B] Tr for P[A, B] with f(s) { 1 }
        #|impl[X, Y] Tr for P[X, Y] with g(s) { let z : X = s.x
        #| 2 }
        #|fn main { println(Tr::g(({ x: 1, y: 2 } : P[Int, Int]))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct P[A, B] { x : A; y : B }
        #|trait Tr { f(Self) -> Nat; g(Self) -> Nat }
        #|impl[A, B] Tr for P[A, B] with f(s) { 1 }
        #|impl[B, A] Tr for P[B, A] with g(s) { let z : B = s.x
        #| 2 }
        #|fn main { println(Tr::g(({ x: 1, y: 2 } : P[Int, Int]))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum A { X }
        #|trait Tr { g(Self) -> Nat = _ }
        #|impl Tr with g(s) { let x : A = X
        #| 1 }
        #|impl[A] Tr for List[A]
        #|fn main { println(Tr::g(Cons(1, Nil))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let n : Nat = 5
        #|struct V(n : Nat) { x : Nat }
        #|trait Tr { g(Self) -> Nat = _ }
        #|impl Tr with g(s) { n }
        #|impl[n : Nat] Tr for V(n)
        #|lemma l(v : V(2)) -> Tr::g(v) === 5 { Refl }
        #|fn main { () }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A path of a higher inductive type takes a part to the whole; the last: numbers
/// have no paths, and what `t` itself has is a part.
test "safe, cubical, attack: a part that a match says is the argument" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|#timelimit(5)
        #|enum H { N; C(a : H, b : H, p : Path(a, b)); L(a : H, b : H) : Path(a, b) }
        #|enum U1 { U0 }
        #|fn un(a : U1, b : U1) -> Path(a, b) { match a { U0 => match b { U0 => (_) => U0 } } }
        #|fn f(x : H, c : H) -> U1 { match x { N => U0; C(a, b, p) => match Path::to_id((i) => H::L(c, a)(i)) { Refl => f(p(i0), c) }; L(a, b, i) => un(f(a, c), f(b, c))(i) } }
        #|let v : H = H::C(H::N, H::N, (_) => H::N)
        #|lemma t() -> f(v, v) === U1::U0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|#timelimit(5)
        #|enum H { N; C(a : H, b : H, p : Path(a, b)); L(a : H, b : H) : Path(a, b) }
        #|enum U1 { U0 }
        #|fn un(a : U1, b : U1) -> Path(a, b) { match a { U0 => match b { U0 => (_) => U0 } } }
        #|fn f(x : H, c : H) -> U1 { match x { N => U0; C(a, b, p) => match Path::to_id((i) => H::L(c, a)(i)) { Refl => f(p(i0), c) }; L(a, b, i) => un(f(a, c), f(b, c))(i) } }
        #|let v : H = H::C(H::N, H::N, (_) => H::N)
        #|lemma t() -> f(v, v) === U1::U0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|#timelimit(5)
        #|enum H { N; C(a : H, b : H, p : Path(a, b)); L(a : H, b : H) : Path(a, b) }
        #|enum U1 { U0 }
        #|fn un(a : U1, b : U1) -> Path(a, b) { match a { U0 => match b { U0 => (_) => U0 } } }
        #|fn f(x : H, c : H) -> U1 { match x { N => U0; C(a, b, p) => match Path::to_id((i) => H::L(c, a)(i)) { Refl => f(a, c) }; L(a, b, i) => un(f(a, c), f(b, c))(i) } }
        #|let v : H = H::C(H::N, H::N, (_) => H::N)
        #|lemma t() -> f(v, v) === U1::U0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum H { N; C(a : H, b : H, p : Path(a, b)); L(a : H, b : H) : Path(a, b) }
        #|enum U1 { U0 }
        #|fn un(a : U1, b : U1) -> Path(a, b) { match a { U0 => match b { U0 => (_) => U0 } } }
        #|fn f(x : H, n : Nat, m : Nat, e : n === m) -> U1 { match (x, e) { (N, _) => U0; (C(a, b, p), Refl) => f(p(i0), n, n, Refl); (L(a, b, i), Refl) => un(f(a, n, n, Refl), f(b, n, n, Refl))(i) } }
        #|enum V[A : Type] : (Nat) -> Type { Nil2 : V(0); Cons2[n : Nat](x : A, xs : V[A](n)) : V(S(n)) }
        #|fn[n : Nat] len(v : V[H](n)) -> Nat { match v { Nil2 => 0; Cons2(x, xs) => S(len(xs)) } }
        #|fn[n : Nat] zip(v : V[H](n), w : V[H](n)) -> Nat { match (v, w) { (Nil2, Nil2) => 0; (Cons2(x, xs), Cons2(y, ys)) => S(zip(xs, ys)) } }
        #|enum Fam : (H) -> Type { Leaf : Fam(H::N); Nd(x : H, t : Fam(x)) : Fam(H::C(x, x, (_) => x)) }
        #|fn dep(x : H, t : Fam(x)) -> Nat { match t { Leaf => 0; Nd(y, s) => S(dep(y, s)) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: errors in the arguments of primitives" {
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E(Int) }
        #|fn five(x : Int) -> Int { 5 }
        #|fn a(u : (Int) -> Int raise E) -> Int { try { 5 + u(2) } catch { E(k) => 100 + k } }
        #|fn b(u : (Int) -> Int raise E) -> Int { try { five(1) + u(2) } catch { E(k) => 100 + k } }
        #|lemma la() -> a(k => raise E(k)) === 102 { Refl }
        #|lemma lb() -> b(k => raise E(k)) === 102 { Refl }
        #|fn main { println(a(k => raise E(k))); println(b(k => raise E(k))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror E { E(Int) }
        #|fn t(k : Int) -> Int raise E { if k == 1 { raise E(k) } else { k } }
        #|fn[e] ap2(f : (Int) -> Int!e) -> Int!e { f(2) }
        #|fn add(x : Int, y : Int) -> Int { x + y }
        #|fn a() -> Int { try { add(ap2(t), t(3)) } catch { E(k) => 100 + k } }
        #|fn b() -> Int { try { ap2(t) + t(3) } catch { E(k) => 100 + k } }
        #|lemma ls() -> (try { ap2(t) + t(3) } catch { E(k) => 100 + k }) === 5 { Refl }
        #|lemma la() -> a() === 5 { Refl }
        #|lemma lb() -> b() === 5 { Refl }
        #|fn main { println(a()); println(b()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// What is written once happens once: the second gives the value a name.
test "safe, attack: implicit arguments with effects" {
  inspect(
    attack(
      "safe",
      (
        #|enum V : Int -> Type { V(a : Int) : V(a) }
        #|fn say(x : Int) -> Int { println("say"); x }
        #|fn[x : Int] get(p : V(x)) -> Int { x }
        #|fn main { println(get(V::V(say(1)))) }
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in main: an implicit argument is say(1), whose effects would happen again
      #|hint: give the value a name with `let` before
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum V : Int -> Type { V(a : Int) : V(a) }
        #|fn say(x : Int) -> Int { println("say"); x }
        #|fn[x : Int] get(p : V(x)) -> Int { x }
        #|fn main { let a = say(1); println(get(V::V(a))); let v = V::V(a); println(get(v)); println(get[a](v)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: a match on a block, and an effect variable of a parameter" {
  inspect(
    attack(
      "safe",
      (
        #|fn g(b : Int) -> Int { match ({ let mut m = b; m }, b) { (zz, y) => match (Refl : zz === zz) { Refl => zz + y } } }
        #|fn h(b : Bool) -> Int { match { let mut m = b; m } { true => 1; false => 2 } }
        #|lemma t() -> h(true) === 1 { Refl }
        #|fn[e] ign(f : () -> Int!e, x : Int) -> Int { x }
        #|suberror E { E }
        #|fn main { println(g(1)); println(h(false)); println(ign(() => 1, 2)); println(ign(() => raise E, 3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn g(b : Int) -> Int { match { let mut m = b; m } { zz => match (Refl : zz === b) { Refl => zz } } }
      ),
    ),
    content=(
      #|t.mbtpp:2:66: error: type mismatch
      #|  expected: zz === b
      #|  actual:   ?862(b, zz) === ?862(b, zz)
      #|hint: `zz` is only known when the program runs, so types have no equation about it
    ),
  )
}

///|
/// `(x) => D(x)` raises what its argument raises, and is equal to the datatype `D`:
/// so `D(raise e)` is `raise e` too, whatever `D` is. If a value could be taken
/// apart by such a type, one of `D(raise e)` would be one of the empty
/// `D2(raise e)`.
test "safe, attack: errors as arguments of types" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> Bool raise Ez { raise Ez(1) }
        #|enum D(b : Bool) { Mk }
        #|enum D2(b : Bool) { }
        #|let f1 : (Bool) -> Type = (x) => D(x)
        #|let f2 : (Bool) -> Type = (x) => D2(x)
        #|fn c1(h : (Bool) -> Type, p : (D : (Bool) -> Type) === h, x : D(g(true))) -> h(g(true)) { match p { Refl => x } }
        #|fn c2(h : (Bool) -> Type, p : h === (D2 : (Bool) -> Type), x : h(g(true))) -> D2(g(true)) { match p { Refl => x } }
        #|fn c3(x : f1(g(true))) -> f2(g(true)) { x }
        #|fn no(x : D2(g(true))) -> False { match x { } }
        #|fn bad() -> False { no(c2(f2, Refl, c3(c1(f1, Refl, D::Mk)))) }
      ),
    ),
    content=(
      #|t.mbtpp:8:109: error: type mismatch
      #|  expected: raise Ez(1)
      #|  actual:   D(g(true))
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum V : Bool -> Type { VT : V(true) }
        #|fn no(b : Bool, x : V(g(b))) -> g(b) === true { match x { VT => Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:5:59: error: cannot decide whether VT matches V(g(b)) (g(b) = true); use `match e as x in T return R`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D2(b : Bool) { }
        #|fn[T : Type] rel(r : (T) -> (T) -> Prop, x : T) -> Prop { r(x)(x) }
        #|lemma r1() -> rel(Id[Nat], 3) { Refl }
        #|lemma r2() -> Id[Nat] === ((x) => (y) => x === y) { Refl }
        #|lemma r3() -> g(true) === raise Ez(1) { Refl }
        #|fn h(b : Bool) -> Unit raise Ez { let z = g(b); let _ : z === g(b) = Refl; () }
        #|fn no(b : Bool, x : D2(try g(b) catch { _ => false })) -> False { match x { } }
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
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|enum D2(b : Bool) { }
        #|let f1 : (Bool) -> Type = (x) => D(x)
        #|let f2 : (Bool) -> Type = (x) => D2(x)
        #|fn c1(h : (Bool) -> Type, p : Path((D : (Bool) -> Type), h), x : D(g(true))) -> h(g(true)) { transp((i) => p(i)(g(true)), i0, x) }
        #|fn c2(h : (Bool) -> Type, p : Path(h, (D2 : (Bool) -> Type)), x : h(g(true))) -> D2(g(true)) { transp((i) => p(i)(g(true)), i0, x) }
        #|fn no(x : D2(g(true))) -> False { match x { } }
        #|fn bad() -> False { no(c2(f2, Path::refl, c1(f1, Path::refl, D::Mk))) }
      ),
    ),
    content=(
      #|t.mbtpp:8:127: error: type mismatch
      #|  expected: raise Ez(1)
      #|  actual:   D(g(true))
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum Iv(A : Type) { Z0(a : A); O1(a : A); Sg(a : A) : Path(Iv::Z0(a), Iv::O1(a)) }
        #|fn iv(v : Iv(Bool)) -> Bool { match v { Z0(a) => a; O1(a) => a; Sg(a, _) => a } }
        #|fn t1(b : Bool) -> Bool raise Ez { let z = g(b); iv(Iv::Sg(z, i1)) }
        #|fn t2(b : Bool) -> Unit raise Ez { let z = [g(b)]; let _v : Path(Iv::Z0(z), Iv::O1(z)) = Iv::Sg(z); () }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A field of the type `El(b)` may be one of a type with path constructors,
/// which an equation moves.
test "safe, attack: termination with types that are not known" {
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum U1 { U0 }
        #|fn un(a : U1, b : U1) -> Path(a, b) { match a { U0 => match b { U0 => (_) => U0 } } }
        #|enum H { N; S(a : H); L(a : H, b : H) : Path(a, b) }
        #|fn El(b : Bool) -> Type { match b { true => H; false => U1 } }
        #|fn f(b : Bool, x : El(b), c : H) -> U1 {
        #|  match b {
        #|    false => U0
        #|    true => match x {
        #|      N => U0
        #|      S(a) => match Path::to_id((i) => H::L(c, a)(i)) { Refl => match x { S(a2) => f(true, a2, c); N => U0; L(a, b, i) => U0 } }
        #|      L(a, b, i) => un(f(true, a, c), f(true, b, c))(i) } }
        #|}
        #|let v : H = H::S(H::N)
        #|#timelimit(5)
        #|lemma t() -> f(true, v, v) === U1::U0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum U1 { U0 }
        #|fn un(a : U1, b : U1) -> Path(a, b) { match a { U0 => match b { U0 => (_) => U0 } } }
        #|enum H { N; S(a : H); L(a : H, b : H) : Path(a, b) }
        #|fn El(b : Bool) -> Type { match b { true => H; false => U1 } }
        #|enum Pk { MkP(b : Bool, v : El(b)) }
        #|enum E0 : (Pk, Pk) -> Type { R(p : Pk) : E0(p, p) }
        #|fn e0(a : H, c : H) -> E0(MkP(true, a), MkP(true, c)) { Path::subst[H, a, c]((i) => H::L(a, c)(i), (z) => E0(MkP(true, a), MkP(true, z)), R(MkP(true, a))) }
        #|#timelimit(5)
        #|fn f(x : H, c : H) -> U1 { match x { N => U0; S(a) => match e0(c, a) { R(_) => f(a, c) }; L(a, b, i) => un(f(a, c), f(b, c))(i) } }
        #|let v : H = H::S(H::N)
        #|#timelimit(5)
        #|lemma t() -> f(v, v) === U1::U0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum U1 { U0 }
        #|fn un(a : U1, b : U1) -> Path(a, b) { match a { U0 => match b { U0 => (_) => U0 } } }
        #|enum H { N; S(a : H); L(a : H, b : H) : Path(a, b) }
        #|enum Pk { MkP(b : Bool, v : H) }
        #|enum E0 : (Pk, Pk) -> Type { R(p : Pk) : E0(p, p) }
        #|fn e0(a : H, c : H) -> E0(MkP(true, a), MkP(true, c)) { Path::subst[H, a, c]((i) => H::L(a, c)(i), (z) => E0(MkP(true, a), MkP(true, z)), R(MkP(true, a))) }
        #|#timelimit(5)
        #|fn f(x : H, c : H) -> U1 { match x { N => U0; S(a) => match e0(c, a) { R(_) => f(a, c) }; L(a, b, i) => un(f(a, c), f(b, c))(i) } }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, cubical: what an equation of a higher inductive type does not move" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Bag { E; Add(x : Nat, r : Bag); Sw(x : Nat, y : Nat, r : Bag) : Path(Bag::Add(x, Bag::Add(y, r)), Bag::Add(y, Bag::Add(x, r))) }
        #|enum Pr { MkPr(a : Bag, b : Bag, e : a === b) }
        #|fn count(l : List[Pr]) -> Nat {
        #|  match l { Nil => 0; Cons(MkPr(a, b, Refl), t) => S(count(t)) }
        #|}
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
        #|enum Bag { E; Add(x : Nat, r : Bag); Sw(x : Nat, y : Nat, r : Bag) : Path(Bag::Add(x, Bag::Add(y, r)), Bag::Add(y, Bag::Add(x, r))) }
        #|enum T { Lf; Nd(b : Bag, c : Bag, e : b === c, l : T, r : T) }
        #|fn cnt(t : T) -> Nat { match t { Lf => 0; Nd(b, c, Refl, l, r) => cnt(l) + cnt(r) } }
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
        #|enum H { N; S(a : H); L(a : H, b : H) : Path(a, b) }
        #|enum Pr { MkPr(a : H, b : H, e : a === b) }
        #|fn cnt(l : List[Pr]) -> Nat { match l { Nil => 0; Cons(MkPr(a, b, _), t) => S(cnt(t)) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Goals, local functions and later checks of the first attempt at a `match` (or
/// at a constructor with several meanings) are not those of the program.
test "safe: an attempt that fails leaves nothing" {
  inspect(
    attack(
      "safe",
      (
        #|fn f(x : Nat) -> Bool { match x { Z => true; S(_) => false } }
        #|fn t(x : Nat) -> f(x) === f(x) {
        #|  match f(x) {
        #|    true => {
        #|      let same = (y) => y == y
        #|      let r : f(x) === f(x) = Refl
        #|      let q : Bool = same(3)
        #|      r
        #|    }
        #|    false => Refl
        #|  }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(x : Nat) -> Bool { match x { Z => true; S(_) => false } }
        #|fn[A] idd(x : A) -> A { x }
        #|fn t(x : Nat) -> f(x) === f(x) {
        #|  match f(x) {
        #|    true => {
        #|      fn go(n : Nat) -> Nat { match n { Z => 0; S(m) => idd(go(m)) } }
        #|      let r : f(x) === f(x) = Refl
        #|      r
        #|    }
        #|    false => Refl
        #|  }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum A1 { K(a : Nat, b : Bool) }
        #|enum A2 { K(a : Nat, b : Nat) }
        #|fn[A] idd(x : A) -> A { x }
        #|fn t(x : Nat) -> Nat { let k = K({ fn go(n : Nat) -> Nat { match n { Z => 0; S(m) => { let q = idd(m)
        #| go(m) } } }
        #| go(x) }, x)
        #| 0 }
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
        #|enum C { B; L : Path(B, B) }
        #|trait Tr { m(Self) -> Nat }
        #|impl Tr for Nat with m(s) { 3 }
        #|fn f(x : Nat) -> Bool { match x { Z => true; S(_) => false } }
        #|fn t(x : Nat, h : C) -> f(x) === f(x) {
        #|  match f(x) {
        #|    true => {
        #|      let g : Nat = match h { B => Tr::m(x); L(i) => 3 }
        #|      let r : f(x) === f(x) = Refl
        #|      r
        #|    }
        #|    false => Refl
        #|  }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: comparing calls of a recursive function ends" {
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Nat, b : Bool) -> Nat { match n { Z => 0; S(m) => f(m, b) } }
        #|lemma t(n : Nat, b : Bool) -> f(n, true) === f(n, b) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:3:56: error: type mismatch
      #|  expected: f(n, true) === f(n, b)
      #|  actual:   ?862(n, b) === ?862(n, b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Nat, b : Bool) -> Nat { match n { Z => 0; S(m) => f(m, b) } }
        #|#timelimit(3)
        #|lemma t(n : Nat, b : Bool) -> f(n, true) === f(n, b) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:4:56: error: type mismatch
      #|  expected: f(n, true) === f(n, b)
      #|  actual:   ?862(n, b) === ?862(n, b)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Q { A; P0(x : Q) : Path(x, Q::A) }
        #|#timelimit(5)
        #|fn f(a : Q) -> Nat { match a { A => 0; P0(A, i) => 0; P0(P0(q, j), i) => f(q) } }
      ),
    ),
    content=(
      #|t.mbtpp:4:22: error: the case of P0(P0(q, j), i) does not agree with its boundary when i = i0:
      #|  expected: match q { A => 0; P0(q1, j1) => f(q1) }
      #|  actual:   f(q)
    ),
  )
}

///|
test "safe: a pair of values that exclude each other" {
  inspect(
    attack(
      "safe",
      (
        #|enum D : (Bool, Nat) -> Type { C0 : D(true, 2); C1 : D(false, 1) }
        #|fn m(a : Nat, x : D(true, a), y : D(false, S(a))) -> False { match (x, y) { (C0, C1) => Refl } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum D : (Bool, Nat) -> Type { C0 : D(true, 2); C1 : D(false, 1) }
        #|fn m(a : Nat, x : D(true, a), y : D(false, S(a))) -> False { match x { C0 => match y { } } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The program computes `a` once in `let a = r(1); idx(mkw(a))`, also where the
/// checker finds `n = r(1)`. (An error is not the value of a variable.)
test "safe, attack: names for the calls in implicit arguments" {
  inspect(
    attack(
      "safe",
      (
        #|let st : Array[Bool] = [false]
        #|fn flip(_u : Int) -> Bool { st[0] = not(st[0]); st[0] }
        #|struct Rn { run : (Int) -> Bool }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|fn bad(n : False) -> String { match n { } }
        #|fn go(r : Rn) -> String {
        #|  let a = (r.run)(1) // one call
        #|  match Bool::deq(a, idx(mkw(a))) {
        #|    Yes(_) => "equal"
        #|    No(n) => { println("impossible"); bad(n(Refl)) }
        #|  }
        #|}
        #|fn main { println(go({ run: flip })) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// called once, computed twice: prints 2, should print 1 (without the safe mode)
        #|enum W(n : Int) { W(Bool) }
        #|fn mkw(n : Int) -> W(n) { W::W(true) }
        #|fn[n : Int] idx(w : W(n)) -> Int { n }
        #|let st : Array[Int] = [0]
        #|fn next(_u : Int) -> Int { st[0] = st[0] + 1; st[0] }
        #|fn app1(f : (Int) -> Int, x : Int) -> Int { f(x) }
        #|fn main { let a = app1(next, 1); println(idx(mkw(a))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let st : Array[Bool] = [false]
        #|fn flip(_u : Int) -> Bool { st[0] = not(st[0]); st[0] }
        #|struct Rn { run : (Int) -> Bool }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|fn bad(n : False) -> String { match n { } }
        #|fn go(r : Rn) -> String {
        #|  let a = (r.run)(1) // one call
        #|  match Bool::deq(a, idx(mkw(a))) {
        #|    Yes(_) => "equal"
        #|    No(n) => { println("impossible"); bad(n(Refl)) }
        #|  }
        #|}
        #|fn main { println(go({ run: flip })) }
        #|fn wrong(r : Rn) -> False { let a = (r.run)(1); let p : a === not(idx(mkw(a))) = Refl; match p { } }
      ),
    ),
    content=(
      #|t.mbtpp:17:82: error: type mismatch
      #|  expected: a === not(idx(mkw(a)))
      #|  actual:   ?890(r, a) === ?890(r, a)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum W(n : Int) { W(Bool) }
        #|fn mkw(n : Int) -> W(n) { W::W(true) }
        #|fn[n : Int] idx(w : W(n)) -> Int { n }
        #|let st : Array[Int] = [0]
        #|fn next(_u : Int) -> Int { st[0] = st[0] + 1; st[0] }
        #|fn app1(f : (Int) -> Int, x : Int) -> Int { f(x) }
        #|fn main { let a = app1(next, 1); println(idx(mkw(a))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum W(n : Int) { W(Bool) }
        #|fn mkw(n : Int) -> W(n) { W::W(true) }
        #|fn[n : Int] idx(w : W(n)) -> Int { n }
        #|fn f(b : Bool) -> Int { let g = if b { (x : Int) => x + 1 } else { (x : Int) => x }; let y = g(3); idx(mkw(y)) }
        #|fn main { println(f(true)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum W(n : Int) { W(Bool) }
        #|fn mkw(n : Int) -> W(n) { W::W(true) }
        #|fn[n : Int] idx(w : W(n)) -> Int { n }
        #|fn main { match Some({ let mut c = 1; c = c + 1; c }) { Some(y) => println(idx(mkw(y))); None => () } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn rs(n : Int, x : Bool) -> Bool raise Ez { if n > 6 { raise Ez(n) } else { x } }
        #|fn flip() -> Bool { println("flip"); true }
        #|fn t() -> Unit raise Ez { let v : (Bool) -> Option[Bool] = if rs(7, flip()) { (a) => Some(a) } else { (_) => None }; match v(true) { Some(x) => println(x); None => () } }
        #|fn main { t() catch { Ez(k) => println(k) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: names of the Prelude with other meanings" {
  inspect(
    attack(
      "safe",
      (
        #|// `derive(ToJson)` makes `mbtpp_derived_ToJson_Foo`; a declaration of the
        #|// package with this name, further down, replaces it and needs no proof.
        #|#mbt
        #|enum Foo { A; B } derive(ToJson)
        #|fn[X] mbtpp_derived_ToJson_Foo(x : Foo) -> X = "%axiom"
        #|lemma bad() -> False { mbtpp_derived_ToJson_Foo(A) }
        #|struct Box { p : False }
        #|let w : Option[Box] = Some(mbtpp_derived_ToJson_Foo(A))
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: mbtpp_derived_ToJson_Foo is only declared, so what it says is not proved
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|fn f(n : Nat) -> Nat raise Er { raise Er }
        #|lemma no(x : Nat, h : x === f(0)) -> False {
        #|  match x { Z => match h { }; S(_) => match h { } }
        #|}
        #|// true: `x` is a value. But the checker thinks that this is the Prelude's.
        #|fn[x : Nat] Id::sym(h : x === f(0)) -> False { no(x, h) }
        #|lemma bad() -> False { Id::sym(Refl) }
        #|struct Box { p : False }
        #|let w : Option[Box] = Some({ p: bad() })
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: in bad: an implicit argument is a value, but f(0) may raise an error
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// (removes the Prelude's functions that use pairs, `Nat::log2` too)
        #|struct Tuple2[A, B] { _0 : A; _1 : B }
        #|fn Nat::log2(self : Nat) -> Nat { 0 }
        #|lemma l() -> (6 : Nat).log2() === 0 { Refl }
        #|fn f(n : Nat, h : n === 0) -> Nat { match n { Z => 100 } }
        #|fn main {
        #|  println((6 : Nat).log2().to_int())
        #|  println(f((6 : Nat).log2(), l()).to_int())
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(resume : Nat) -> Nat { resume + 1 }
        #|fn main { println(f(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|#mbt
        #|trait Show { to_string(Self) -> String }
        #|impl Show for Int with to_string(x) { "hi" }
        #|fn[T : Show] f(x : T) -> String { x.to_string() }
        #|fn main { print_string(f(3)) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: #mbt Show: Show cannot be the name of a generated MoonBit trait (use #mbt("name") for an existing one)
    ),
  )
}

///|
test "safe: a local function in the end of a path constructor" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum H { N; B(Nat); P : Path(N, B({ fn go(n : Nat) -> Nat { match n { Z => 0; S(k) => go(k) } }; go(3) })) }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "an instance that is found late" {
  inspect(
    attack(
      "safe",
      (
        #|fn[T : Eq] f(x : T) -> Bool { x == x }
        #|fn g(b : Bool, h : b === true) -> Int { 7 }
        #|fn main { let b = f(3); println(g(b, Refl)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn[T : Eq] f(x : T) -> Bool { x == x }
        #|fn g(b : Bool, h : b === true) -> Int { 7 }
        #|fn main { let b = f[Int](3); println(g(b, Refl)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// All proofs of a proposition are equal, a function is `(x) => f(x)`, and all
/// elements of `Partial(i0, A)` are equal: but `raise e` is none of them.
test "safe, attack: an error is not a value of its type" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(n : Int) -> Bool raise Ez { raise Ez(n) }
        #|enum P(b : Bool) : Prop { Mk }
        #|enum Tr : Prop { I }
        #|fn mk(b : Bool) -> Tr { Tr::I }
        #|fn i1d(x : Tr) -> Tr { x }
        #|lemma pi(b : Bool, x : Tr) -> x === mk(b) { Refl }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|lemma a(b : Bool, x : Tr) -> x === mk(h(b)) { Refl }
        #|lemma ne(p : Tr::I === mk(h(true))) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true, Tr::I)) }
      ),
    ),
    content=(
      #|t.mbtpp:10:47: error: type mismatch
      #|  expected: x === mk(h(b))
      #|  actual:   ?864(b, x) === ?864(b, x)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|enum Tr : Prop { I }
        #|fn mk(b : Bool) -> Tr { Tr::I }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(x : Tr) -> Nat { 0 }
        #|lemma a(b : Bool) -> zero(mk(h(b))) === zero(Tr::I) { Refl }
        #|lemma ne(p : zero(mk(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:55: error: type mismatch
      #|  expected: zero(mk(h(b))) === zero(I)
      #|  actual:   ?862(b) === ?862(b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|struct U { }
        #|struct Tw { a : Bool; b : Bool }
        #|fn rf() -> ((Bool) -> Nat raise Ez) raise Ez { raise Ez(1) }
        #|fn wr(x : Bool) -> Nat raise Ez { raise Ez(1) }
        #|fn zero(f : (Bool) -> Nat raise Ez) -> Nat { 0 }
        #|lemma q() -> rf() === ((x) => wr(x)) { Refl }
        #|lemma q2() -> zero(rf()) === zero((x) => wr(x)) { Refl }
        #|lemma ne(p : zero(rf()) === zero((x) => wr(x))) -> False { match p { } }
        #|lemma bad() -> False { ne(q2()) }
      ),
    ),
    content=(
      #|t.mbtpp:9:40: error: type mismatch
      #|  expected: rf(()) === ((x) => wr(x))
      #|  actual:   ?863(_) === ?863(_)
    ),
  )
  inspect(
    attack(
      "safe,cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|struct U { }
        #|fn sy(b : Bool) -> Partial(i0, Nat) { [] }
        #|fn zero(x : Partial(i0, Nat)) -> Nat { 0 }
        #|lemma q(b : Bool) -> zero(sy(h(b))) === zero([]) { Refl }
        #|lemma ne(p : zero(sy(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(q(true)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:52: error: type mismatch
      #|  expected: zero(sy(h(b))) === zero(%nil)
      #|  actual:   ?1126(b) === ?1126(b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|struct U { }
        #|enum Tr : Prop { I }
        #|fn mk(b : Bool) -> Tr { Tr::I }
        #|lemma q(x : Tr, y : Tr) -> x === y { Refl }
        #|lemma q3(a : Bool, y : Tr) -> mk(a) === y { Refl }
        #|lemma q2(f : (Bool) -> Nat) -> f === ((x) => f(x)) { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `D(raise e)` is a type and mentions the error: `D` is no function, and its
/// constructors take values, so it has no elements.
test "safe, attack: types with arguments that raise" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Bad { Bad }
        #|fn h(b : Bool) -> Nat raise Bad { if b { raise Bad } else { 0 } }
        #|enum D(n : Nat) { A; B }
        #|enum P(n : Nat) : Prop { MkP }
        #|lemma irrel(b : Bool, p : P(h(b)), q : P(h(b))) -> p === q { Refl }
        #|fn x(b : Bool) -> D(h(b)) { A }
        #|fn y(b : Bool) -> D(h(b)) { B }
        #|lemma no(b : Bool, p : x(b) === y(b)) -> False { match p {} }
        #|lemma bad() -> False { no(true, irrel(true, x(true), y(true))) }
        #|fn main { match bad() {} }
      ),
    ),
    content=(
      #|t.mbtpp:7:29: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?863(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Bad { Bad }
        #|fn h(b : Bool) -> Nat raise Bad { if b { raise Bad } else { 0 } }
        #|enum D(n : Nat) { A; B }
        #|enum P(n : Nat) : Prop { MkP }
        #|fn x(b : Bool) -> (Nat) -> D(h(b)) { k => A }
        #|fn y(b : Bool) -> (Nat) -> D(h(b)) { k => B }
        #|lemma irrel(b : Bool, p : (Nat) -> P(h(b)), q : (Nat) -> P(h(b))) -> p === q { Refl }
        #|lemma ap1(b : Bool, p : x(b) === y(b)) -> x(b)(0) === y(b)(0) { Id::cong(f => f(0), p) }
        #|lemma no(b : Bool, p : x(b)(0) === y(b)(0)) -> False { match p {} }
        #|lemma bad() -> False { no(true, ap1(true, irrel(true, x(true), y(true)))) }
      ),
    ),
    content=(
      #|t.mbtpp:6:43: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?861(b, k))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Bad { Bad }
        #|fn h(b : Bool) -> Nat raise Bad { if b { raise Bad } else { 0 } }
        #|enum D2(n : Nat) { A }
        #|enum W { K(b : Bool, D2(h(b))) }
        #|enum D1(n : Nat) { C((W) -> Prop) }
        #|fn c(b : Bool, p : (W) -> Prop) -> D1(h(b)) { C(p) }
        #|lemma injc(b : Bool, p : (W) -> Prop, q : (W) -> Prop, e : c(b, p) === c(b, q)) -> p === q { match e { Refl => Refl } }
        #|fn k(b : Bool, x : D2(h(b))) -> W { K(b, x) }
        #|lemma injk(b : Bool, x : D2(h(b)), y : D2(h(b)), e : k(b, x) === k(b, y)) -> x === y { match e { Refl => Refl } }
        #|fn cast(x : D1(h(true))) -> D2(h(true)) { x }
        #|fn i(p : (W) -> Prop) -> W { k(true, cast(c(true, p))) }
        #|lemma inj(p : (W) -> Prop, q : (W) -> Prop, e : i(p) === i(q)) -> p === q {
        #|  injc(true, p, q, injk(true, cast(c(true, p)), cast(c(true, q)), e))
        #|}
        #|enum R(a : W) : Prop { MkR(p : (W) -> Prop, e : i(p) === a, n : (p(a)) -> False) }
        #|fn rr() -> (W) -> Prop { a => R(a) }
        #|lemma step(p : (W) -> Prop, a : W, e : p === rr(), n : (p(a)) -> False, x : R(a)) -> False {
        #|  match e { Refl => n(x) }
        #|}
        #|lemma no(x : R(i(rr()))) -> False {
        #|  match x { MkR(p, e, n) => step(p, i(rr()), inj(p, rr(), e), n, x) }
        #|}
        #|lemma bad() -> False { no(MkR(rr(), Refl, y => no(y))) }
        #|fn main { println("False is proved") }
      ),
    ),
    content=(
      #|t.mbtpp:7:48: error: type mismatch
      #|  expected: D1(h(b))
      #|  actual:   D1(?861(b, p))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Bad { Bad }
        #|fn h(b : Bool) -> Nat raise Bad { if b { raise Bad } else { 0 } }
        #|enum D2(n : Nat) { A }
        #|enum W { K(b : Bool, D2(h(b))) }
        #|enum D1(n : Nat) { C((W) -> Prop) }
        #|fn c(b : Bool, p : (W) -> Prop) -> D1(h(b)) { C(p) }
        #|lemma injc(b : Bool, p : (W) -> Prop, q : (W) -> Prop, e : c(b, p) === c(b, q)) -> p === q { match e { Refl => Refl } }
        #|fn k(b : Bool, x : D2(h(b))) -> W { K(b, x) }
        #|lemma injk(b : Bool, x : D2(h(b)), y : D2(h(b)), e : k(b, x) === k(b, y)) -> x === y { match e { Refl => Refl } }
        #|fn cast(x : D1(h(true))) -> D2(h(true)) { x }
        #|fn i(p : (W) -> Prop) -> W { k(true, cast(c(true, p))) }
        #|lemma inj(p : (W) -> Prop, q : (W) -> Prop, e : i(p) === i(q)) -> p === q {
        #|  injc(true, p, q, injk(true, cast(c(true, p)), cast(c(true, q)), e))
        #|}
        #|enum R(a : W) : Prop { MkR(p : (W) -> Prop, e : i(p) === a, n : (p(a)) -> False) }
        #|fn rr() -> (W) -> Prop { a => R(a) }
        #|lemma step(p : (W) -> Prop, a : W, e : p === rr(), n : (p(a)) -> False, x : R(a)) -> False {
        #|  match e { Refl => n(x) }
        #|}
        #|lemma no(x : R(i(rr()))) -> False {
        #|  match x { MkR(p, e, n) => step(p, i(rr()), inj(p, rr(), e), n, x) }
        #|}
        #|lemma bad() -> False { no(MkR(rr(), Refl, y => no(y))) }
        #|fn main { println("False is proved") }
      ),
    ),
    content=(
      #|t.mbtpp:7:48: error: type mismatch
      #|  expected: D1(h(b))
      #|  actual:   D1(?921(b, p))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|fn zero(A : Type) -> Nat { 0 }
        #|lemma q(b : Bool) -> zero(D(h(b))) === 0 { Refl }
        #|lemma ne(p : zero(D(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(q(true)) }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:7:49: error: match is not exhaustive; missing case(s):
      #|  p
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(A : Type) -> Nat { 0 }
        #|lemma q(b : Bool) -> zero(Path(h(b), h(b))) === 0 { Refl }
        #|lemma ne(p : zero(Path(h(true), h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(q(true)) }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:6:61: error: match is not exhaustive; missing case(s):
      #|  p
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|enum Empty { }
        #|fn mk(b : Bool) -> D(h(b)) { Mk }
        #|fn ur(b : Bool) -> Empty raise Ez { raise Ez(1) }
        #|// the type of `p` is `raise Ez(1)` when `u(b)` is, and then it has the element `Mk`
        #|fn no(b : Bool, u : (Bool) -> Empty raise Ez, p : Path(u(b), u(b))) -> Empty { p(i0) }
        #|fn bad() -> False { match no(true, ur, mk(true)) { } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?1125(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|enum Empty { }
        #|fn mk(b : Bool) -> D(h(b)) { Mk }
        #|fn ur(b : Bool) -> Empty raise Ez { raise Ez(1) }
        #|// the type of `p` is `raise Ez(1)` when `u(b)` is, and then it has the element `Mk`
        #|fn no(b : Bool, u : (Bool) -> Empty raise Ez, p : Path(u(b), u(b))) -> Empty { p(i0) }
        #|fn bad() -> False { match no(true, ur, mk(true)) { } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?921(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|fn zt(t : Type) -> Nat { 0 }
        #|lemma a(b : Bool) -> zt(D(h(b))) === 0 { Refl }
        #|lemma ne(p : zt(D(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:7:47: error: match is not exhaustive; missing case(s):
      #|  p
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|fn zt(t : Type) -> Nat { 0 }
        #|lemma a(b : Bool) -> zt(D(h(b))) === 0 { Refl }
        #|lemma ne(p : zt(D(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:7:47: error: match is not exhaustive; missing case(s):
      #|  p
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|fn zt(t : Type) -> Nat { 0 }
        #|lemma a(b : Bool) -> zt(D(h(b))) === 0 { Refl }
        #|lemma ne(p : zt(D(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:7:47: error: match is not exhaustive; missing case(s):
      #|  p
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|struct D(b : Bool) { x : Nat }
        #|struct W { t : Type }
        #|fn mkw(t : Type) -> Bool { true }
        #|lemma a(b : Bool) -> mkw(D(h(b))) === true { Refl }
        #|lemma ne(p : mkw(D(h(true))) === true) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:8:51: error: match is not exhaustive; missing case(s):
      #|  p
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum Em { }
        #|enum D(b : Em) { Mk }
        #|fn em(b : Bool) -> Em raise Ez { match b { true => raise Ez(1); false => raise Ez(1) } }
        #|fn u(b : Bool) -> D(em(b)) { D::Mk }
        #|fn ex(b : Bool, p : Path(em(b), em(b))) -> Em { p(i0) }
        #|fn bad0() -> Em { ex(true, u(true)) }
        #|lemma bad() -> False { match bad0() { } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(em(b))
      #|  actual:   D(?1125(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum Em { }
        #|enum D(b : Em) { Mk }
        #|fn em(b : Bool) -> Em raise Ez { match b { true => raise Ez(1); false => raise Ez(1) } }
        #|fn u(b : Bool) -> D(em(b)) { D::Mk }
        #|fn ex(b : Bool, p : Path(em(b), em(b))) -> Em { p(i0) }
        #|fn bad0() -> Em { ex(true, u(true)) }
        #|lemma bad() -> False { match bad0() { } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(em(b))
      #|  actual:   D(?921(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum P(b : Bool) : Prop { MkP }
        #|enum D(b : Bool) { A; B }
        #|fn da(b : Bool) -> D(h(b)) { D::A }
        #|fn db(b : Bool) -> D(h(b)) { D::B }
        #|lemma irr(b : Bool, x : P(h(b)), y : P(h(b))) -> x === y { Refl }
        #|lemma ne(p : da(true) === db(true)) -> False { match p { } }
        #|lemma bad() -> False { ne(irr(true, da(true), db(true))) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?861(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|struct U1(b : Bool) { }
        #|enum D(b : Bool) { A; B }
        #|fn da(b : Bool) -> D(h(b)) { D::A }
        #|fn u1(b : Bool) -> U1(h(b)) { U1::mk }
        #|lemma eta(b : Bool, x : U1(h(b))) -> x === u1(b) { Refl }
        #|lemma ne(p : da(true) === u1(true)) -> False { match p { } }
        #|lemma bad() -> False { ne(eta(true, da(true))) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?1125(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|struct U1(b : Bool) { }
        #|enum D(b : Bool) { A; B }
        #|fn da(b : Bool) -> D(h(b)) { D::A }
        #|fn u1(b : Bool) -> U1(h(b)) { U1::mk }
        #|lemma eta(b : Bool, x : U1(h(b))) -> x === u1(b) { Refl }
        #|lemma ne(p : da(true) === u1(true)) -> False { match p { } }
        #|lemma bad() -> False { ne(eta(true, da(true))) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?921(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn n(b : Bool) -> Nat raise Ez { match b { true => raise Ez(1); false => 0 } }
        #|fn g(b : Bool) -> I raise Ez { match b { true => raise Ez(1); false => i0 } }
        #|enum D(b : Nat) { A; B }
        #|fn da(b : Bool) -> D(n(b)) { D::A }
        #|fn db(b : Bool) -> D(n(b)) { D::B }
        #|lemma one(b : Bool, x : IsOne(g(b)), y : IsOne(g(b)), f : (IsOne(g(b))) -> D(n(b))) -> f(x) === f(y) { Refl }
        #|fn idd(z : D(n(true))) -> D(n(true)) { z }
        #|lemma ne(p : da(true) === db(true)) -> False { match p { } }
        #|lemma bad() -> False { ne(one(true, da(true), db(true), idd)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(n(b))
      #|  actual:   D(?1125(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn n(b : Bool) -> Nat raise Ez { match b { true => raise Ez(1); false => 0 } }
        #|fn g(b : Bool) -> I raise Ez { match b { true => raise Ez(1); false => i0 } }
        #|enum D(b : Nat) { A; B }
        #|fn da(b : Bool) -> D(n(b)) { D::A }
        #|fn db(b : Bool) -> D(n(b)) { D::B }
        #|lemma one(b : Bool, x : IsOne(g(b)), y : IsOne(g(b)), f : (IsOne(g(b))) -> D(n(b))) -> f(x) === f(y) { Refl }
        #|fn idd(z : D(n(true))) -> D(n(true)) { z }
        #|lemma ne(p : da(true) === db(true)) -> False { match p { } }
        #|lemma bad() -> False { ne(one(true, da(true), db(true), idd)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(n(b))
      #|  actual:   D(?921(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|fn g(b : Bool) -> D(h(b)) raise Ez { let y = h(b); let d : D(y) = Mk; d }
        #|fn k(b : Bool, d : D(h(b))) -> Nat { match d { Mk => 1 } }
        #|fn main { println(try { k(false, g(false)) } catch { _ => 7 }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: rules of cubical type theory only hold for values" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum D : (A : Type, A) -> Type(1) { Mk : D(Bool, true); Mk2(p : False) : D(Bool, false) }
        #|fn inv(b : Bool) -> Bool { match b { true => false; false => true } }
        #|fn inv2(b : Bool) -> Path(inv(inv(b)), b) { match b { true => Path::refl; false => Path::refl } }
        #|let q : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso({ f: inv, g: inv, right: inv2, left: inv2 }))
        #|fn el() -> D(Bool, transp((i) => q(i), i0, true)) {
        #|  transp((i) => D(q(i), transp((j) => q(i && j), !i, true)), i0, D::Mk)
        #|}
        #|lemma f(x : D(Bool, false), u : Unit) -> False { match u { } }
        #|lemma bad() -> False { f(el(), ()) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:9:50: error: match is not exhaustive; missing case(s):
      #|  u
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum E : (Bool) -> Type { ET : E(true) }
        #|enum D : (A : Type, A) -> Type(1) { Mk(b : Bool, q : E(b)) : D(Bool, b) }
        #|fn f(x : D(Bool, false), u : Unit) -> False { match u { } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:4:47: error: match is not exhaustive; missing case(s):
      #|  u
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn zi(i : I) -> Nat { 0 }
        #|lemma a(b : Bool) -> zi(i0 && g(b)) === zi(i0) { Refl }
        #|lemma ne(p : zi(i0 && g(true)) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:50: error: type mismatch
      #|  expected: zi(i0 && g(b)) === zi(i0)
      #|  actual:   ?1126(b) === ?1126(b)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn zi(i : I) -> Nat { 0 }
        #|lemma a(b : Bool) -> zi(i0 && g(b)) === zi(i0) { Refl }
        #|lemma ne(p : zi(i0 && g(true)) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:50: error: type mismatch
      #|  expected: zi(i0 && g(b)) === zi(i0)
      #|  actual:   ?922(b) === ?922(b)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|enum Em { }
        #|fn u(b : Bool) -> D(h(b)) { D::Mk }
        #|fn o(b : Bool) -> (IsOne(i0 && g(b))) -> Em { [] }
        #|fn bad0() -> Em { o(true)(u(true)) }
        #|lemma bad() -> False { match bad0() { } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:7:29: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?1125(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn g(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum D(b : Bool) { Mk }
        #|enum Em { }
        #|fn u(b : Bool) -> D(h(b)) { D::Mk }
        #|fn o(b : Bool) -> (IsOne(i0 && g(b))) -> Em { [] }
        #|fn bad0() -> Em { o(true)(u(true)) }
        #|lemma bad() -> False { match bad0() { } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:7:29: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?921(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn tu(b : Bool) -> (I) -> Partial(i0, Nat) { (i) => [] }
        #|lemma a(b : Bool, x : Nat) -> hcomp(tu(h(b)), x) === hcomp((j) => [], x) { Refl }
        #|lemma ne(p : hcomp(tu(h(true)), Z) === hcomp((j) => [], Z)) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true, Z)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:41: error: this call may raise an error; use it inside `try` or in a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn tu(b : Bool) -> (I) -> Partial(i0, Nat) { (i) => [] }
        #|lemma a(b : Bool, x : Nat) -> hcomp(tu(h(b)), x) === hcomp((j) => [], x) { Refl }
        #|lemma ne(p : hcomp(tu(h(true)), Z) === hcomp((j) => [], Z)) -> False { match p { } }
        #|lemma bad() -> False { ne(a(true, Z)) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:41: error: this call may raise an error; use it inside `try` or in a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum H { N(Bool); L(x : Bool) : Path(H::N(h(x)), H::N(true)) }
        #|fn l(b : Bool) -> H { H::L(b)(i0) }
        #|fn zz(x : H) -> Nat { 0 }
        #|lemma e() -> H::N(h(true)) === l(true) { Refl }
        #|lemma e2() -> zz(H::N(h(true))) === zz(l(true)) { Id::cong(zz, e()) }
        #|lemma ne(p : zz(H::N(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(e2()) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:4:19: error: an end of the path L may raise an error
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum H { N(Bool); L(x : Bool) : Path(H::N(h(x)), H::N(true)) }
        #|fn l(b : Bool) -> H { H::L(b)(i0) }
        #|fn zz(x : H) -> Nat { 0 }
        #|lemma e() -> H::N(h(true)) === l(true) { Refl }
        #|lemma e2() -> zz(H::N(h(true))) === zz(l(true)) { Id::cong(zz, e()) }
        #|lemma ne(p : zz(H::N(h(true))) === 0) -> False { match p { } }
        #|lemma bad() -> False { ne(e2()) }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:4:19: error: an end of the path L may raise an error
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(b : Bool) -> Nat { 0 }
        #|enum B[b : Bool] { MkB((n : Nat) -> zero(match n { Z => b; S(_) => true }) === 0) }
        #|fn w(n : Nat) -> Z === Z { Refl }
        #|lemma ne(p : zero(h(true)) === 0) -> False { match p { } }
        #|fn v() -> B[h(true)] { B::MkB(w) }
        #|lemma bad() -> False { match v() { MkB(p) => ne(p(0)) } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:8:30: error: type mismatch
      #|  expected: B[h(true)]
      #|  actual:   B[?1127(_)]
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(b : Bool) -> Nat { 0 }
        #|enum B[b : Bool] { MkB((n : Nat) -> zero(match n { Z => b; S(_) => true }) === 0) }
        #|fn w(n : Nat) -> Z === Z { Refl }
        #|lemma ne(p : zero(h(true)) === 0) -> False { match p { } }
        #|fn v() -> B[h(true)] { B::MkB(w) }
        #|lemma bad() -> False { match v() { MkB(p) => ne(p(0)) } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:8:30: error: type mismatch
      #|  expected: B[h(true)]
      #|  actual:   B[?863(_)]
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(b : Bool) -> Nat { 0 }
        #|enum B[b : Bool] { MkB((n : Nat) -> zero(match n { Z => b; S(_) => true }) === 0) }
        #|fn w(n : Nat) -> Z === Z { Refl }
        #|lemma ne(p : zero(h(true)) === 0) -> False { match p { } }
        #|fn v() -> B[h(true)] { B::MkB(w) }
        #|lemma bad() -> False { match v() { MkB(p) => ne(p(0)) } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:8:30: error: type mismatch
      #|  expected: B[h(true)]
      #|  actual:   B[?923(_)]
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn hi(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn zI(x : I) -> Nat { 0 }
        #|lemma q(b : Bool) -> zI(hi(b) && i0) === zI(i0) { Refl }
        #|lemma ne(p : zI(hi(true) && i0) === zI(i0)) -> False { match p { } }
        #|lemma bad() -> False { ne(q(true)) }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:5:51: error: type mismatch
      #|  expected: zI(hi(b) && i0) === zI(i0)
      #|  actual:   ?1126(b) === ?1126(b)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn hi(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn zI(x : I) -> Nat { 0 }
        #|lemma q(b : Bool) -> zI(hi(b) && i0) === zI(i0) { Refl }
        #|lemma ne(p : zI(hi(true) && i0) === zI(i0)) -> False { match p { } }
        #|lemma bad() -> False { ne(q(true)) }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:5:51: error: type mismatch
      #|  expected: zI(hi(b) && i0) === zI(i0)
      #|  actual:   ?922(b) === ?922(b)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum D(b : Bool) { Mk }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn hi(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn mk(b : Bool) -> D(h(b)) { Mk }
        #|fn no(b : Bool, o : IsOne(hi(b) && i0)) -> False { ([] : (IsOne(hi(b) && i0)) -> False)(o) }
        #|fn bad() -> False { no(true, mk(true)) }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:6:30: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?1125(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn hi(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|enum D(b : Bool) { Mk }
        #|enum Empty { }
        #|fn mk(b : Bool) -> D(h(b)) { Mk }
        #|fn no(b : Bool, x : Extension(Empty, hi(b) && i0, [])) -> Empty { outS(x) }
        #|fn bad() -> False { match no(true, mk(true)) { } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:7:30: error: type mismatch
      #|  expected: D(h(b))
      #|  actual:   D(?1125(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn hi(b : Bool) -> I raise Ez { if b { raise Ez(1) } else { i0 } }
        #|fn zI(x : I) -> Nat { 0 }
        #|lemma l(x : I) -> zI(x && i0) === zI(i0) { Refl }
        #|fn m(b : Bool) -> Nat raise Ez { let y = hi(b); let p : zI(y) === 0 = Refl; zI(y) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: a variable has the value of the call that it names" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(b : Bool) -> Nat { 0 }
        #|fn t(b : Bool) -> Nat raise Ez { let y = h(b); let p : zero(y) === 0 = Refl; 3 }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn hd(xs : List[Nat]) -> Nat raise Ez { match xs { Nil => raise Ez(0); Cons(x, _) => x } }
        #|enum F : (Nat) -> Type { MF(n : Nat) : F(n) }
        #|fn g(xs : List[Nat]) -> Nat raise Ez { let y = hd(xs); let f = F::MF(y); match f { MF(n) => n } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn hd(xs : List[Nat]) -> Nat raise Ez { match xs { Nil => raise Ez(0); Cons(x, _) => x } }
        #|lemma no(xs : List[Nat], x : Nat, p : hd(xs) === x) -> Not(xs === Nil) { match xs { Nil => match p { }; Cons(_, _) => (q) => match q { } } }
        #|
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(_ : Bool) -> Nat { 0 }
        #|fn u(b : Bool) -> Nat raise Ez {
        #|  let y = h(b)
        #|  let p : zero(y) === 0 = Refl
        #|  y |> zero
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn u(b : Bool) -> Bool raise Ez {
        #|  let y = h(b)
        #|  let z = h(b)
        #|  let p : y === z = Refl
        #|  let q : z === h(b) = Refl
        #|  match y { true => z; false => y }
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|lemma l(f : (Nat) -> Nat, x : Nat) -> f(x) === f(x) {
        #|  let y = f(x)
        #|  let z = f(x)
        #|  let p : y === z = Refl
        #|  let q : y === f(x) = p
        #|  match y { Z => Refl; S(_) => Refl }
        #|}
        #|lemma m(f : (Nat) -> Nat, x : Nat, p : f(x) === Z) -> Z === f(x) {
        #|  let y = f(x)
        #|  let q : y === Z = p
        #|  Id::sym(q)
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let st : Array[Bool] = [false]
        #|fn flip(_u : Int) -> Bool { st[0] = not(st[0]); st[0] }
        #|struct Rn { run : (Int) -> Bool }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|fn bad(n : False) -> String { match n { } }
        #|fn go(r : Rn) -> String {
        #|  let a = (r.run)(1) // one call
        #|  let c = a
        #|  match Bool::deq(a, idx(mkw(a))) {
        #|    Yes(_) => "equal"
        #|    No(n) => { println("impossible"); bad(n(Refl)) }
        #|  }
        #|}
        #|fn main { println(go({ run: flip })) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// valid: without `let b = a` it is accepted
        #|trait Q { q(Self) -> Int }
        #|impl Q for Int with q(x) { println("run"); x }
        #|enum V : Int -> Type { V(x : Int) : V(x) }
        #|fn[x : Int] get(p : V(x)) -> Int { x }
        #|fn[T : Q] g(r : T) -> Int { let a = r.q(); let b = a; get(V(a)) }
        #|fn main { println(g(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// valid: `say(i)` has the name `a`
        #|enum V : Int -> Type { V(x : Int) : V(x) }
        #|fn say(n : Int) -> Int { println("s\{n}"); n }
        #|fn[x : Int] get(p : V(x)) -> Int { x }
        #|fn main { for i in 0..<3 { let a = say(i); println(get(V(a))) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// valid: `say(i)` has the name `a`
        #|enum V : Int -> Type { V(x : Int) : V(x) }
        #|fn say(n : Int) -> Int { println("s\{n}"); n }
        #|fn[x : Int] get(p : V(x)) -> Int { x }
        #|fn main { let mut m = 0; let i = m; let a = say(i); println(get(V(a))); m = 3; println(m) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: a type of the package with the name `Id`" {
  inspect(
    attack(
      "safe",
      (
        #|enum Id[A](x : A, y : A) { Refl }
        #|enum P : Nat -> Prop { P0 : P(0) }
        #|fn r() -> Id((0 : Nat), 1) { Refl }
        #|lemma l : (q : P(0)) -> P(1) = proof {
        #|  intros q
        #|  rewrite <- r()
        #|  exact q
        #|}
        #|lemma no(p : P(1)) -> False { match p {} }
        #|lemma bad() -> False { no(l(P0)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:3: error: rewrite needs an equation, not 0 === 1
    ),
  )
}

///|
/// In `match e as x in E(n) return R { .. }`, `n` is a variable, but not one
/// that has a value: `e : E(raise err)` has a constructor.
test "safe, attack: the index of a scrutinee may be an error" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|lemma bad() -> False { match (Refl : h(true) === h(true)) as x in Id[_](_)(n) return False { } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:4:24: error: match is not exhaustive; missing case(s):
      #|  _
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|lemma bad() -> False { match (Refl : h(true) === h(true)) as x in Id[_](_)(n) return False { } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:4:24: error: match is not exhaustive; missing case(s):
      #|  _
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum E : (Bool) -> Type { ET : E(h(true)); EF(p : False) : E(false) }
        #|lemma bad() -> False { match ET as x in E(n) return False { EF(p) => p } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:24: error: match is not exhaustive; missing case(s):
      #|  ET
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum E : (Bool) -> Type { ET : E(h(true)); EF(p : False) : E(false) }
        #|lemma bad() -> False { match ET as x in E(n) return False { EF(p) => p } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:24: error: match is not exhaustive; missing case(s):
      #|  ET
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum E : (Bool) -> Type { ET : E(h(true)); EF(p : False) : E(false) }
        #|lemma bad() -> False { match ET as x in E(n) return False { EF(p) => p } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:24: error: match is not exhaustive; missing case(s):
      #|  ET
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(b : Bool) -> Nat { 0 }
        #|lemma l(b : Bool, c : Bool, p : h(b) === h(c), q : zero(h(c)) === 0) -> zero(h(b)) === 0 { proof { rewrite p; exact q } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:100: error: rewrite: h(b) may raise an error, and in cubical type theory only values are rewritten
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(b : Bool) -> Nat { 0 }
        #|lemma l(b : Bool, c : Bool, p : h(b) === h(c), q : zero(h(c)) === 0) -> zero(h(b)) === 0 { proof { rewrite p; exact q } }
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|fn zero(b : Bool) -> Nat { 0 }
        #|lemma l(b : Bool, c : Bool, p : h(b) === h(c), q : zero(h(c)) === 0) -> zero(h(b)) === 0 { proof { rewrite p; exact q } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:5:100: error: rewrite: h(b) may raise an error, and in cubical type theory only values are rewritten
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum V { }
        #|fn kf() -> V raise Ez { raise Ez(1) }
        #|fn hn() -> Nat raise Ez { raise Ez(1) }
        #|enum E : (V) -> Type { ET : E(kf()) }
        #|lemma bad() -> False { match ET as x in E(n) return False { } }
      ),
    ),
    content=(
      #|t.mbtpp:8:24: error: match is not exhaustive; missing case(s):
      #|  _
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum V { }
        #|fn kf() -> V raise Ez { raise Ez(1) }
        #|fn hn() -> Nat raise Ez { raise Ez(1) }
        #|enum E : (V) -> Type { ET : E(kf()) }
        #|lemma bad() -> False { match ET as x in E(n) return False { } }
      ),
    ),
    content=(
      #|t.mbtpp:8:24: error: match is not exhaustive; missing case(s):
      #|  _
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn h(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { b } }
        #|enum V { }
        #|fn kf() -> V raise Ez { raise Ez(1) }
        #|fn hn() -> Nat raise Ez { raise Ez(1) }
        #|enum G : (Nat, Nat) -> Type { GT : G(hn(), S(hn())); GF(p : False) : G(0, 0) }
        #|lemma bad() -> False { match GT as x in G(n, m) return False { GF(p) => p } }
      ),
    ),
    content=(
      #|t.mbtpp:8:24: error: match is not exhaustive; missing case(s):
      #|  GT
    ),
  )
}

///|
/// What the variable of a `let` is when it is matched says what the call is, in
/// the goal, in hypotheses and in definitions.
test "safe: calls with names in proofs" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|lemma l(k : Nat, ih0 : k + 0 === k) -> S(k) + 0 === S(k) { let m = k + 0; let ih : m === k = ih0; proof { rewrite ih; rfl } }
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma l(k : Nat, ih0 : k + 0 === k) -> S(k) + 0 === S(k) { let m = k + 0; let ih : m === k = ih0; proof { rewrite ih; rfl } }
        #|fn main { }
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
        #|lemma l(f : (Nat) -> Bool, x : Nat, p : f(x) === true) -> (if f(x) { 1 } else { 0 }) === 1 { let b = f(x); match b { true => Refl; false => match p { } } }
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma l(f : (Nat) -> Bool, x : Nat, p : f(x) === true) -> (if f(x) { 1 } else { 0 }) === 1 { let b = f(x); match b { true => Refl; false => match p { } } }
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn l(x0 : Int) -> Int {
        #|  let x1 = x0 * x0 + 1
        #|  let x2 = x1 * x1 + 1
        #|  let x3 = x2 * x2 + 1
        #|  let x4 = x3 * x3 + 1
        #|  let x5 = x4 * x4 + 1
        #|  let x6 = x5 * x5 + 1
        #|  let x7 = x6 * x6 + 1
        #|  let x8 = x7 * x7 + 1
        #|  let x9 = x8 * x8 + 1
        #|  let x10 = x9 * x9 + 1
        #|  let x11 = x10 * x10 + 1
        #|  let x12 = x11 * x11 + 1
        #|  let x13 = x12 * x12 + 1
        #|  let x14 = x13 * x13 + 1
        #|  let x15 = x14 * x14 + 1
        #|  let x16 = x15 * x15 + 1
        #|  let x17 = x16 * x16 + 1
        #|  let x18 = x17 * x17 + 1
        #|  x18
        #|}
        #|fn main { }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn lt(a : Nat, b : Nat) -> Bool { match (a, b) { (_, Z) => false; (Z, S(_)) => true; (S(x), S(y)) => lt(x, y) } }
        #|fn foo(n : Nat, m : Nat) -> Nat { match lt(n, m) { true => 1; false => 1 } }
        #|fn addn(a : Nat, b : Nat) -> Nat { match a { Z => b; S(k) => S(addn(k, b)) } }
        #|lemma add0(a : Nat) -> addn(a, 0) === a { match a { Z => Refl; S(k) => Id::cong(S, add0(k)) } }
        #|lemma addS(a : Nat, b : Nat) -> addn(a, S(b)) === S(addn(a, b)) { match a { Z => Refl; S(k) => Id::cong(S, addS(k, b)) } }
        #|lemma l(n : Nat, m : Nat) -> foo(n, m) === 1 { let y = lt(n, m); match y { true => Refl; false => Refl } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn lt(a : Nat, b : Nat) -> Bool { match (a, b) { (_, Z) => false; (Z, S(_)) => true; (S(x), S(y)) => lt(x, y) } }
        #|fn b2n(b : Bool) -> Nat { if b { 1 } else { 1 } }
        #|fn addn(a : Nat, b : Nat) -> Nat { match a { Z => b; S(k) => S(addn(k, b)) } }
        #|lemma add0(a : Nat) -> addn(a, 0) === a { match a { Z => Refl; S(k) => Id::cong(S, add0(k)) } }
        #|lemma addS(a : Nat, b : Nat) -> addn(a, S(b)) === S(addn(a, b)) { match a { Z => Refl; S(k) => Id::cong(S, addS(k, b)) } }
        #|fn l(n : Nat, m : Nat) -> Nat { let y = lt(n, m); let p : b2n(y) === 1 = match lt(n, m) { true => Refl; false => Refl }; 1 }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn addn(a : Nat, b : Nat) -> Nat { match a { Z => b; S(k) => S(addn(k, b)) } }
        #|lemma add0(a : Nat) -> addn(a, 0) === a { match a { Z => Refl; S(k) => Id::cong(S, add0(k)) } }
        #|lemma addS(a : Nat, b : Nat) -> addn(a, S(b)) === S(addn(a, b)) { match a { Z => Refl; S(k) => Id::cong(S, addS(k, b)) } }
        #|fn l(a : Nat) -> Nat { let y = addn(a, 0); let p : y === a = proof { rewrite add0(a); rfl }; 1 }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn hN(b : Bool) -> Nat raise Ez { if b { raise Ez(1) } else { 2 } }
        #|fn zN(x : Nat) -> Nat { 0 }
        #|fn go(u : (Nat) -> Bool!pure, n : Nat) -> Nat raise Ez { let b = hN(u(n)); let c = u(n); let p : zN(hN(u(n))) === 0 = Refl; b }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|struct Rn { k : Nat }
        #|fn h(a : Nat) -> Nat raise Ez { match a { Z => raise Ez(1); S(k) => k } }
        #|fn go(n : Nat, r : Rn) -> Nat raise Ez { let a = h(S(match n { Z => (0 : Nat); S(k0) => k0 })); let b = h(S(a)); let x = match r.k { Z => a; S(k5) => k5 }; x }
        #|fn main { println(try go(3, { k: 2 }) catch { Ez(_) => (9 : Nat) }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn h(a : Nat, b : Nat) -> Nat { match a { Z => b; S(k) => S(h(k, b)) } }
        #|fn l(n : Nat, m : Nat) -> Nat { let a = h(n, m); match a { S(_) => 7; Z => match h(n, m) { Z => 1; S(k) => k } } }
        #|fn l2(n : Nat, m : Nat) -> Nat { let a = h(n, m); match a { S(_) => 7; Z => { let p : (match h(n, m) { Z => 1; S(k) => k }) === 1 = Refl; 1 } } }
        #|fn l3(n : Nat, m : Nat) -> Nat { let a = h(n, m); match a { S(j) => match h(n, m) { Z => 1; S(k) => k }; Z => 1 } }
        #|fn main { println(l(0, 0) + l2(0, 0) + l3(1, 1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: variables of patterns have names too" {
  inspect(
    attack(
      "safe",
      (
        #|fn go(u : (Nat) -> Bool!pure, n : Nat) -> Bool { let (b, c) = (u(n), 1); match b { true => { let p : b === true = Refl; b }; false => b } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn hN(b : Bool) -> Nat raise Ez { if b { raise Ez(1) } else { 2 } }
        #|fn zN(x : Nat) -> Nat { 0 }
        #|fn go(b : Bool) -> Nat raise Ez { match hN(b) { a => { let p : zN(a) === 0 = Refl; a } } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn go(f : (Nat) -> Nat!pure, n : Nat) -> Nat {
        #|  let a = match n { Z => f(n); S(k) => k }
        #|  match a { Z => { let p : a === 0 = Refl; 1 }; S(_) => 0 }
        #|}
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let gar : Array[Nat] = [0]
        #|fn tick(n : Nat) -> Nat { gar[0] = S(gar[0]); gar[0] }
        #|fn go(m : Nat, b : Nat) -> Nat { let (a, d) = (tick(m), b); match a { S(_) => 7; Z => match a { Z => 7; S(k8) => 1 } } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cn : Array[Int] = [0]
        #|fn flip(_u : Int) -> Bool { cn[0] = cn[0] + 1; println("call"); cn[0] % 2 == 1 }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|fn go(i : Int) -> Bool { match flip(i) { true as a => idx(mkw(a)); false => false } }
        #|fn main { println(go(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: what a call that reads gives is not known" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ga : Array[Int] = [0]
        #|fn tf(f : (Int) -> Int) -> (Int) -> Int { transp((_) => (Int) -> Int, i0, f) }
        #|fn tick(x : Int) -> Int { ga[0] = ga[0] + 1; ga[0] }
        #|fn go() -> Int { match Some(tf(tick)(4)) { Some(x) => x + 1; None => 0 } }
        #|fn main { println(go()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cn : Array[Int] = [0]
        #|fn flip(_u : Int) -> Bool { cn[0] = cn[0] + 1; println("call"); cn[0] % 2 == 1 }
        #|trait Q { q(Self) -> Bool }
        #|impl Q for Int with q(x) { flip(x) }
        #|fn go(i : Int) -> String { match Cons(i.q(), Nil).map((a : Bool) => "x") { Cons(s, _) => s; Nil => "" } }
        #|fn main { println(go(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let ga : Array[Int] = [0]
        #|fn tick(x : Int) -> Int { ga[0] = ga[0] + x; ga[0] }
        #|fn ap(f : (Int) -> Int, x : Int) -> Int { f(x) }
        #|fn main { println(match Some(ap(tick, 2)) { Some(v) => v; None => 5 }) }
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
        #|let ga : Array[Int] = [0]
        #|enum W(n : Int) { W(Bool) }
        #|fn mkw(n : Int) -> W(n) { W::W(true) }
        #|fn[n : Int] len2(w : W(n)) -> Int { n }
        #|fn[a : Int, b : Int] bad(p : a === b) -> Unit { println("bad") }
        #|fn tick(x : Int) -> Int { ga[0] = ga[0] + x; ga[0] }
        #|fn main { let a = (hcomp((_) => [], tick) : (Int) -> Int)(2); println(len2(mkw(a))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cn : Array[Int] = [0]
        #|fn flip(_u : Int) -> Bool { cn[0] = cn[0] + 1; println("call"); cn[0] % 2 == 1 }
        #|trait Q { q(Self) -> Bool }
        #|impl Q for Int with q(x) { flip(x) }
        #|fn go(i : Int) -> String { let a = i.q(); let b = i.q(); let p : a === b = Refl; "" }
        #|fn main { println(go(1)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:76: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?879(i, a, b) === ?879(i, a, b)
    ),
  )
}

///|
test "safe, attack: a call of an unknown function is written once" {
  inspect(
    attack(
      "safe",
      (
        #|let cn : Array[Int] = [0]
        #|fn flip(_u : Int) -> Bool { cn[0] = cn[0] + 1; println("call"); cn[0] % 2 == 1 }
        #|struct Rn { run : (Int) -> Bool }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|fn go(r : Rn) -> Bool { let w = mkw((r.run)(1)); idx(w) }
        #|fn main { println(go({ run: flip })) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in go: an implicit argument is Rn::run(#1, 1), whose effects would happen again
      #|hint: give the value a name with `let` before
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cn : Array[Int] = [0]
        #|fn flip(_u : Int) -> Bool { cn[0] = cn[0] + 1; println("call"); cn[0] % 2 == 1 }
        #|struct Rn { run : (Int) -> Bool }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|fn bad(n : False) -> String { match n { } }
        #|fn go(r : Rn) -> String { let w = { let a = (r.run)(1); mkw(a) }; match Bool::deq(idx(w), idx(w)) { Yes(_) => "eq"; No(n) => { println("impossible"); bad(n(Refl)) } } }
        #|fn main { println(go({ run: flip })) }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: in go: an implicit argument is Rn::run(#1, 1), whose effects would happen again
      #|hint: give the value a name with `let` before
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cn : Array[Int] = [0]
        #|fn flip(_u : Int) -> Bool { cn[0] = cn[0] + 1; println("call"); cn[0] % 2 == 1 }
        #|struct Rn { run : (Int) -> Bool }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|fn[T : Type] idt(x : T) -> T { x }
        #|fn go(r : Rn) -> Bool { match Some(idt((r.run)(1))) { Some(a) => idx(mkw(a)); None => false } }
        #|fn main { println(go({ run: flip })) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cn : Array[Int] = [0]
        #|fn flip(_u : Int) -> Bool { cn[0] = cn[0] + 1; println("call"); cn[0] % 2 == 1 }
        #|enum W(n : Bool) { W(Bool) }
        #|fn mkw(n : Bool) -> W(n) { W::W(true) }
        #|fn[n : Bool] idx(w : W(n)) -> Bool { n }
        #|trait Q { q(Self) -> Bool }
        #|impl Q for Int with q(x) { flip(x) }
        #|fn go(i : Int) -> Bool { match Some(i.q()) { Some(a) => idx(mkw(a)); None => false } }
        #|fn main { println(go(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Tr { get(Self) -> Nat }
        #|impl Tr for Int with get(_) { 1 }
        #|enum V(n : Nat) { V }
        #|fn mk(n : Nat) -> V(n) { V::V }
        #|fn[n : Nat] ix(v : V(n)) -> Nat { n }
        #|fn[T : Type] idt(x : T) -> T { x }
        #|fn[X : Tr] h(x : X) -> Nat { let g = x.get(); let v = mk(g); ix(v) }
        #|fn main { println(h(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Tr { get(Self) -> Nat }
        #|impl Tr for Int with get(_) { 1 }
        #|enum V(n : Nat) { V }
        #|fn mk(n : Nat) -> V(n) { V::V }
        #|fn[n : Nat] ix(v : V(n)) -> Nat { n }
        #|fn[T : Type] idt(x : T) -> T { x }
        #|fn h(x : Int) -> Nat { let v = mk(x.get()); ix(v) }
        #|fn main { println(h(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: a row and a type that is no row" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|struct Rn { run : (Nat) -> Nat; k : Nat }
        #|fn h(a : Nat) -> Nat raise Ez { match a { Z => raise Ez(1); S(k) => k } }
        #|fn go(n : Nat, k : Nat, r : Rn, f : (Nat) -> Nat!pure) -> Nat raise Ez { let a = (z : Nat) => (match r.k { Z => z; S(k0) => k0 }); let c = h(k); let d = f(k); let p : a(k) === a(n) = Refl; 1 }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:5:184: error: type mismatch
      #|  expected: %mbody(match Rn::k(r) { Z => k; S(k0) => k0 }) === %mbody(match Rn::k(r) { Z => n; S(k0) => k0 })
      #|  actual:   ?864(n, k, r, f, c, d) === ?864(n, k, r, f, c, d)
    ),
  )
}

///|
/// With cubical, a match on a type with indices is an eliminator, which gets
/// the indices: `R : V(raise err)` is a value.
test "safe, attack: the indices of a match are not computed" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|// also with `safe, set-level-cubical`
        #|suberror Ez { Ez(Int) }
        #|enum V : (Nat) -> Type { R : V(2) }
        #|// checked to be `raise Ez(1)`, though its type has no error
        #|fn cv(s : V(2)) -> Bool { match s as s in V(n) return Bool { R => true } }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|lemma bad() -> False { match dis(cv(R)) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
        #|fn main { println(cv(R)) }
      ),
    ),
    content=(
      #|t.mbtpp:11:54: error: type mismatch
      #|  expected: (raise Ez(1)) === true
      #|  actual:   cv(R) === true
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|// also with `safe, set-level-cubical`
        #|suberror Ez { Ez(Int) }
        #|enum V : (Nat) -> Type { R : V(raise Ez(1)) }
        #|// checked to be `raise Ez(1)`, though its type has no error
        #|fn cv(s : V(raise Ez(1))) -> Bool { match s as s in V(n) return Bool { R => true } }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|lemma bad() -> False { match dis(cv(R)) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
        #|fn main { println(cv(R)) }
      ),
    ),
    content=(
      #|t.mbtpp:11:54: error: type mismatch
      #|  expected: (raise Ez(1)) === true
      #|  actual:   cv(R) === true
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|// also with `safe, set-level-cubical`
        #|suberror Ez { Ez(Int) }
        #|enum V : (Nat) -> Type { R : V(raise Ez(1)) }
        #|// checked to be `raise Ez(1)`, though its type has no error
        #|fn cv(s : V(raise Ez(1))) -> Bool { match s as s in V(n) return Bool { R => true } }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|lemma bad() -> False { match dis(cv(R)) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
        #|fn main { println(cv(R)) }
      ),
    ),
    content=(
      #|t.mbtpp:11:54: error: type mismatch
      #|  expected: (raise Ez(1)) === true
      #|  actual:   cv(R) === true
    ),
  )
}

///|
/// The types of the indices were checked for the values of those before.
test "safe, attack: an index that others depend on is a value" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|// should be rejected: an index of type `Type`, for a datatype in `Type`
        #|enum P { P(Nat, Bool) }
        #|suberror Ez { Ez(Int) }
        #|enum V : (n : Nat, a : Bool, h : P(n,a) === P(n,true), z : Id::subst(h, (p : P) => (match p { P(_, true) => (Type(1)) -> Type; P(_, false) => (Type(1)) -> Type(1) } : Type(2)), (match a { true => (_ : Type(1)) => Nat; false => (_ : Type(1)) => Type }))(Type)) -> Type {
        #|  MkV : V(raise Ez(1), false, Refl, Bool)
        #|}
        #|fn main {}
      ),
    ),
    content=(
      #|t.mbtpp:6:3: error: in V::MkV: the types of the indices of V depend on this one, so it has to be a value, but raise Ez(1) may raise an error
      #|hint: give the value a name with `let` before; a function whose type has `!pure` does not raise
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum V : (z : Type) -> Type { MkV : V(Bool) }
        #|fn main {}
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in V: the universe level 1 is not below 0: V has an index of type Type, which is in Type(1), so it cannot be in Type (with cubical, it has copies of the equations between the indices)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|// should be rejected: an index of type `Type`, for a datatype in `Type`
        #|enum P { P(Nat, Bool) }
        #|suberror Ez { Ez(Int) }
        #|enum V : (n : Nat, a : Bool, h : P(n,a) === P(n,true), z : Id::subst(h, (p : P) => (match p { P(_, true) => (Type(1)) -> Type; P(_, false) => (Type(1)) -> Type(1) } : Type(2)), (match a { true => (_ : Type(1)) => Nat; false => (_ : Type(1)) => Type }))(Type)) -> Type {
        #|  MkV : V(1, false, Refl, Bool)
        #|}
        #|fn main {}
      ),
    ),
    content=(
      #|t.mbtpp:6:21: error: type mismatch
      #|  expected: P(1, false) === P(1, true)
      #|  actual:   ?1129 === ?1129
    ),
  )
}

///|
test "safe, attack: a function in a type raises what its type says" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|enum E { }
        #|lemma[s : Option[(Int) -> E]] get(p : s === s) -> s === None { match s { Some(f) => match f(1) { }; None => Refl } }
        #|lemma bad() -> Some((x : Int) => (raise Ez(x) : E)) === None { get((Refl : Some((x : Int) => (raise Ez(x) : E)) === Some((x : Int) => (raise Ez(x) : E)))) }
        #|lemma worse() -> False { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:5:35: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|enum E { }
        #|lemma[s : Option[Code[E]]] get(p : s === s) -> s === None { match s { Some(c) => match c.run() { }; None => Refl } }
        #|lemma bad() -> Some((code { raise Ez(1) } : Code[E])) === None { get((Refl : Some((code { raise Ez(1) } : Code[E])) === Some((code { raise Ez(1) } : Code[E])))) }
        #|lemma worse() -> False { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:5:29: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|enum E { }
        #|lemma[s : Option[(Int) -> E]] get(p : s === s) -> s === None { match s { Some(f) => match f(1) { }; None => Refl } }
        #|lemma bad() -> False { match get((Refl : ({ fn lc(x : Int) -> E { raise Ez(x) }; Some(lc) }) === { fn lc(x : Int) -> E { raise Ez(x) }; Some(lc) })) { } }
      ),
    ),
    content=(
      #|t.mbtpp:5:67: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|// also with `safe, cubical` and `safe, set-level-cubical`
        #|suberror Ez { Ez(Int) }
        #|fn hc(b : Bool, c : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { true } }
        #|struct S { f : (Bool) -> Bool }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[s : S] d(p : s === s) -> O((s.f)(true)) { dis((s.f)(true)) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|// in a type, a lambda whose body raises has the type `(Bool) -> Bool`
        #|lemma bad() -> False { match d((Refl : ({ f: (x : Bool) => hc(x, x) } : S) === { f: (x : Bool) => hc(x, x) })) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
        #|fn main { println("ok") }
      ),
    ),
    content=(
      #|t.mbtpp:12:62: error: this call may raise an error; use it inside `try` or in a function declared with `raise`
    ),
  )
}

///|
/// The kernel checks the eliminators in the types that the elaborator found.
test "safe: matches on types with indices in types" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn l(a : Bool, b : Bool, h : a === b) -> Nat { let z : (match h { Refl => 1 }) === 1 = match h { Refl => Refl }; 1 }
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
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|fn l(v : Vec[Nat](1)) -> Nat { let z : (match v { Cons(a, _) => 1 }) === 1 = match v { Cons(_, _) => Refl }; 1 }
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
        #|enum V : (a : Bool, b : Bool, h : a === b, z : (match h { Refl => 1 }) === 1) -> Type { MkV(n : Bool) : V(n, n, Refl, Refl) }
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
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Fin : (Nat) -> Type { FZ[n : Nat] : Fin(S(n)); FS[n : Nat](Fin(n)) : Fin(S(n)) }
        #|
        #|fn[A, n : Nat] hd(v : Vec[A](S(n))) -> A { match v { Cons(a, _) => a } }
        #|lemma l(n : Nat, v : Vec[Nat](S(S(n)))) -> (match v { Cons(a, Cons(b, r)) => b }) === hd(match v { Cons(a, r) => r }) { match v { Cons(_, Cons(_, _)) => Refl } }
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
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|enum D : (Nat, Nat) -> Type { MkD(n : Nat) : D(n, n) }
        #|fn[A, n : Nat] hd(v : Vec[A](S(n))) -> A { match v { Cons(a, _) => a } }
        #|lemma l(c : Circle) -> (match c { Base => 3; Loop(i) => 3 }) === 3 { match c { Base => Refl; Loop(i) => Refl } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|enum D : (Nat, Nat) -> Type { MkD(n : Nat) : D(n, n) }
        #|fn[A, n : Nat] hd(v : Vec[A](S(n))) -> A { match v { Cons(a, _) => a } }
        #|fn l(n : Nat, d : D(n, n)) -> Nat { let z : (match d { MkD(k) => k }) === (match d { MkD(k) => k }) = Refl; 1 }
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
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|enum D : (Nat, Nat) -> Type { MkD(n : Nat) : D(n, n) }
        #|fn[A, n : Nat] hd(v : Vec[A](S(n))) -> A { match v { Cons(a, _) => a } }
        #|fn l(c : Circle) -> Nat { let z : (match c { Base => Base; Loop(i) => Loop(i) } : Circle) === (match c { Base => Base; Loop(i) => Loop(i) } : Circle) = Refl; 1 }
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
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|enum D : (Nat, Nat) -> Type { MkD(n : Nat) : D(n, n) }
        #|fn[A, n : Nat] hd(v : Vec[A](S(n))) -> A { match v { Cons(a, _) => a } }
        #|fn l(n : Nat, v : Vec[Nat](n)) -> Nat { let z : (match v as x in Vec(m) return Vec[Nat](m) { Nil => Nil; Cons(a, r) => Cons(a, r) }) === (match v as x in Vec(m) return Vec[Nat](m) { Nil => Nil; Cons(a, r) => Cons(a, r) }) = Refl; 1 }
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
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Fin : (Nat) -> Type { FZ[n : Nat] : Fin(S(n)); FS[n : Nat](Fin(n)) : Fin(S(n)) }
        #|
        #|fn[A, n : Nat] hd(v : Vec[A](S(n))) -> A { match v { Cons(a, _) => a } }
        #|lemma l(n : Nat, v : Vec[Nat](S(n))) -> (match v { Cons(a, r) => 5 }) === 6 { match v { Cons(_, _) => Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:6:103: error: type mismatch
      #|  expected: 5 === 6
      #|  actual:   ?1129(n, _, _) === ?1129(n, _, _)
    ),
  )
}

///|
test "safe: a call in a constructor has a name" {
  inspect(
    attack(
      "safe",
      (
        #|enum W(n : Nat) { W }
        #|fn mk(n : Nat) -> W(n) { W }
        #|fn[n : Nat] ix(w : W(S(n))) -> Nat { 1 }
        #|fn go(f : (Nat) -> Nat!pure) -> Nat { let k = S(f(1)); ix(mk(k)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// These were not translated, so the value of the operation was used as its result.
test "safe, attack: `ctl` operations in the arms of a `match` in a `try`" {
  inspect(
    attack(
      "safe",
      (
        #|enum Void { }
        #|effect St { ctl Stop() -> Void }
        #|fn some(o : Option[Void]) -> Bool { match o { Some(_) => true; None => false } }
        #|lemma never(o : Option[Void]) -> some(o) === false { match o { None => Refl; Some(v) => match v { } } }
        #|// `try` around a `match` whose arm performs a `ctl` operation: it is not translated
        #|fn t() -> Option[Void] {
        #|  try { (try { match 0 { _ => Some(perform Stop()) } } catch { _ => None }) } catch { Stop() => None }
        #|}
        #|lemma l() -> some(t()) === true { Refl }
        #|lemma bad() -> False { match Id::trans(Id::sym(l()), never(t())) { } }
        #|fn main { println("proved False") }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: `try` and `defer` around code that performs `ctl` operations are not supported yet
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|effect Ch { ctl Ch() -> Bool }
        #|fn r(b : Bool) -> Int raise Ez { if b { raise Ez(1) } else { 2 } }
        #|fn i(b : Bool) -> Int { if b { 1 } else { 0 } }
        #|fn t(b : Bool) -> Int!Ch { try { if b { i(perform Ch()) } else { r(false) } } catch { _ => 5 } }
        #|// must be i(true) + i(false) = 1
        #|fn main { println(try t(true) catch { Ch() => resume(true) + resume(false) }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: `try` and `defer` around code that performs `ctl` operations are not supported yet
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|effect Ch { ctl Ch() -> Bool }
        #|fn r(b : Bool) -> Int raise Ez { if b { raise Ez(1) } else { 2 } }
        #|fn i(b : Bool) -> Int { if b { 1 } else { 0 } }
        #|fn t(b : Bool) -> Int!Ch { try { guard b else { return i(perform Ch()) }; r(false) } catch { _ => 5 } }
        #|fn main { println(try t(false) catch { Ch() => resume(true) + resume(false) }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: `try` and `defer` around code that performs `ctl` operations are not supported yet
    ),
  )
}

///|
test "safe: instances with bounds whose methods call each other" {
  inspect(
    attack(
      "safe",
      (
        #|trait Sh { area(Self) -> Int; name(Self) -> Int = _ }
        #|impl Sh with name(self) { self.area() }
        #|impl Sh for Int with area(x) { x }
        #|impl[T : Sh] Sh for Option[T] with area(o) { 0 }
        #|fn main { println(match Some(Some(0).area()) { Some(x) => x; None => 7 }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cell : Array[Int] = [0]
        #|trait Sh { area(Self) -> Int; nm(Self) -> Int = _ }
        #|impl Sh with nm(self) { self.area() }
        #|struct X { x : Int }
        #|impl Sh for X with area(x) { cell[0] = cell[0] + 1; cell[0] }
        #|impl[T : Sh] Sh for Option[T] with area(o) { match o { Some(v) => v.area(); None => 0 } }
        #|fn main { let a : Option[X] = Some({ x: 1 }); let y = a.nm(); let z = a.nm(); let p : y === z = Refl; println(y); println(z) }
      ),
    ),
    content=(
      #|t.mbtpp:8:97: error: type mismatch
      #|  expected: y === z
      #|  actual:   ?882(y, z) === ?882(y, z)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let cell : Array[Int] = [0]
        #|trait Sh { area(Self) -> Int; nm(Self) -> Int = _ }
        #|impl Sh with nm(self) { self.area() }
        #|struct X { x : Int }
        #|impl Sh for X with area(x) { cell[0] = cell[0] + 1; cell[0] }
        #|impl[T : Sh] Sh for Option[T] with area(o) { match o { Some(v) => v.area(); None => 0 } }
        #|impl Sh for Int with area(x) { x }
        #|fn main { let a = Some(3); let y = a.nm(); let p : y === 3 = Refl; println(match Some(a.nm()) { Some(3) => 1; _ => 0 }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: a local `let mut` in an arm that is not reached" {
  inspect(
    attack(
      "safe",
      (
        #|fn t() -> Int {
        #|  match (if true { Some(5) } else { let mut m = 3; Some(m) }) {
        #|    None => 1
        #|    Some(v) => v
        #|  }
        #|}
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn t() -> Int {
        #|  try 5 catch { _ => { for i in 0..<3 { }; 1 } } noraise { v => v }
        #|}
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: a type with an index does not hold closures" {
  inspect(
    attack(
      "safe",
      (
        #|enum W(n : Nat) { Mw(Int) }
        #|fn[n : Nat] ws(w : W(n)) -> Int { match w { Mw(x) => x } }
        #|struct A1 { len : Nat; v : W(len) }
        #|let xs : Array[A1] = [{ len: 1, v: W::Mw(4) }]
        #|fn main { for a in xs { println(ws(a.v)) } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum W(n : Nat) { Mw(Int) }
        #|fn[n : Nat] ws(w : W(n)) -> Int { match w { Mw(x) => x } }
        #|fn t(n : Nat, vs : Array[W(n)]) -> Int {
        #|  let v = vs[0]
        #|  let x = ws(v)
        #|  let p : ws(v) === x = Refl
        #|  x
        #|}
        #|fn main { println(t(1, [W::Mw(4)])) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct P { t : Type }
        #|struct H(p : P) { f : p.t }
        #|let cell : Array[Int] = [0]
        #|fn tick() -> H({ t: (Unit) -> Int }) { { f: (u) => { cell[0] = cell[0] + 1; cell[0] } } }
        #|fn main { let h = tick(); let y = (h.f)(()); let z = (h.f)(()); let p : y === z = Refl; println(y); println(z) }
      ),
    ),
    content=(
      #|t.mbtpp:6:83: error: type mismatch
      #|  expected: y === z
      #|  actual:   ?868(h, y, z) === ?868(h, y, z)
      #|hint: `h`, `y`, `z` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct P { t : Type }
        #|struct H(p : P) { f : p.t }
        #|let cell : Array[Int] = [0]
        #|fn tick() -> H({ t: (Unit) -> Int }) { { f: (u) => { cell[0] = cell[0] + 1; cell[0] } } }
        #|fn[p : P] use(h : H(p), g : (p.t) -> Int) -> Bool { let y = g(h.f); let z = g(h.f); let q : y === z = Refl; y == z }
        #|fn main { println(use(tick(), (f) => f(()))) }
      ),
    ),
    content=(
      #|t.mbtpp:6:103: error: type mismatch
      #|  expected: y === z
      #|  actual:   ?869(p, e, h, g, y, z) === ?869(p, e, h, g, y, z)
      #|hint: `y`, `z` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum K : (Bool) -> Type { A((Unit) -> Int) : K(true); B : K(false) }
        #|let cell : Array[Int] = [0]
        #|fn tick(b : Bool) -> K(b) { match b { true => A((u) => { cell[0] = cell[0] + 1; cell[0] }); false => B } }
        #|fn go(k : K(true)) -> Int { match k { A(f) => f(()) } }
        #|fn main { let k = tick(true); let y = go(k); let z = go(k); let p : y === z = Refl; println(y); println(z) }
      ),
    ),
    content=(
      #|t.mbtpp:6:79: error: type mismatch
      #|  expected: y === z
      #|  actual:   ?865(k, y, z) === ?865(k, y, z)
      #|hint: `k`, `y`, `z` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
/// The type of a field is that in the constructor, where the others are variables.
test "safe: fields whose types mention other fields" {
  inspect(
    attack(
      "safe",
      (
        #|enum T { A; B }
        #|fn ty(b : Bool) -> Type { match b { true => Nat; false => Bool } }
        #|struct S1 { b : Bool; h : b === true; v : (match h { Refl => Nat }) }
        #|fn main { let s : S1 = { b: true, h: Refl, v: 3 }; println(1) }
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
        #|enum T { A; B }
        #|fn ty(b : Bool) -> Type { match b { true => Nat; false => Bool } }
        #|struct S1 { b : Bool; h : b === true; v : (match h { Refl => Nat }) }
        #|fn main { let s : S1 = { b: true, h: Refl, v: 3 }; println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|struct S2[A] { n : Nat; v : Vec[A](S(n)); w : (match v { Cons(_, _) => A }); k : w === w }
        #|struct S3[A] { b : Bool; h : b === true; v : (match h { Refl => A }); p : (match h { Refl => v }) === (match h { Refl => v }) }
        #|fn main { let s : S2[Nat] = { n: 0, v: Cons(3, Nil), w: 3, k: Refl }; println(s.w); let t : S3[Nat] = { b: true, h: Refl, v: 3, p: Refl }; println(t.v) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct P[A] { a : A; b : A; h : a === b }
        #|struct Sg[A] { B : (A) -> Type; x : A; y : B(x); z : y === y }
        #|struct L.{u}(A : Type(u)) { T : Type(u); t : T; f : (A) -> T; q : (a : A) -> f(a) === t }
        #|fn use(s : Sg[Nat]) -> (s.B)(s.x) { s.y }
        #|fn lq(l : L(Nat), n : Nat) -> (l.f)(n) === l.t { (l.q)(n) }
        #|fn main { let s : Sg[Nat] = { B: (n) => Bool, x: 3, y: true, z: Refl }; let l : L(Nat) = { T: Bool, t: true, f: (_) => true, q: (_) => Refl }; let p = lq(l, 3); println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: the levels of the fields of a struct" {
  inspect(
    attack(
      "safe",
      (
        #|struct Hide.{u} { T : Type(u); t : T; q : t === t }
        #|struct Two.{u, v}(A : Type(u)) { B : (A) -> Type(v); a : A; b : B(a); c : b === b }
        #|fn a.{u}(h : Hide.{u}) -> h.T { h.t }
        #|fn b(h : Hide.{1}) -> h.T { h.t }
        #|fn c.{u, v}(A : Type(u), t : Two.{u, v}(A)) -> (t.B)(t.a) { t.b }
        #|lemma d.{u, v}(A : Type(u), t : Two.{u, v}(A)) -> t.b === t.b { t.c }
        #|fn main { let h : Hide.{0} = { T: Nat, t: 3, q: Refl }; let k : Hide.{1} = { T: Type, t: Nat, q: Refl }; println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Hide.{u} { T : Type(u); t : T; q : t === t }
        #|fn bad(h : Hide.{1}) -> Hide.{0} { { T: h.T, t: h.t, q: h.q } }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in bad: type mismatch
      #|  expected: Hide.{0}
      #|  actual:   Hide.{?5}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct L.{u}[A : Type(u)] { T : Type(u); t : T; f : (A) -> T }
        #|fn lq(l : L[Nat], n : Nat) -> l.T { (l.f)(n) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct L.{u}(P : Prop) { T : Type(u); a : T }
        #|enum Triv : Prop { I }
        #|fn no(l : L.{1}(Triv)) -> Type(0) { l.T }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in no: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: a variable is not an error, without the K rule" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|lemma a(x : Bool, h : (raise Ez(1)) === x) -> False { match h { } }
        #|fn b(b : Bool, x : Bool, h : x === (raise Ez(1))) -> Nat { match b { true => 1; false => match Id::sym(h) { } } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The kernel follows the errors and effects of a term (kernel_effects.mbt).
test "safe, attack: errors that leave a `try` or a handler" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|suberror Ew { Ew(E) }
        #|enum E { }
        #|fn f(x : Int) -> E { try { (raise Ez(x) : E) } catch { Ew(e) => e } }
      ),
    ),
    content=(
      #|t.mbtpp:5:22: error: this `try` does not catch every error of type Ez, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|suberror Ew { Ew(E) }
        #|enum E { }
        #|lemma[s : Option[(Int) -> E]] get(p : s === s) -> s === None { match s { Some(f) => match f(1) { }; None => Refl } }
        #|lemma bad() -> Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)) === None { get((Refl : Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)) === Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)))) }
        #|lemma worse() -> False { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:6:35: error: this `try` does not catch every error of type Ez, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|suberror Ew { Ew(E) }
        #|enum E { }
        #|lemma[s : Option[(Int) -> E]] get(p : s === s) -> s === None { match s { Some(f) => match f(1) { }; None => Refl } }
        #|lemma bad() -> Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)) === None { get((Refl : Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)) === Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)))) }
        #|lemma worse() -> False { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:6:35: error: this `try` does not catch every error of type Ez, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|suberror Ew { Ew(E) }
        #|enum E { }
        #|lemma[s : Option[(Int) -> E]] get(p : s === s) -> s === None { match s { Some(f) => match f(1) { }; None => Refl } }
        #|lemma bad() -> Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)) === None { get((Refl : Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)) === Some((x : Int) => (try { (raise Ez(x) : E) } catch { Ew(e) => e } : E)))) }
        #|lemma worse() -> False { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:6:35: error: this `try` does not catch every error of type Ez, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum E { }
        #|suberror Ew { Ew(E) }
        #|suberror Ez { Ez(Int) }
        #|lemma[c : Code[E]] get(p : c === c) -> False { match c.run() { } }
        #|lemma bad() -> False { get((Refl : (code { (try { raise Ez(1) } catch { Ew(e) => e } : E) } : Code[E]) === code { (try { raise Ez(1) } catch { Ew(e) => e } : E) })) }
      ),
    ),
    content=(
      #|t.mbtpp:6:45: error: this `try` does not catch every error of type Ez, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|effect Ask { Get() -> Bool }
        #|fn g() -> Bool!Ask { perform Get() }
        #|fn f() -> Bool { (try { g() } catch { Get() => resume((raise Ez(1) : Bool)) }) }
      ),
    ),
    content=(
      #|t.mbtpp:5:56: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[b : Bool] d(p : b === b) -> O(b) { dis(b) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|effect Ask { Get() -> Bool }
        #|fn g() -> Bool!Ask { perform Get() }
        #|lemma bad() -> False { match d((Refl : (try { g() } catch { Get() => resume((raise Ez(1) : Bool)) }) === (try { g() } catch { Get() => resume((raise Ez(1) : Bool)) }))) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:10:78: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[b : Bool] d(p : b === b) -> O(b) { dis(b) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|effect Ask { Get() -> Bool }
        #|fn g() -> Bool!Ask { perform Get() }
        #|lemma bad() -> False { match d((Refl : (try { g() } catch { Get() => resume((raise Ez(1) : Bool)) }) === (try { g() } catch { Get() => resume((raise Ez(1) : Bool)) }))) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:10:78: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[b : Bool] d(p : b === b) -> O(b) { dis(b) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|effect Ask { Get() -> Bool }
        #|fn g() -> Bool!Ask { perform Get() }
        #|lemma bad() -> False { match d((Refl : (try { g() } catch { Get() => resume((raise Ez(1) : Bool)) }) === (try { g() } catch { Get() => resume((raise Ez(1) : Bool)) }))) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:10:78: error: `raise` outside of a function declared with `raise`
    ),
  )
}

///|
/// The search for closures in a type stopped at another one with the same text.
test "safe, attack: types are compared, not their names" {
  inspect(
    attack(
      "safe",
      (
        #|enum U : Type(1) { MkT[T : Type] }
        #|fn tof(u : U) -> Type { match u { MkT[t] => t } }
        #|enum El(u : U) { In(tof(u)) }
        #|struct S { f : El(MkT[() -> Int]) }
        #|fn call(s : S) -> Int { match s.f { In(g) => g() } }
        #|fn mk() -> S { let mut x = 0; { f: In(() => { x = x + 1; x }) } }
        #|fn main {
        #|  let s = mk()
        #|  let a = call(s)
        #|  let b = call(s)
        #|  match Int::deq(a, b) { Yes(_) => println("same"); No(n) => match n(Refl) { } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:12:70: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?865(s, a, b, n) === ?865(s, a, b, n)
      #|hint: `s`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum U : Type(1) { MkT[T : Type] }
        #|fn tof(u : U) -> Type { match u { MkT[t] => t } }
        #|enum El(u : U) { In(tof(u)) }
        #|struct S { n : El(MkT[Int]); f : El(MkT[() -> Int]) }
        #|fn call(s : S) -> Int { match s.f { In(g) => g() } }
        #|fn mk() -> S { let mut x = 0; { n: In(0), f: In(() => { x = x + 1; x }) } }
        #|fn main {
        #|  let s = mk()
        #|  let a = call(s)
        #|  let b = call(s)
        #|  match Int::deq(a, b) { Yes(_) => println("same"); No(n) => match n(Refl) { } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:12:70: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?866(s, a, b, n) === ?866(s, a, b, n)
      #|hint: `s`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Ty : Type(1) { T[A : Type] : Ty }
        #|fn El(c : Ty) -> Type { match c { T[a] => a } }
        #|struct W(c : Ty) { v : El(c) }
        #|struct Both { a : W(T[Nat]); b : W(T[() -> Nat]) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(_), S(_), _) => 2 } }
        #|fn get(b : Both) -> Nat { (b.b.v)() }
        #|lemma rfl(a : Nat) -> a === a { Refl }
        #|fn main {
        #|  let mut x : Nat = 0
        #|  let b : Both = { a: { v: (0 : Nat) }, b: { v: () => x } }
        #|  let p = get(b)
        #|  x = 1
        #|  let q = get(b)
        #|  println(p)
        #|  println(q)
        #|  println(same(p, q, rfl(p)))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:17:25: error: type mismatch
      #|  expected: p === q
      #|  actual:   p === p
      #|hint: `p`, `q` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Ty : Type(1) { T[A : Type] : Ty }
        #|fn El(c : Ty) -> Type { match c { T[a] => a } }
        #|struct W(c : Ty) { v : El(c) }
        #|struct Both { a : W(T[Nat]); b : W(T[() -> Nat]) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(_), S(_), _) => 2 } }
        #|fn main {
        #|  let mut x : Nat = 0
        #|  let b : Both = { a: { v: (0 : Nat) }, b: { v: () => x } }
        #|  let p = (b.b.v)()
        #|  x = 1
        #|  let q = (b.b.v)()
        #|  println(p)
        #|  println(q)
        #|  println(same(p, q, Refl))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:15:22: error: type mismatch
      #|  expected: p === q
      #|  actual:   ?872(x, p, q) === ?872(x, p, q)
      #|hint: `p`, `q` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe, attack: paths and partial elements are pure" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[b : Bool] d(p : b === b) -> O(b) { dis(b) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|suberror Ew { Ew(Bool) }
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|lemma bad() -> False { match d((Refl : { total(((o) => raise Ez(1) : Partial(i1, Bool))) } === { total(((o) => raise Ez(1) : Partial(i1, Bool))) })) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:10:56: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[b : Bool] d(p : b === b) -> O(b) { dis(b) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|suberror Ew { Ew(Bool) }
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|lemma bad() -> False { match d((Refl : (try { total(((o) => raise Ez(1) : Partial(i1, Bool))) } catch { Ew(b) => b }) === (try { total(((o) => raise Ez(1) : Partial(i1, Bool))) } catch { Ew(b) => b }))) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:10:61: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[b : Bool] d(p : b === b) -> O(b) { dis(b) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|suberror Ew { Ew(Bool) }
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|lemma bad() -> False { match d((Refl : (try { total(((o) => raise Ez(1) : Partial(i1, Bool))) } catch { Ew(b) => b }) === (try { total(((o) => raise Ez(1) : Partial(i1, Bool))) } catch { Ew(b) => b }))) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:10:61: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma[b : Bool] d(p : b === b) -> O(b) { dis(b) }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|fn f() -> Nat raise Ez {
        #|  let p : False = match d((Refl : total(((o) => raise Ez(1) : Partial(i1, Bool))) === total(((o) => raise Ez(1) : Partial(i1, Bool))))) { T(h) => n1(h); F(h) => n2(h) }
        #|  match p { }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:10:49: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum E { }
        #|effect Ask { ctl Get() -> E }
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|fn w() -> Bool { try { let u : Partial(i1, E) = (o) => perform Get(); match total(u) { } } catch { Get() => true } }
        #|fn main { println(w()) }
      ),
    ),
    content=(
      #|t.mbtpp:5:56: error: this performs Ask, which is not handled here and not in the effects of the function (add `!Ask` to its type)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|fn[A : Type] total(u : Partial(i1, A)) -> A { hcomp[A]((_) => u, _) }
        #|enum E { }
        #|fn f() -> Bool { while true { let u : Partial(i1, E) = (o) => break; match total(u) { } }; true }
        #|fn main { println(f()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:63: error: break/continue outside of a loop
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum E { }
        #|fn line(i : I) -> Type { Glue(E, [i = i0 => (Unit, (raise Ez(1) : Equiv(Unit, E)))]) }
        #|lemma bad() -> False { match transp((i) => line(i), i0, ()) { } }
      ),
    ),
    content=(
      #|t.mbtpp:4:53: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum E { }
        #|lemma bad() -> False { match transp((i) => Glue(E, [i = i0 => (Unit, (raise Ez(1) : Equiv(Unit, E)))]), i0, ()) { } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:4:71: error: `raise` outside of a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum E { }
        #|fn h(i : I, g : Glue(E, [i = i0 => (Unit, (raise Ez(1) : Equiv(Unit, E)))])) -> E { unglue(g) }
        #|lemma bad() -> False { match h(i0, ()) { } }
      ),
    ),
    content=(
      #|t.mbtpp:4:44: error: `raise` outside of a function declared with `raise`
    ),
  )
}

///|
test "safe, attack: an implicit argument that raises is not found as a function" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|fn er(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { true } }
        #|lemma o(b : Bool) -> O(er(b)) { dis(er(b)) }
        #|lemma bad() -> False { match o(true) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:8:39: error: this call may raise an error; use it inside `try` or in a function declared with `raise`
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|fn er(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { true } }
        #|lemma o(b : Bool) -> O(er(b)) { dis(_) }
        #|lemma bad() -> False { match o(true) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:8:36: error: type mismatch
      #|  expected: O(er(b))
      #|  actual:   O(?867(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|fn er(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { true } }
        #|lemma o(b : Bool) -> O(er(b)) { dis(_) }
        #|lemma bad() -> False { match o(true) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:8:36: error: type mismatch
      #|  expected: O(er(b))
      #|  actual:   O(?1131(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|suberror Ez { Ez(Int) }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma n1(h : (raise Ez(1) : Bool) === true) -> False { match h { } }
        #|lemma n2(h : (raise Ez(1) : Bool) === false) -> False { match h { } }
        #|fn er(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { true } }
        #|lemma o(b : Bool) -> O(er(b)) { dis(_) }
        #|lemma bad() -> False { match o(true) { T(h) => n1(h); F(h) => n2(h) } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
      ),
    ),
    content=(
      #|t.mbtpp:8:36: error: type mismatch
      #|  expected: O(er(b))
      #|  actual:   O(?927(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn er(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { true } }
        #|enum V : (Bool) -> Type { R(b : Bool) : V(er(b)) }
        #|fn first(x : Bool) -> (V(x)) -> Bool { (v) => x }
        #|fn g(b : Bool) -> (V(er(b))) -> Bool { first(_) }
        #|fn main { println(g(false)(R(false))); println(g(true)(R(true))) }
      ),
    ),
    content=(
      #|t.mbtpp:6:45: error: type mismatch
      #|  expected: (V(er(b))) -> Bool
      #|  actual:   (V(?861(b))) -> Bool
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Int) }
        #|fn er(b : Bool) -> Bool raise Ez { if b { raise Ez(1) } else { true } }
        #|enum O(b : Bool) : Prop { T(b === true); F(b === false) }
        #|lemma dis(b : Bool) -> O(b) { match b { true => T(Refl); false => F(Refl) } }
        #|lemma o(b : Bool) -> O(er(b)) { let q : Bool = _; dis(q) }
      ),
    ),
    content=(
      #|t.mbtpp:6:54: error: type mismatch
      #|  expected: O(er(b))
      #|  actual:   O(?867(b))
      #|hint: an implicit argument is a value, but what it would be here may raise an error or change data
    ),
  )
}

///|
test "safe: what types say of calls" {
  inspect(
    attack(
      "safe",
      (
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Ev(n : Nat, v : Vec[Nat](n)) { MkEv }
        #|trait Sz { sz(Self) -> Nat }
        #|fn[T : Sz] h3(x : T, v : Vec[Nat](x.sz()), e : Ev(x.sz(), v)) -> Nat { 1 }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|fn len(n : Nat, v : Vec[Nat](n)) -> Nat { n }
        #|trait Sz { sz(Self) -> Nat }
        #|lemma[T : Sz] h3(x : T, v : Vec[Nat](x.sz())) -> len(x.sz(), v) === x.sz() { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait Sz { sz(Self) -> Nat }
        #|struct P { n : Nat; m : Nat; p : n === m }
        #|lemma[T : Sz] h3(x : T, h : ({ n: x.sz(), m: x.sz(), p: Refl } : P) === { n: 0, m: 0, p: Refl }) -> 0 === 0 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Ev(n : Nat, v : Vec[Nat](n)) { MkEv }
        #|fn h(f : (Nat) -> Nat, x : Nat, v : Vec[Nat](f(x)), e : Ev(f(x), v)) -> Nat { f(x) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in h: the types of the indices of Ev depend on this one, so it has to be a value, but f(x) may raise an error
      #|hint: give the value a name with `let` before; a function whose type has `!pure` does not raise
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Vec[A] : (Nat) -> Type { Nil : Vec[A](0); Cons[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
        #|enum Ev(n : Nat, v : Vec[Nat](n)) { MkEv }
        #|fn h(f : (Nat) -> Nat!pure, x : Nat, v : Vec[Nat](f(x)), e : Ev(f(x), v)) -> Nat { f(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: instances kept in functions and constructors" {
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn[X : T] g(x : X) -> Int { let a : Nat = ap(T::f, x); let b : Nat = ap(T::f, x); same(a, b, Refl) }
        #|fn main { println(g((0 : Nat))) }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in g: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|struct Ctr { mut v : Nat }
        #|impl G for Ctr with get(c) { let r = c.v; c.v = S(r); r }
        #|fn same(a : Nat, b : Nat, p : a === b) -> Unit {
        #|  match (a, b) {
        #|    (Z, S(_)) => match p { }
        #|    (Z, Z) => println("same")
        #|    (S(_), _) => println("other")
        #|  }
        #|}
        #|fn[T : G] go(c : T) -> Unit {
        #|  let h : (T) -> Nat = G::get
        #|  let a = h(c)
        #|  let b = h(c)
        #|  same(a, b, Refl)
        #|}
        #|fn main { let c : Ctr = { v: 0 }; go(c) }
      ),
    ),
    content=(
      #|t.mbtpp:12:1: error: in go: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|struct Ctr { mut v : Nat }
        #|impl G for Ctr with get(c) { let r = c.v; c.v = S(r); r }
        #|fn same(a : Nat, b : Nat, p : a === b) -> Unit {
        #|  match (a, b) {
        #|    (Z, S(_)) => match p { }
        #|    (Z, Z) => println("same")
        #|    (S(_), _) => println("other")
        #|  }
        #|}
        #|fn[A, B] app(f : (A) -> B, x : A) -> B { f(x) }
        #|fn[T : G] go(c : T) -> Unit {
        #|  let a = app(G::get, c)
        #|  let b = app(G::get, c)
        #|  same(a, b, Refl)
        #|}
        #|fn main { let c : Ctr = { v: 0 }; go(c) }
      ),
    ),
    content=(
      #|t.mbtpp:13:1: error: in go: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Next { Next() -> Nat }
        #|suberror Ez { Ez(Int) }
        #|trait G { get(Self) -> Nat; two(Self) -> Bool = _ }
        #|impl G with two(s) { s.get() == s.get() }
        #|struct St { mut n : Nat }
        #|impl G for St with get(s) { s.n = S(s.n); s.n }
        #|enum Ty { MkT(Type) }
        #|fn El(t : Ty) -> Type { match t { MkT(a) => a } }
        #|struct Bx[A] { v : A }
        #|struct Any { ty : Type; val : ty; op : (ty) -> Nat }
        #|fn chk(a : Nat, b : Nat, p : a === b) -> String { match a { Z => match b { Z => "z"; S(_) => match p { } }; S(x) => match b { S(y) => chk(x, y, Id::cong(k => match k { Z => Z; S(j) => j }, p)); Z => match p { } } } }
        #|fn[T : G] go(c : T) -> String { let l = Cons(c, Nil).map(G::get); let m = Cons(c, Nil).map(G::get); match l { Cons(a, _) => match m { Cons(b, _) => chk(a, b, Refl); _ => "" }; _ => "" } }
        #|fn main { let s : St = { n: 0 }; println(go(s)) }
      ),
    ),
    content=(
      #|t.mbtpp:13:1: error: in go: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : T] g(x : X) -> Int { let a : Nat = exf(Ex::Mk(x)); let b : Nat = exf(Ex::Mk(x)); same(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: in g: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : T] g(x : X) -> Int { let m = Ex::Mk(x); let a : Nat = exf(m); let b : Nat = exf(m); same(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: in g: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn g(m : Ex) -> Int { let a : Nat = exf(m); let b : Nat = exf(m); same(a, b, Refl) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : T] mk() -> (X) -> Nat { T::f }  fn[X : T] g(x : X) -> Int { let a : Nat = ap(mk(), x); let b : Nat = ap(mk(), x); same(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:40: error: in g: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : T] mk() -> (X) -> Nat { T::f }  fn g(x : Nat) -> Int { let a : Nat = ap(mk(), x); let b : Nat = ap(mk(), x); same(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:128: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?882(x, a, b) === ?882(x, a, b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : T] mk(x : X) -> Ex { Mk(x) }  fn g(x : Nat) -> Int { let a : Nat = exf(mk(x)); let b : Nat = exf(mk(x)); same(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:124: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?876(x, a, b) === ?876(x, a, b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : T] mk(x : X) -> Ex { Mk(x) }
        #|fn[X : T] g(x : X) -> Int { let a : Nat = exf(mk(x)); let b : Nat = exf(mk(x)); same(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:10:1: error: in g: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|struct Bx[X] { h : (X) -> Nat }  fn[X : T] g(x : X) -> Int { let b : Bx[X] = { h: T::f }; let a : Nat = ap(b.h, x); let d : Nat = (b.h)(x); same(a, d, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:34: error: in g: type mismatch
      #|  expected: a === d
      #|  actual:   a === a
      #|hint: `a`, `d` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : T] g(x : X) -> Int { let t = (T::f, 1); let a : Nat = ap(t.0, x); let d : Nat = ap(t.0, x); same(a, d, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:1: error: in g: type mismatch
      #|  expected: a === d
      #|  actual:   a === a
      #|hint: `a`, `d` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|trait T { f(Self) -> Nat }
        #|impl T for Nat with f(x) { c[0] = S(c[0]); c[0] }
        #|enum Ex { Mk[A : T](A) }
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(Z), S(Z), _) => 2; (S(S(_)), S(S(_)), _) => 3 } }
        #|fn[A, B] ap(h : (A) -> B, x : A) -> B { h(x) }
        #|fn exf(e : Ex) -> Nat { match e { Mk(x) => T::f(x) } }
        #|fn[X : Eq] g(x : X) -> Int { let l = Cons(x, Nil); let q = l.map(y => y); let r = l.map(y => y); let p : q === r = Refl; 1 }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: the effect variables of a function" {
  inspect(
    attack(
      "safe",
      (
        #|effect Give { ctl Give() -> Ex }
        #|struct Ex { p : False }
        #|fn[A, B, C, e] cmp(f : (A) -> B!e, g : (B) -> C!e) -> (A) -> C!e { x => g(f(x)) }
        #|fn t() -> Option[Ex] {
        #|  try { cmp((_ : Unit) => perform Give(), (e : Ex) => Some(e))(()) } catch { Give() => None }
        #|}
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|lemma l() -> is_some(t()) === true { Refl }
        #|lemma bad() -> False {
        #|  let h = l()
        #|  match t() { Some(e) => e.p; None => match h { } }
        #|}
        #|fn main { println(is_some(t())) }
      ),
    ),
    content=(
      #|t.mbtpp:9:38: error: type mismatch
      #|  expected: is_some(t(())) === true
      #|  actual:   ?875(_) === ?875(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Give { ctl Give() -> Ex }
        #|struct Ex { p : False }
        #|fn[A, B, e] cps(f : (Unit) -> A!e, k : (A) -> B!e) -> B!e { k(f(())) }
        #|fn t() -> Option[Ex] {
        #|  try {
        #|    let h : ((Unit) -> Ex!Give, (Ex) -> Option[Ex]!Give) -> Option[Ex]!Give = cps
        #|    h(_ => perform Give(), e => Some(e))
        #|  } catch { Give() => None }
        #|}
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|lemma l() -> is_some(t()) === true { Refl }
        #|lemma bad() -> False {
        #|  let h = l()
        #|  match t() { Some(e) => e.p; None => match h { } }
        #|}
        #|fn main { println(is_some(t())) }
      ),
    ),
    content=(
      #|t.mbtpp:12:38: error: type mismatch
      #|  expected: is_some(t(())) === true
      #|  actual:   ?872(_) === ?872(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|suberror Er { Er }
        #|enum Void { }
        #|fn[A, e] purify(f : (Unit) -> A!e) -> (Unit) -> A { let h = (u : Unit) => f(u); h }
        #|fn v() -> Void { let g = purify((_ : Unit) => (raise Er : Void)); g(()) }
        #|lemma bad() -> False { match v() { } }
        #|fn main { println("proved") }
      ),
    ),
    content=(
      #|t.mbtpp:4:81: error: type mismatch
      #|  expected: (Unit) -> A
      #|  actual:   (u : Unit) -> A!e
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Give { ctl Give() -> Ex }
        #|struct Ex { p : False }
        #|fn t() -> Option[Ex] {
        #|  try {
        #|    fn lf(_u : Unit) -> Ex!Give { perform Give() }
        #|    let e = lf(())
        #|    Some(e)
        #|  } catch { Give() => None }
        #|}
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|lemma l() -> is_some(t()) === true { Refl }
        #|lemma bad() -> False {
        #|  let h = l()
        #|  match t() { Some(e) => e.p; None => match h { } }
        #|}
        #|fn main { println(is_some(t())) }
      ),
    ),
    content=(
      #|t.mbtpp:12:38: error: type mismatch
      #|  expected: is_some(t(())) === true
      #|  actual:   ?867(_) === ?867(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn same(a : Nat, b : Nat, p : a === b) -> Unit {
        #|  match (a, b) {
        #|    (Z, Z) => println("equal")
        #|    (Z, S(_)) => match p { }
        #|    (S(_), _) => println("other")
        #|  }
        #|}
        #|effect Next { Next() -> Nat }
        #|fn[e] twice(f : (Unit) -> Nat!e) -> Unit!e {
        #|  let h = (u : Unit) => f(u)
        #|  let a = h(())
        #|  let b = h(())
        #|  same(a, b, Refl)
        #|}
        #|fn main {
        #|  let mut n : Nat = 0
        #|  try { twice(_ => perform Next()) } catch { Next() => { let v = n; n = n + 1; resume(v) } }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:14:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?885(e, f, h, a, b) === ?885(e, f, h, a, b)
      #|hint: `h`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe: local functions take the variables that they use" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch(Int) -> Int }
        #|fn t() -> Int {
        #|  try { perform Ch(1) } catch {
        #|    Ch(k0) => { fn lf(n : Nat) -> Int { match n { Z => k0; S(k) => lf(k) } }; resume(lf(3)) }
        #|  }
        #|}
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn chk(a : Nat, b : Nat, _p : a === b) -> Nat { a }
        #|fn t(n : Nat) -> Nat {
        #|  fn lf(x : Nat) -> Nat { match x { Z => 2; S(k) => lf(k) } }
        #|  let a = lf(n)
        #|  let b = lf(n)
        #|  chk(a, b, Refl)
        #|}
        #|fn main { println(t(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn chk(a : Nat, b : Nat, _p : a === b) -> Nat { a }
        #|fn t(n : Nat) -> Nat {
        #|  let mut m = 1; m = 2; fn lf(x : Nat) -> Nat { match x { Z => 2; S(k) => lf(k) } }
        #|  let a = lf(n)
        #|  let b = lf(n)
        #|  chk(a, b, Refl)
        #|}
        #|fn main { println(t(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn chk(a : Nat, b : Nat, _p : a === b) -> Nat { a }
        #|enum V : (Nat) -> Type { N : V(Z); C[m : Nat](Int, V(m)) : V(S(m)) }
        #|fn[T : Show, A] f(n : Nat, x : T, v : V(n), a : A, k : (Int) -> Int) -> String {
        #|  let mut m = 1
        #|  let w = S(n)
        #|  fn[j : Nat] len(v : V(j)) -> Nat { match v { N => 0; C(_, r) => S(len(r)) } }
        #|  fn rep(i : Nat) -> String { match i { Z => x.to_string(); S(j) => x.to_string() + rep(j) } }
        #|  fn ones(i : Nat) { match i { Z => 0; S(j) => 1 + ones(j) } }
        #|  fn app(i : Nat, y : Int) -> Int { match i { Z => y; S(j) => app(j, k(y)) } }
        #|  m = m + 1
        #|  let q : Nat = chk(len(v), len(v), Refl)
        #|  "\{rep(w)} \{q} \{ones(3)} \{app(2, m)}"
        #|}
        #|fn main { println(f(2, 'c', C(1, C(2, N)), "s", x => x * 3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn main {
        #|  let mut m = 1
        #|  fn bad(i : Nat) -> Int { match i { Z => m; S(j) => bad(j) } }
        #|  println(bad(2))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:4:3: error: the recursive local function bad cannot use the mutable variable m
    ),
  )
}

///|
test "safe: the levels of the fields of structs" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct Pointed.{u} {
        #|  carrier : Type(u)
        #|  pt : carrier
        #|}
        #|fn eta(m : Pointed.{0}) -> Path[Pointed.{0}](m, { carrier: m.carrier, pt: m.pt }) { (_) => m }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Pointed.{u} {
        #|  carrier : Type(u)
        #|  pt : carrier
        #|}
        #|fn a(m : Pointed.{0}) -> m.carrier { Pointed::carrier.{0, 0, 0, 0, 0}(m) }
      ),
    ),
    content=(
      #|t.mbtpp:6:70: error: type mismatch
      #|  expected: Pointed::carrier(m)
      #|  actual:   Type
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|enum Has.{u} : Prop { MkHas(A : Type(u), A) }
        #|lemma large() -> Has.{1} { MkHas(Type, Bool) }
        #|struct Box.{u} { h : Has.{u} }
        #|effect Ask { ctl Ask() -> Box }
        #|fn ask() -> Box.{0}!Ask { perform Ask() }
        #|fn box() -> Box.{0} { try { ask() } catch { Ask() => resume({ h: large() }) } }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in box: type mismatch
      #|  expected: Ask.{0}
      #|  actual:   Ask.{?25}
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct S1.{u, v} { A : Type(u); B : (A) -> Type(v); a : A; b : B(a); n : Nat }
        #|struct S2 { A : Type(1); x : A; y : A; p : x === y }
        #|struct S3 { s : S1; t : S1.{2, 0}; e : s.A }
        #|struct S4[X : Type(1)] { f : (X) -> Type; g : (x : X) -> f(x); h : X }
        #|fn f1(s : S1.{0, 1}) -> (s.B)(s.a) { s.b }
        #|fn f2(s : S1) -> s.A { s.a }
        #|fn f3(s : S2) -> s.x === s.y { s.p }
        #|fn f4(s : S3) -> s.s.A { s.e }
        #|fn[X : Type(1)] f5(s : S4[X]) -> (s.f)(s.h) { (s.g)(s.h) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A handler of `Y[Nat]` does not handle `Y[Ex]`, and a `resume` belongs to the arm
/// of its own handler.
test "safe, attack: effects are compared by type" {
  inspect(
    attack(
      "safe",
      (
        #|effect Give { ctl Give() -> Ex }
        #|effect A { ctl A() -> Unit }
        #|struct Ex { p : False }
        #|fn t() -> Nat!Give {
        #|  let e : Ex = try { perform A(); perform Give() } catch {
        #|    A() => {
        #|      let r = () => resume(())
        #|      let g : () -> Ex = () => r()
        #|      match g().p { }
        #|    }
        #|  }
        #|  0
        #|}
        #|fn main { println(try { t() } catch { Give() => 5 }) }
      ),
    ),
    content=(
      #|t.mbtpp:9:33: error: `resume` cannot be called in a function that does not have its effect, or in the arms of another handler in it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Give { ctl Give() -> Ex }
        #|effect A { ctl A() -> Unit }
        #|effect Bb { ctl Bb() -> Ex }
        #|struct Ex { p : False }
        #|fn t() -> Nat!Give {
        #|  let e : Ex = try { perform A(); perform Give() } catch {
        #|    A() => {
        #|      let r = () => resume(())
        #|      let g : () -> Ex = () => try { perform Bb() } catch { Bb() => r() }
        #|      match g().p { }
        #|    }
        #|  }
        #|  0
        #|}
        #|fn main { println(try { t() } catch { Give() => 5 }) }
      ),
    ),
    content=(
      #|t.mbtpp:10:70: error: `resume` cannot be called in a function that does not have its effect, or in the arms of another handler in it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { try { let g = () => perform Stop(3); ap(a => try { g() + perform Stop(a) } catch { Go(k) => 1; Stop(k) => 7 }, 3) } catch { Go(k) => 4; Stop(k) => resume(k * 2) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Y[A] { ctl Y(A) -> Ex }
        #|struct Ex { p : False }
        #|struct B { k : () -> Ex!Y[Nat] }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn g(b : B) -> Ex { (b.k)() }
        #|lemma absurd(b : B) -> False { g(b).p }
      ),
    ),
    content=(
      #|t.mbtpp:6:26: error: this performs Y[Nat], which is not handled here and not in the effects of the function (add `!Y[Nat]` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Y[A] { ctl Y(A) -> Ex }
        #|struct Ex { p : False }
        #|struct B { k : () -> Ex!Y[Nat] }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn g(b : B) -> Ex { try { (b.k)() } catch { Y(e) => { let x : Ex = e; x } } }
        #|lemma absurd(b : B) -> False { g(b).p }
        #|fn t() -> Option[Ex] { try { let b : B = { k: () => perform Y((3 : Nat)) }; Some({ p: absurd(b) }) } catch { Y(_) => None } }
        #|lemma l() -> is_some(t()) === true { Refl }
        #|lemma bad() -> False { let h = l(); match t() { Some(e) => e.p; None => match h { } } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
        #|fn main { println(is_some(t())); println("proved") }
      ),
    ),
    content=(
      #|t.mbtpp:6:21: error: b performs Y where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Y` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Y[A] { ctl Y(A) -> Ex }
        #|struct Ex { p : False }
        #|fn t() -> Nat!Y[Nat] {
        #|  let k : () -> Ex!Y[Nat] = () => perform Y((3 : Nat))
        #|  let g : () -> Ex = () => k()
        #|  match g().p { }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:6:29: error: this performs Y[Nat], which is not handled here and not in the effects of the function (add `!Y[Nat]` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Y[A] { ctl Y(A) -> Ex }
        #|struct Ex { p : False }
        #|fn t() -> Nat!Y[Nat] {
        #|  let k : () -> Ex!Y[Nat] = () => perform Y((3 : Nat))
        #|  let g : () -> Ex = () => try { k() } catch { Y(e) => { let x : Ex = e; x } }
        #|  match g().p { }
        #|}
        #|fn main { println(try { t() } catch { Y(n) => n }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:35: error: this performs Y[Nat], which is not handled here and not in the effects of the function (add `!Y[Nat]` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Y[A] { ctl Y(A) -> Int }
        #|effect Z[A] { Z(A) -> Int }
        #|fn two(x : Int) -> Int!Y[Int] { perform Y(x) + 1 }
        #|fn both() -> Int!Y[Int] {
        #|  // the inner handler is for another type
        #|  try { perform Y(true) + two(3) } catch { Y(b) => if b { resume(10) } else { 0 } }
        #|}
        #|fn up(x : Int) -> Int!Z[Int] { perform Z(x) }
        #|fn main {
        #|  println(try { both() } catch { Y(n) => resume(n * 100) })
        #|  // the `resume` of an outer handler, in the arm of an inner one
        #|  println(try { perform Y(1) + 5 } catch { Y(n) => try { perform Y("a") } catch { Y(_s) => resume(n) + resume(2) } })
        #|  println(try { try { perform Z("x") + up(2) } catch { Z(s) => resume(s.length()) } } catch { Z(n) => resume(n * 7) })
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: code that reads the state of the program" {
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|fn bump() -> Nat { c[0] = S(c[0]); c[0] }
        #|struct Box { p : False }
        #|fn rn(q : Code[Nat]) -> Nat { q.run() }
        #|fn no(y : Nat, z : Nat, p : y === z) -> Option[Box] { match (y, z) { (S(Z), S(S(_))) => Some({ p: match p { } }); _ => None } }
        #|fn main { let h = code { bump() }; let a = rn(h); let b = rn(h); match no(a, b, Refl) { Some(_) => println("a value of Box, which has a proof of False"); None => println("none") } }
      ),
    ),
    content=(
      #|t.mbtpp:7:81: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?870(h, a, b) === ?870(h, a, b)
      #|hint: `h`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|fn bump() -> Nat { c[0] = S(c[0]); c[0] }
        #|struct Box { p : False }
        #|fn rn(q : () -> Nat) -> Nat { q() }
        #|fn no(y : Nat, z : Nat, p : y === z) -> Option[Box] { match (y, z) { (S(Z), S(S(_))) => Some({ p: match p { } }); _ => None } }
        #|fn main { let h = () => bump(); let a = rn(h); let b = rn(h); match no(a, b, Refl) { Some(_) => println("a value of Box, which has a proof of False"); None => println("none") } }
      ),
    ),
    content=(
      #|t.mbtpp:7:78: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?872(h, a, b) === ?872(h, a, b)
      #|hint: `h`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|fn bump() -> Nat { c[0] = S(c[0]); c[0] }
        #|fn same(y : Nat, z : Nat, p : y === z) -> String { match (y, z) { (S(Z), S(Z)) => "equal"; (S(Z), S(S(_))) => match p { }; _ => "other" } }
        #|fn[A] ap(f : () -> A) -> A { f() }
        #|fn[A] tw(f : () -> A) -> (A, A) { (f(), f()) }
        #|effect G { ctl G() -> Nat }
        #|effect F { F() -> Nat }
        #|struct K { k : () -> Nat }
        #|fn main { let h = code { bump() }; let g = () => h.run(); let a = g(); let b = g(); println(same(a, b, Refl)) }
      ),
    ),
    content=(
      #|t.mbtpp:10:104: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?877(h, g, a, b) === ?877(h, g, a, b)
      #|hint: `h`, `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c : Array[Nat] = [0]
        #|fn bump() -> Nat { c[0] = S(c[0]); c[0] }
        #|struct Box { p : False }
        #|fn rn(q : Code[Nat]) -> Nat { q.run() }
        #|fn no(y : Nat, z : Nat, p : y === z) -> Option[Box] { match (y, z) { (S(Z), S(S(_))) => Some({ p: match p { } }); _ => None } }
        #|fn t() -> Option[Box] { let h = code { bump() }; let a = rn(h); let b = rn(h); no(a, b, Refl) }
        #|let v : Option[Box] = t()
        #|fn main { println(match v { Some(_) => "Some"; None => "None" }) }
      ),
    ),
    content=(
      #|t.mbtpp:7:89: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?870(_, h, a, b) === ?870(_, h, a, b)
      #|hint: `h`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn rn(q : Code[Nat]) -> Nat { q.run() }
        #|lemma l1() -> rn(code { 3 }) === 3 { Refl }
        #|fn pw(n : Nat, x : Code[Nat]) -> Code[Nat] { match n { Z => code { 1 }; S(m) => code { ${x} * ${pw(m, x)} } } }
        #|fn cube(x : Nat) -> Nat { ${pw(3, code { x })} }
        #|lemma l2() -> cube(2) === 8 { Refl }
        #|lemma l3(x : Nat) -> cube(x) === x * (x * (x * 1)) { Refl }
        #|fn main { println(rn(code { 3 })); println(cube(3)); let c : Code[Nat] = code { 4 }; println(rn(c)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: with cubical, paths and proofs are values that run" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn q(b : Bool) -> Circle::Base === Circle::Base { match b { true => Refl; false => Path::to_id(Circle::Loop) } }
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|fn cast(p : Circle::Base === Circle::Base, x : Bool) -> Bool { Id::subst(p, cov, x) }
        #|struct Bx { mut val : Bool }
        #|fn main { let r : Bx = { val: true }; let p = () => q(r.val); let a = cast(p(), true); r.val = false; let b = cast(p(), true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:138: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1165(p, a, b) === ?1165(p, a, b)
      #|hint: `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn q(b : Bool) -> Circle::Base === Circle::Base { match b { true => Refl; false => Path::to_id(Circle::Loop) } }
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|fn cast(p : Circle::Base === Circle::Base, x : Bool) -> Bool { Id::subst(p, cov, x) }
        #|struct Bx { mut val : Bool }
        #|fn main { let r : Bx = { val: true }; let p = () => r.val; let a = cast(q(p()), true); r.val = false; let b = cast(q(p()), true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:9:141: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1165(p, a, b) === ?1165(p, a, b)
      #|hint: `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn q(b : Bool) -> Circle::Base === Circle::Base { match b { true => Refl; false => Path::to_id(Circle::Loop) } }
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|fn cast(p : Circle::Base === Circle::Base, x : Bool) -> Bool { Id::subst(p, cov, x) }
        #|struct Bx { mut val : Bool }
        #|trait Pr { pr(Self) -> Bool }
        #|impl Pr for Bx with pr(s) { s.val }
        #|fn main { let r : Bx = { val: true }; let a = cast(q(r.pr()), true); r.val = false; let b = cast(q(r.pr()), true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:11:126: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1167(a, b) === ?1167(a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn main { let r : Bx = { val: true }; let p = mk(() => r.val); let a = transport(p, true); r.val = false; let b = transport(p, true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:7:145: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1160(p, a, b) === ?1160(p, a, b)
      #|hint: `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|fn mk(g : () -> Bool) -> (Unit) -> Bool { (_) => g() }
        #|fn main { let r : Bx = { val: true }; let p = mk(() => r.val); let a = p(()); r.val = false; let b = p(()); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:7:119: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1156(p, a, b) === ?1156(p, a, b)
      #|hint: `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { let b = g(); (i) => flip(b)(i) }
        #|fn main { let r : Bx = { val: true }; let p = mk(() => r.val); let a = transport(p, true); r.val = false; let b = transport(p, true); chk(a, b, Refl); println("same") }
      ),
    ),
    content=(
      #|t.mbtpp:7:145: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1160(p, a, b) === ?1160(p, a, b)
      #|hint: `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|fn main { let r : Bx = { val: true }; let p = mc(() => r.val); let a = transp((i) => cov(p(i)), i0, true); r.val = false; let b = transp((i) => cov(p(i)), i0, true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:13:177: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1163(p, a, b) === ?1163(p, a, b)
      #|hint: `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|fn main { let r : Bx = { val: true }; let p = mt(() => r.val); let a = transport(p(()), true); r.val = false; let b = transport(p(()), true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:13:153: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1167(p, a, b) === ?1167(p, a, b)
      #|hint: `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|fn main { let r : Bx = { val: true }; let g = () => r.val; let a = transp((i) => flip(g())(i), i0, true); r.val = false; let b = transp((i) => flip(g())(i), i0, true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:13:179: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1165(g, a, b) === ?1165(g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|fn main { let r : Bx = { val: true }; let v = r.val; let p = mk(() => v); let a = transport(p, true); r.val = false; let b = transport(p, true); chk(a, b, Refl); println("fine") }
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
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|struct St { x : Int; p : Path[Type](Bool, Bool) }
        #|fn sz(t : Type) -> Bool { true }
        #|fn main { let r : Bx = { val: true }; let g = () => r.val; let p : Path(Circle::Base, Circle::Base) = (j) => hcomp((i) => [j = i0 => Circle::Base, j = i1 => lp(g())(i)], Circle::Base); let a = transp((i) => cov(p(i)), i0, true); r.val = false; let b = transp((i) => cov(p(i)), i0, true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:15:299: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1166(g, p, a, b) === ?1166(g, p, a, b)
      #|hint: `g`, `p`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|struct St { x : Int; p : Path[Type](Bool, Bool) }
        #|fn sz(t : Type) -> Bool { true }
        #|fn main { let r : Bx = { val: true }; let g = () => r.val; let c : (I) -> Circle = (j) => hcomp((i) => [j = i0 => Circle::Base, j = i1 => lp(g())(i)], Circle::Base); let a = transp((i) => cov(c(i)), i0, true); r.val = false; let b = transp((i) => cov(c(i)), i0, true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:15:280: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1165(g, a, b) === ?1165(g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|struct St { x : Int; p : Path[Type](Bool, Bool) }
        #|fn sz(t : Type) -> Bool { true }
        #|fn main { let r : Bx = { val: true }; let g = () => r.val; let c : Path[Type](Bool, Bool) = (j) => hcomp((i) => [j = i0 => Bool, j = i1 => flip(g())(i)], Bool); let a = transport(c, true); r.val = false; let b = transport(c, true); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:15:243: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1169(g, c, a, b) === ?1169(g, c, a, b)
      #|hint: `g`, `c`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn chk(a : Bool, b : Bool, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } }
        #|struct Bx { mut val : Bool }
        #|fn flip(b : Bool) -> Path[Type](Bool, Bool) { match b { true => Path::refl; false => Equiv::ua(ne) } }
        #|enum Circle { Base; Loop : Path(Circle::Base, Circle::Base) }
        #|fn cov(c : Circle) -> Type { match c { Base => Bool; Loop(i) => Equiv::ua(ne)(i) } }
        #|fn lp(b : Bool) -> Path(Circle::Base, Circle::Base) { match b { true => Path::refl; false => Circle::Loop } }
        #|fn mk(g : () -> Bool) -> Path[Type](Bool, Bool) { (i) => flip(g())(i) }
        #|fn mc(g : () -> Bool) -> Path(Circle::Base, Circle::Base) { (i) => lp(g())(i) }
        #|fn mt(g : () -> Bool) -> (Unit) -> Path[Type](Bool, Bool) { (_) => flip(g()) }
        #|struct T2 { t : Type; }
        #|struct Ln { f : (I) -> Type; to : (Bool) -> f(i0); from : (f(i1)) -> Bool }
        #|fn mf(g : () -> Bool) -> Ln { { f: (i) => flip(g())(i), to: (b) => b, from: (b) => b } }
        #|fn tr(l : Ln) -> Bool { (l.from)(transp((i) => (l.f)(i), i0, (l.to)(true))) }
        #|fn me(g : () -> Bool) -> (Circle) -> Type { (c) => match c { Base => Bool; Loop(i) => flip(g())(i) } }
        #|fn go(fa : (Circle) -> Type, to : (Bool) -> fa(Circle::Base), fr : (fa(Circle::Base)) -> Bool) -> Bool { fr(Id::subst(Path::to_id(Circle::Loop), fa, to(true))) }
        #|struct Fm { fa : (Circle) -> Type; to : (Bool) -> fa(Circle::Base); fr : (fa(Circle::Base)) -> Bool }
        #|fn mm(g : () -> Bool) -> Fm { { fa: me(g), to: (b) => b, fr: (b) => b } }
        #|struct Fs { fs : (Circle) -> Type }
        #|fn ms(g : () -> Bool) -> Fs { { fs: me(g) } }
        #|fn gs(s : Fs, to : (Bool) -> (s.fs)(Circle::Base), fr : ((s.fs)(Circle::Base)) -> Bool) -> Bool { go(s.fs, to, fr) }
        #|fn main { let r : Bx = { val: true }; let g = () => r.val; let a = gs(ms(g), b => b, b => b); r.val = false; let b = gs(ms(g), b => b, b => b); chk(a, b, Refl) }
      ),
    ),
    content=(
      #|t.mbtpp:23:155: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?1171(g, a, b) === ?1171(g, a, b)
      #|hint: `g`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe, attack: operations in a match on a type with indices" {
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|enum V : (Nat) -> Type { VZ : V(0) }
        #|fn f(v : V(0)) -> Nat!T { match v { VZ => { let _z = perform Get(0); 5 } } }
        #|fn g(v : V(0)) -> Nat { let mut n : Nat = 7; let _v = try { f(v) } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g(V::VZ) === 7 { Refl }
        #|fn main { println("\{g(V::VZ)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:31: error: type mismatch
      #|  expected: g(VZ) === 7
      #|  actual:   ?1127(_) === ?1127(_)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn f(v : Bool) -> Nat!T { match v { true => { let _z = perform Get(0); 5 }; false => 5 } }
        #|fn g(v : Bool) -> Nat { let mut n : Nat = 7; let _v = try { f(v) } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g(true) === 7 { Refl }
        #|fn main { println("\{g(true)}") }
      ),
    ),
    content=(
      #|t.mbtpp:5:30: error: type mismatch
      #|  expected: g(true) === 7
      #|  actual:   ?1127(_) === ?1127(_)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn f(v : Bool) -> Nat!T { match v { true => { let _z = perform Get(0); 5 }; false => 5 } }
        #|fn g(v : Bool) -> Nat { let mut n : Nat = 7; let _v = try { f(v) } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g(true) === 0 { Refl }
        #|fn main { println("\{g(true)}") }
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
        #|effect T { Get(Nat) -> Nat }
        #|enum V : (Nat) -> Type { VZ : V(0) }
        #|fn f(v : V(0)) -> Nat!T { match v { VZ => { let _z = perform Get(0); 5 } } }
        #|fn g(v : V(0)) -> Nat { let mut n : Nat = 7; let _v = try { f(v) } catch { Get(k) => { n = k; resume(0) } }; n }
        #|fn use_(n : Nat, p : n === 7) -> Bool { match (n, p) { (S(_), _) => true } }
        #|fn main { println("\{use_(g(V::VZ), Refl)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:37: error: type mismatch
      #|  expected: g(VZ) === 7
      #|  actual:   ?1129 === ?1129
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|enum Itv { L; R; Sg : Path(Itv::L, Itv::R) }
        #|fn f(c : Itv) -> Nat!T { match c { L => { let _z = perform Get(0); 5 }; R => { let _z = perform Get(1); 5 }; Sg(_) => 5 } }
        #|fn g(c : Itv) -> Nat { let mut n : Nat = 7; let _v = try { f(c) } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g(Itv::L) === g(Itv::R) { Path::to_id((i) => g(Itv::Sg(i))) }
        #|fn main { println("\{g(Itv::L)} \{g(Itv::R)}") }
      ),
    ),
    content=(
      #|t.mbtpp:4:26: error: a match on a type with path constructors must be pure: without errors, effects or mutable variables
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|enum Itv { L; R; Sg : Path(Itv::L, Itv::R) }
        #|fn f(c : Itv) -> Nat!T { match c { L => { let z = perform Get(0); z }; R => { let z = perform Get(1); z }; Sg(_) => 5 } }
      ),
    ),
    content=(
      #|t.mbtpp:4:26: error: a match on a type with path constructors must be pure: without errors, effects or mutable variables
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect E { ctl Op(Nat) -> Nat }
        #|enum V : (Nat) -> Type { VZ : V(0) }
        #|fn f(v : V(0)) -> Nat!E { match v { VZ => { let _z = perform Op(3); 5 } } }
        #|fn g(v : V(0)) -> Nat { try { f(v) } catch { Op(k) => k } }
        #|fn main { println("\{g(V::VZ)}") }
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
        #|effect E { ctl Op(Nat) -> Nat }
        #|fn f(p : true === true) -> Nat!E { match p { Refl => perform Op(3) + 1 } }
        #|fn g() -> Nat { try { f(Refl) } catch { Op(k) => resume(k) } }
        #|fn main { println("\{g()}") }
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
        #|enum Itv { L; R; Sg : Path(Itv::L, Itv::R) }
        #|fn h(a : Array[Nat], n : Nat) -> Nat { a[0] = n; 0 }
        #|fn g(c : Itv) -> Nat { let r : Array[Nat] = [7]; let _v = match c { L => { let _u = h(r, 0); 5 }; R => { let _u = h(r, 1); 5 }; Sg(_) => 5 }; r[0] }
        #|lemma gen(g : (Itv) -> Nat) -> g(Itv::L) === g(Itv::R) { Path::to_id((i) => g(Itv::Sg(i))) }
        #|lemma q() -> g(Itv::L) === g(Itv::R) { gen(g) }
        #|fn main { println("\{g(Itv::L)} \{g(Itv::R)}") }
      ),
    ),
    content=(
      #|t.mbtpp:4:59: error: a match on a type with path constructors must be pure: without errors, effects or mutable variables
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|enum V : (Nat) -> Type { VZ : V(0) }
        #|effect E { ctl Op(Nat) -> Nat }
        #|fn f(v : V(0)) -> Nat!E { match v { VZ if perform Op(1) == 1 => 3; VZ => 4 } }
        #|fn main { println("\{try { f(V::VZ) } catch { Op(x) => { resume(x) + resume(0) } }}") }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: a guard cannot perform `ctl` operations
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect E { ctl Op(Nat) -> Nat; ctl Amb() -> Bool }
        #|effect T { Get(Nat) -> Nat }
        #|enum V[A] : (Nat) -> Type { Nil : V[A](0); Cons[n : Nat](A, V[A](n)) : V[A](S(n)) }
        #|fn[n : Nat] sum(v : V[Nat](n)) -> Nat!E { match v { Nil => perform Op(0); Cons(x, xs) => { let y = perform Op(x); y + sum(xs) } } }
        #|fn[n : Nat] hd(v : V[Nat](S(n))) -> Nat!E { let mut k : Nat = 0; match v { Cons(x, _) => { k = k + 1; if perform Amb() { k = k + 5; k } else { k * 100 } } } }
        #|fn[n : Nat] early(v : V[Nat](n)) -> Nat!E { for i = 0; i < 3; i = i + 1 { match v { Nil => (); Cons(x, _) => { let z = perform Op(x + 1); if z == 3 { return 50 }; if i == 1 { break } } } }; 7 }
        #|fn f(v : V[Nat](0)) -> Nat!T { match v { Nil => { let _z = perform Get(4); 5 } } }
        #|fn g(v : V[Nat](0)) -> Nat { let mut n : Nat = 7; let _v = try { f(v) } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g(V::Nil) === 4 { Refl }
        #|fn all(v : V[Nat](2)) -> Nat { try { sum(v) } catch { Op(k) => resume(k + 1); Amb() => resume(true) } }
        #|lemma q2() -> all(V::Cons(1, V::Cons(2, V::Nil))) === 6 { Refl }
        #|fn main {
        #|  let v : V[Nat](2) = V::Cons(1, V::Cons(2, V::Nil))
        #|  println(all(v))
        #|  println(try { hd(v) } catch { Op(k) => resume(k); Amb() => resume(true) * 1000 + resume(false) })
        #|  println(try { early(v) } catch { Op(k) => resume(k); Amb() => 0 })
        #|  println(try { early(v) } catch { Op(k) => resume(k + 1); Amb() => 0 })
        #|  println(g(V::Nil))
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: calls that write data are not dropped" {
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn g1(r : Bx) -> Nat { let _u = h(r, 1); r.val }
        #|fn g2(r : Bx) -> Nat { r.val }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?868(_) === ?868(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn g1(r : Bx) -> Nat { r.val = 1; r.val }
        #|fn g2(r : Bx) -> Nat { r.val }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?869(_) === ?869(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn k(n : Nat) -> Nat { 5 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { let _u = (h(r, 1), 2); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?868(_) === ?868(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn k(n : Nat) -> Nat { 5 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { ignore(h(r, 1)); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?867(_) === ?867(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn k(n : Nat) -> Nat { 5 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { match h(r, 1) { _ => 5 } }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?866(_) === ?866(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn k(n : Nat) -> Nat { 5 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { k(h(r, 1)) }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?866(_) === ?866(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn k(n : Nat) -> Nat { 5 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { let f = (x : Nat) => h(r, x); let _u = f(1); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?868(_) === ?868(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn k(n : Nat) -> Nat { 5 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { let f = (x : Nat) => h(r, x); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn k(n : Nat) -> Nat { 5 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { let _u = println("a"); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A closure uses the handler of the place where it was made.
test "safe, attack: effects of closures that pass a handler" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { try { let f : (Int) -> Int!Ch = a => try { perform Stop(a) } catch { Go(k) => 1 }; ap(f, 3) } catch { Go(k) => 4; Stop(k) => resume(k * 2) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { try { ap(a => try { perform Stop(a) } catch { Go(k) => 1 }, 3) } catch { Go(k) => 4; Stop(k) => resume(k * 2) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { try { ap(a => try { perform Stop(a) } catch { Go(k) => 1 }, 3) } catch { Go(k) => 4; Stop(k) => resume(k * 2) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|effect T { Get(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn two(x : Int) -> Int!Ch { perform Go(x) + perform Stop(x) }
        #|// (a closure of the inner `try` in another `try` of the same effect)
        #|fn inner() -> Int { try { let a = perform Go(1); a + try { let g = (x : Int) => perform Go(x); g(2) + ap(g, 3) + two(5) } catch { Go(k) => resume(k); Stop(k) => resume(k * 10) } } catch { Go(k) => resume(k * 100); Stop(_) => 0 } }
        #|fn pure_use(f : (Int) -> Int) -> Int { f(1) + f(2) }
        #|fn local() -> Int { pure_use(a => try { perform Go(a) + 1 } catch { Go(k) => resume(k + 1); Stop(k) => k }) }
        #|fn tail() -> Int { let mut n = 0; let r = try { let g = (x : Int) => perform Get(x); ap(a => try { g(a) + perform Get(a) } catch { Get(k) => resume(k) }, 3) } catch { Get(k) => { n = n + k; resume(k * 2) } }; r * 10 + n }
        #|fn main { println(inner()); println(local()); println(tail()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: jumps out of a `resume` in a closure" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Option[Ex] {
        #|  let e : Ex = try { perform Ch(); return None } catch { Ch() => resume(()) }
        #|  Some(e)
        #|}
        #|lemma l() -> is_some(t()) === true { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:9:38: error: type mismatch
      #|  expected: is_some(t(())) === true
      #|  actual:   ?866(_) === ?866(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Option[Ex] {
        #|  let e : Ex = try { perform Ch(); return None } catch { Ch() => { let r = () => resume(()); r() } }
        #|  Some(e)
        #|}
        #|lemma l() -> is_some(t()) === true { Refl }
        #|lemma bad() -> False { let h = l(); match t() { Some(e) => e.p; None => match h { } } }
        #|lemma worse() -> 0 === 1 { match bad() { } }
        #|fn main { println(is_some(t())); println("proved") }
      ),
    ),
    content=(
      #|t.mbtpp:9:38: error: type mismatch
      #|  expected: is_some(t(())) === true
      #|  actual:   ?869(_) === ?869(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int {
        #|  let e : Ex = try { perform Ch(); return 5 } catch { Ch() => { let r = () => resume(()); r() } }
        #|  match e.p { }
        #|}
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int { let e = try { perform Ch(); return 5 } catch { Ch() => { let r = () => resume(()); r() + 100 } }; e + 1000 }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int { let e = try { perform Ch(); return 5 } catch { Ch() => { resume(()) + 100 } }; e + 1000 }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn[A, B, e] ap(f : (A) -> B!e, x : A) -> B!e { f(x) }
        #|fn t() -> Option[Ex] {
        #|  let e : Ex = try { perform Ch(); return None } catch { Ch() => ap(_ => resume(()), ()) }
        #|  Some(e)
        #|}
        #|lemma l() -> is_some(t()) === true { Refl }
        #|fn main { println(is_some(t())) }
      ),
    ),
    content=(
      #|t.mbtpp:10:38: error: type mismatch
      #|  expected: is_some(t(())) === true
      #|  actual:   ?873(_) === ?873(_)
    ),
  )
}

///|
test "safe: the effects of a declaration are its own" {
  inspect(
    attack(
      "safe",
      (
        #|lemma l() -> (1 : Nat) === 1 { println("hi"); Refl }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs
      #|hint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|let c = { println("hi"); (3 : Nat) }
        #|lemma l() -> (1 : Nat) === 1 { let x = c; Refl }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|lemma l() -> (1 : Nat) === 1 { let x = c; Refl }
        #|let c = { println("hi"); (3 : Nat) }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: an instance that a trait object has already" {
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|impl G for Nat with get(x) { x }
        #|impl G for Nat with get(x) { 1 }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: duplicate impl of G::get for Nat
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|impl G for Nat with get(x) { x }
        #|impl G for &G with get(x) { 1 }
        #|fn[X : G] f(x : X) -> Nat { x.get() }
        #|fn main { let x : &G = (0 : Nat); println(x.get()); println(f(x)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: duplicate impl of G for &G: a trait object has the methods of its trait
    ),
  )
}

///|
test "safe: closures that share their environments" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch() -> Int }
        #|fn t() -> Int {
        #|  let f0 = (x : Int) => x + 1
        #|  let f1 = (x : Int) => f0(x) + 1
        #|  let f2 = (x : Int) => f1(x) + 1
        #|  let f3 = (x : Int) => f2(x) + 1
        #|  let f4 = (x : Int) => f3(x) + 1
        #|  let f5 = (x : Int) => f4(x) + 1
        #|  let f6 = (x : Int) => f5(x) + 1
        #|  let f7 = (x : Int) => f6(x) + 1
        #|  let f8 = (x : Int) => f7(x) + 1
        #|  let f9 = (x : Int) => f8(x) + 1
        #|  let f10 = (x : Int) => f9(x) + 1
        #|  let f11 = (x : Int) => f10(x) + 1
        #|  let f12 = (x : Int) => f11(x) + 1
        #|  let f13 = (x : Int) => f12(x) + 1
        #|  let f14 = (x : Int) => f13(x) + 1
        #|  let f15 = (x : Int) => f14(x) + 1
        #|  let f16 = (x : Int) => f15(x) + 1
        #|  let f17 = (x : Int) => f16(x) + 1
        #|  let f18 = (x : Int) => f17(x) + 1
        #|  let f19 = (x : Int) => f18(x) + 1
        #|  let f20 = (x : Int) => f19(x) + 1
        #|  try {
        #|    let mut m = 0
        #|    for i in 0..<2 { m = m + perform Ch() + f20(1) }
        #|    m
        #|  } catch { Ch() => resume(1) }
        #|}
        #|lemma l() -> t() === 46 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: a function with statements is unfolded where it cannot run" {
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Nat) -> Nat { match n { Z => 0; S(k) => { let _ = ignore(k); f(k) } } }
        #|lemma step(k : Nat) -> f(S(k)) === f(k) { Refl }
        #|fn main { println(f(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Nat) -> Nat { match n { Z => 0; S(k) => { let _ = ignore(k); S(f(k)) } } }
        #|lemma step(k : Nat) -> f(S(k)) === f(k) { Refl }
        #|fn main { println(f(3)) }
      ),
    ),
    content=(
      #|t.mbtpp:3:43: error: type mismatch
      #|  expected: f(S(k)) === f(k)
      #|  actual:   ?863(k) === ?863(k)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn f(n : Nat) -> Nat { match n { Z => 0; S(k) => { ignore(k); f(k) } } }
        #|lemma step(k : Nat) -> f(S(k)) === f(k) { Refl }
        #|fn main { println(f(3)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Log { Log(String) -> Unit }
        #|fn sum(l : List[Nat]) -> Nat!Log { match l { Nil => 0; Cons(a, r) => { let _ = perform Log("x"); a + sum(r) } } }
        #|fn quiet(l : List[Nat]) -> Nat { try { sum(l) } catch { Log(_) => resume() } }
        #|fn spec(l : List[Nat]) -> Nat { match l { Nil => 0; Cons(a, r) => a + spec(r) } }
        #|lemma same(l : List[Nat]) -> quiet(l) === spec(l) { match l { Nil => Refl; Cons(a, r) => Id::cong(x => a + x, same(r)) } }
        #|fn main { println(quiet(Cons(3, Cons(4, Nil)))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Log { Log(String) -> Unit }
        #|fn sum(l : List[Nat]) -> Nat!Log { match l { Nil => 0; Cons(a, r) => { perform Log("x"); a + sum(r) } } }
        #|fn quiet(l : List[Nat]) -> Nat { try { sum(l) } catch { Log(_) => resume() } }
        #|fn spec(l : List[Nat]) -> Nat { match l { Nil => 0; Cons(a, r) => a + spec(r) } }
        #|lemma same(l : List[Nat]) -> quiet(l) === spec(l) { match l { Nil => Refl; Cons(a, r) => Id::cong(x => a + x, same(r)) } }
        #|fn main { println(quiet(Cons(3, Cons(4, Nil)))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The arms are outside of the `try`, but bound under its capability.
test "safe: a handler in the arm of another one" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { ap((a : Int) => a, try { 3 } catch { Ch(k) => try { let h : (Int) -> Int!Ch = (a : Int) => a; h(1) } catch { Ch(k) => 1 } }) }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { ap((a : Int) => a, try { 3 } catch { Ch(k) => try { perform Ch(2) } catch { Ch(k2) => resume(1) } }) }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { let g = (a : Int) => try { 3 } catch { Ch(k) => try { let h : (Int) -> Int!Ch = (a : Int) => a; h(1) } catch { Ch(k) => 1 } }; g(1) }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The handler of an operation may count its calls, or keep what it is given.
test "safe, attack: calls with operations are not dropped, merged or moved" {
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn at(f : ((Nat) -> Nat!T) -> Nat!T) -> Nat { let mut k : Nat = 0; let _r = try { f((x : Nat) => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let f1 : ((Nat) -> Nat!T) -> Nat!T = h => { let _u = h(5); 3 }
        #|let f0 : ((Nat) -> Nat!T) -> Nat!T = _ => 4
        #|lemma eq() -> f1 === f0 { Refl }
        #|lemma p1() -> at(f1) === 5 { Refl }
        #|lemma p0() -> at(f0) === 0 { Refl }
        #|lemma no(f : ((Nat) -> Nat!T) -> Nat!T, g : ((Nat) -> Nat!T) -> Nat!T, e : f === g, p : at(f) === 5, q : at(g) === 0) -> False { match e { Refl => no2(at(f), p, q) } }
        #|lemma no2(n : Nat, p : n === 5, q : n === 0) -> False { match p { Refl => match q { } } }
        #|lemma bad() -> False { no(f1, f0, eq(), p1(), p0()) }
        #|fn main { println("\{at(f1)} \{at(f0)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?862(_) === ?862(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn at(f : ((Nat) -> Nat!T) -> Nat!T) -> Nat { let mut k : Nat = 0; let _r = try { f((x : Nat) => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let f1 : ((Nat) -> Nat!T) -> Nat!T = h => { let _u = h(5); 3 }
        #|let f0 : ((Nat) -> Nat!T) -> Nat!T = _ => 3
        #|lemma eq() -> f1 === f0 { Refl }
        #|lemma p1() -> at(f1) === 5 { Refl }
        #|lemma p0() -> at(f0) === 0 { Refl }
        #|lemma no(f : ((Nat) -> Nat!T) -> Nat!T, g : ((Nat) -> Nat!T) -> Nat!T, e : f === g, p : at(f) === 5, q : at(g) === 0) -> False { match e { Refl => no2(at(f), p, q) } }
        #|lemma no2(n : Nat, p : n === 5, q : n === 0) -> False { match p { Refl => match q { } } }
        #|lemma bad() -> False { no(f1, f0, eq(), p1(), p0()) }
        #|fn main { println("\{at(f1)} \{at(f0)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?862(_) === ?862(_)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn at(f : ((Nat) -> Nat!T) -> Nat!T) -> Nat { let mut k : Nat = 0; let _r = try { f((x : Nat) => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let f1 : ((Nat) -> Nat!T) -> Nat!T = h => { let _u = h(5); 3 }
        #|let f0 : ((Nat) -> Nat!T) -> Nat!T = _ => 3
        #|lemma eq() -> f1 === f0 { Refl }
        #|lemma p1() -> at(f1) === 5 { Refl }
        #|lemma p0() -> at(f0) === 0 { Refl }
        #|lemma no(f : ((Nat) -> Nat!T) -> Nat!T, g : ((Nat) -> Nat!T) -> Nat!T, e : f === g, p : at(f) === 5, q : at(g) === 0) -> False { match e { Refl => no2(at(f), p, q) } }
        #|lemma no2(n : Nat, p : n === 5, q : n === 0) -> False { match p { Refl => match q { } } }
        #|lemma bad() -> False { no(f1, f0, eq(), p1(), p0()) }
        #|fn main { println("\{at(f1)} \{at(f0)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?1126(_) === ?1126(_)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn at(f : ((Nat) -> Nat!T) -> Nat!T) -> Nat { let mut k : Nat = 0; let _r = try { f((x : Nat) => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let f1 : ((Nat) -> Nat!T) -> Nat!T = h => { let _u = h(5); 3 }
        #|let f0 : ((Nat) -> Nat!T) -> Nat!T = _ => 3
        #|lemma eq() -> f1 === f0 { Refl }
        #|lemma p1() -> at(f1) === 5 { Refl }
        #|lemma p0() -> at(f0) === 0 { Refl }
        #|lemma no(f : ((Nat) -> Nat!T) -> Nat!T, g : ((Nat) -> Nat!T) -> Nat!T, e : f === g, p : at(f) === 5, q : at(g) === 0) -> False { match e { Refl => no2(at(f), p, q) } }
        #|lemma no2(n : Nat, p : n === 5, q : n === 0) -> False { match p { Refl => match q { } } }
        #|lemma bad() -> False { no(f1, f0, eq(), p1(), p0()) }
        #|fn main { println("\{at(f1)} \{at(f0)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?922(_) === ?922(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn at(f : ((Nat) -> Nat!T) -> Nat!T) -> Nat { let mut k : Nat = 0; try { f((x : Nat) => perform Get(x)) } catch { Get(x) => { k = k + 1; resume(k) } } }
        #|let f1 : ((Nat) -> Nat!T) -> Nat!T = h => { let a = h(5); let b = h(5); b }
        #|let f0 : ((Nat) -> Nat!T) -> Nat!T = h => { let a = h(5); a }
        #|lemma eq() -> f1 === f0 { Refl }
        #|lemma p1() -> at(f1) === 2 { Refl }
        #|lemma p0() -> at(f0) === 1 { Refl }
        #|lemma no(f : ((Nat) -> Nat!T) -> Nat!T, g : ((Nat) -> Nat!T) -> Nat!T, e : f === g, p : at(f) === 2, q : at(g) === 1) -> False { match e { Refl => no2(at(f), p, q) } }
        #|lemma no2(n : Nat, p : n === 2, q : n === 1) -> False { match p { Refl => match q { } } }
        #|lemma bad() -> False { no(f1, f0, eq(), p1(), p0()) }
        #|fn main { println("\{at(f1)} \{at(f0)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?862(_) === ?862(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn sub(a : Nat, b : Nat) -> Nat { match (a, b) { (S(a), S(b)) => sub(a, b); (a, _) => a } }
        #|let f1 : ((Nat) -> Nat!T) -> Nat!T = h => { let a = h(5); let b = h(6); sub(a, b) }
        #|let f0 : ((Nat) -> Nat!T) -> Nat!T = h => { let b = h(6); let a = h(5); sub(a, b) }
        #|lemma eq() -> f1 === f0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?862(_) === ?862(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Log { Log(Nat) -> Unit }
        #|fn at(f : ((Nat) -> Unit!Log) -> Nat!Log) -> Nat { let mut k : Nat = 0; let _r = try { f((x : Nat) => perform Log(x)) } catch { Log(x) => { k = x; resume(()) } }; k }
        #|let f1 : ((Nat) -> Unit!Log) -> Nat!Log = h => { h(5); 3 }
        #|let f0 : ((Nat) -> Unit!Log) -> Nat!Log = _ => 3
        #|lemma eq() -> f1 === f0 { Refl }
        #|fn main { println("\{at(f1)} \{at(f0)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?862(_) === ?862(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|let f1 : ((Nat) -> Nat!T) -> Nat!T = h => match h(5) { _ => 3 }
        #|let f0 : ((Nat) -> Nat!T) -> Nat!T = _ => 3
        #|lemma eq() -> f1 === f0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:5:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?862(_) === ?862(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|// a handler that counts, as an argument
        #|effect T { Get(Nat) -> Nat }
        #|fn[e] ap(f : (Nat) -> Nat!e) -> Nat!e { let _ = f(1); 3 }
        #|fn cnt() -> Nat { let mut n : Nat = 0; let _ = try { ap(x => perform Get(x)) } catch { Get(x) => { n = n + 1; resume(x) } }; n }
        #|fn plain(m : Nat) -> Nat { try { ap(x => m + perform Get(x)) } catch { Get(x) => resume(x) } }
        #|lemma one() -> cnt() === 1 { Refl }
        #|lemma three(m : Nat) -> plain(m) === 3 { Refl }
        #|fn main { println(cnt()); println(plain(1)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: a run that gives its closures away" {
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|struct H { h : ((Nat) -> Nat!T) -> Nat }
        #|fn u(s : H) -> Nat { let mut k : Nat = 0; let _u = try { (s.h)(x => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let i : H = { h: g => try { g(5) } catch { Get(x) => resume(x) } }
        #|lemma l(h : H) -> u(h) === 1 { Refl }
        #|lemma five() -> u(i) === 5 { Refl }
        #|lemma no(n : Nat, e : n === 1, f : n === 5) -> False { match e { Refl => match f { } } }
        #|lemma bad() -> False { no(u(i), l(i), five()) }
        #|fn main { println(u(i)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:32: error: type mismatch
      #|  expected: u(h) === 1
      #|  actual:   ?862(h) === ?862(h)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|struct H { h : ((Nat) -> Nat!T) -> Nat }
        #|fn u(s : H) -> Nat { let mut k : Nat = 0; let _u = try { (s.h)(x => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let i : H = { h: g => try { g(5) } catch { Get(x) => resume(x) } }
        #|lemma l(h : H) -> u(h) === 0 { Refl }
        #|lemma five() -> u(i) === 5 { Refl }
        #|lemma no(n : Nat, e : n === 0, f : n === 5) -> False { match e { Refl => match f { } } }
        #|lemma bad() -> False { no(u(i), l(i), five()) }
        #|fn main { println(u(i)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:32: error: type mismatch
      #|  expected: u(h) === 0
      #|  actual:   ?862(h) === ?862(h)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|struct H { h : ((Nat) -> Nat!T) -> Nat }
        #|fn u(s : H) -> Nat { let mut k : Nat = 0; let _u = try { (s.h)(x => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let i : H = { h: g => try { g(5) } catch { Get(x) => resume(x) } }
        #|lemma l(h : H) -> u(h) === 0 { Refl }
        #|lemma five() -> u(i) === 5 { Refl }
        #|lemma no(n : Nat, e : n === 0, f : n === 5) -> False { match e { Refl => match f { } } }
        #|lemma bad() -> False { no(u(i), l(i), five()) }
        #|fn main { println(u(i)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:32: error: type mismatch
      #|  expected: u(h) === 0
      #|  actual:   ?1126(h) === ?1126(h)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|struct H { h : ((Nat) -> Nat!T) -> Nat }
        #|fn u(s : H) -> Nat { let mut k : Nat = 0; let _u = try { (s.h)(x => perform Get(x)) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let i : H = { h: g => try { g(5) } catch { Get(x) => resume(x) } }
        #|lemma l(h : H) -> u(h) === 0 { Refl }
        #|lemma five() -> u(i) === 5 { Refl }
        #|lemma no(n : Nat, e : n === 0, f : n === 5) -> False { match e { Refl => match f { } } }
        #|lemma bad() -> False { no(u(i), l(i), five()) }
        #|fn main { println(u(i)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:32: error: type mismatch
      #|  expected: u(h) === 0
      #|  actual:   ?922(h) === ?922(h)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn n2b(b : Bool) -> Nat { match b { true => 5; false => 7 } }
        #|struct P { A : Type; h : ((Bool) -> Nat!T) -> (A) -> Nat!T; a : A }
        #|fn u(s : P) -> Nat { let mut k : Nat = 0; let _r = try { let g : (Bool) -> Nat!T = b => perform Get(n2b(b)); let g2 = (s.h)(g); g2(s.a) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let s0 : P = { A: Bool, h: g => g, a: false }
        #|let s1 : P = { A: Bool, h: g => transp((i) => (Equiv::ua(ne)(i)) -> Nat!T, i0, g), a: true }
        #|fn el(i : I) -> Equiv::ua(ne)(i) { transp((j) => Equiv::ua(ne)(i && j), !i, false) }
        #|fn s(i : I) -> P { { A: Equiv::ua(ne)(i), h: g => transp((j) => (Equiv::ua(ne)(i && j)) -> Nat!T, !i, g), a: el(i) } }
        #|fn eq() -> Path[P](s0, s1) { (i) => s(i) }
        #|lemma p0() -> u(s0) === 7 { Refl }
        #|lemma p1() -> u(s1) === 1 { Refl }
        #|lemma cg(x : P, y : P, p : Path[P](x, y)) -> u(x) === u(y) { transp((i) => u(x) === u(p(i)), i0, Refl) }
        #|lemma no[a : Nat, b : Nat](e : a === b, p : a === 7, q : b === 0) -> False { match p { Refl => match q { Refl => match e { } } } }
        #|lemma bad() -> False { no(cg(s0, s1, eq()), p0(), p1()) }
        #|fn main { println(u(s0)) }
      ),
    ),
    content=(
      #|t.mbtpp:13:29: error: type mismatch
      #|  expected: u(s1) === 1
      #|  actual:   ?1152(_) === ?1152(_)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|let ne : Equiv(Bool, Bool) = Equiv::from_iso({ f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => Path::refl; false => Path::refl }, left: (b) => match b { true => Path::refl; false => Path::refl } })
        #|fn n2b(b : Bool) -> Nat { match b { true => 5; false => 7 } }
        #|struct P { A : Type; h : ((Bool) -> Nat!T) -> (A) -> Nat!T; a : A }
        #|fn u(s : P) -> Nat { let mut k : Nat = 0; let _r = try { let g : (Bool) -> Nat!T = b => perform Get(n2b(b)); let g2 = (s.h)(g); g2(s.a) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|let s0 : P = { A: Bool, h: g => g, a: false }
        #|let s1 : P = { A: Bool, h: g => transp((i) => (Equiv::ua(ne)(i)) -> Nat!T, i0, g), a: true }
        #|fn el(i : I) -> Equiv::ua(ne)(i) { transp((j) => Equiv::ua(ne)(i && j), !i, false) }
        #|fn s(i : I) -> P { { A: Equiv::ua(ne)(i), h: g => transp((j) => (Equiv::ua(ne)(i && j)) -> Nat!T, !i, g), a: el(i) } }
        #|fn eq() -> Path[P](s0, s1) { (i) => s(i) }
        #|lemma p0() -> u(s0) === 7 { Refl }
        #|lemma p1() -> u(s1) === 0 { Refl }
        #|lemma cg(x : P, y : P, p : Path[P](x, y)) -> u(x) === u(y) { transp((i) => u(x) === u(p(i)), i0, Refl) }
        #|lemma no[a : Nat, b : Nat](e : a === b, p : a === 7, q : b === 0) -> False { match p { Refl => match q { Refl => match e { } } } }
        #|lemma bad() -> False { no(cg(s0, s1, eq()), p0(), p1()) }
        #|fn main { println(u(s0)) }
      ),
    ),
    content=(
      #|t.mbtpp:13:29: error: type mismatch
      #|  expected: u(s1) === 0
      #|  actual:   ?1152(_) === ?1152(_)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn[A : Type, B : Type] cast(p : A === B, a : A) -> B { match p { Refl => a } }
        #|fn u(A : Type, p : ((Nat) -> Nat!T) === A, q : A === ((Nat) -> Nat!T)) -> Nat { let mut k : Nat = 0; let _r = try { let g : (Nat) -> Nat!T = b => perform Get(b); let g2 : (Nat) -> Nat!T = cast(q, cast(p, g)); g2(5) } catch { Get(x) => { k = x; resume(x) } }; k }
        #|lemma l(A : Type, p : ((Nat) -> Nat!T) === A, q : A === ((Nat) -> Nat!T)) -> u(A, p, q) === 0 { Refl }
        #|lemma l5() -> u((Nat) -> Nat!T, Refl, Refl) === 5 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:5:97: error: type mismatch
      #|  expected: u(A, p, q) === 0
      #|  actual:   ?926(A, p, q) === ?926(A, p, q)
    ),
  )
}

///|
test "safe, attack: calls that are given a function that writes" {
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { r.val }
        #|fn g1(r : Bx) -> Nat { let _u = h(r, 1); r.val }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?868(_) === ?868(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn[A, B] ap(f : (A) -> B, x : A) -> B { f(x) }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { r.val }
        #|fn g1(r : Bx) -> Nat { let _u = ap((x : Nat) => h(r, x), 1); r.val }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?874(_) === ?874(_)
    ),
  )
  inspect(
    attack(
      "safe, cubical",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn[A, B] ap(f : (A) -> B, x : A) -> B { f(x) }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { r.val }
        #|fn g1(r : Bx) -> Nat { let _u = ap((x : Nat) => h(r, x), 1); r.val }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?1133(_) === ?1133(_)
    ),
  )
  inspect(
    attack(
      "safe, set-level-cubical",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn[A, B] ap(f : (A) -> B, x : A) -> B { f(x) }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; f(r) }
        #|fn g2(r : Bx) -> Nat { r.val }
        #|fn g1(r : Bx) -> Nat { let _u = ap((x : Nat) => h(r, x), 1); r.val }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?929(_) === ?929(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn[A, B] ap(f : (A) -> B, x : A) -> B { f(x) }
        #|fn h(r : Bx) -> Nat { r.val = 1; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { let _u = ap(h, r); 5 }
        #|lemma q2() -> g1 === g2 { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:8:27: error: type mismatch
      #|  expected: g1 === g2
      #|  actual:   ?871(_) === ?871(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn[A, B] ap(f : (A) -> B, x : A) -> B { f(x) }
        #|fn at(f : (Array[Nat]) -> Nat) -> Nat { let r : Array[Nat] = [0]; f(r) }
        #|fn g1(r : Array[Nat]) -> Nat { ignore(ap(r => { r[0] = 1; 0 }, r)); r[0] }
        #|fn g2(r : Array[Nat]) -> Nat { r[0] }
        #|lemma q() -> at(g1) === at(g2) { Refl }
        #|fn main { println("\{at(g1)} \{at(g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:6:34: error: type mismatch
      #|  expected: at(g1) === at(g2)
      #|  actual:   ?875(_) === ?875(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|fn[A] twice(f : (A) -> Unit, a : A) -> Unit { f(a); f(a) }
        #|let f1 : (Array[Nat]) -> Nat = r => { twice((r : Array[Nat]) => r.push(1), r); 3 }
        #|let f0 : (Array[Nat]) -> Nat = r => 3
        #|lemma eq() -> f1 === f0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:5:27: error: type mismatch
      #|  expected: f1 === f0
      #|  actual:   ?867(_) === ?867(_)
    ),
  )
}

///|
/// A closure performs its operations where it was made; its type may say it by a
/// function that gives types.
test "safe, attack: closures that perform operations of another handler" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn mk(g : () -> Int!Ch) -> Int { try { g() } catch { Go(k) => 100 } }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); mk(g) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:41: error: g performs Ch where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Ch` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn call(g : () -> Int!Ch) -> Int!Ch { g() }
        #|fn pu(f : () -> Int) -> Int { f() + 1 }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); pu(() => try { call(g) } catch { Go(k) => 100 }) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn Cb() -> Type { () -> Int!Ch }
        #|fn call(g : Cb()) -> Int!Ch { g() }
        #|fn pu(f : () -> Int) -> Int { f() + 1 }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); pu(() => try { call(g) } catch { Go(k) => 100 }) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn call(g : () -> Int!Ch) -> Int!Ch { g() }
        #|fn mk(g : () -> Int!Ch) -> Int { try { call(g) } catch { Go(k) => 100 } }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); mk(g) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:34: error: g performs Ch where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Ch` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int }
        #|enum U { A; B }
        #|fn El(u : U) -> Type { match u { A => () -> Int!Ch; B => Int } }
        #|fn call(u : U, g : El(u)) -> Int!Ch { match u { A => g(); B => g } }
        #|fn pu(f : () -> Int) -> Int { f() + 1 }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); pu(() => try { call(U::A, g) } catch { Go(k) => 100 }) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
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
        #|struct Ex { p : False }
        #|effect Ch { ctl Go() -> Ex }
        #|fn call(g : () -> Ex!Ch) -> Ex!Ch { g() }
        #|fn mk(g : () -> Ex!Ch) -> Option[Ex] { try { Some(call(g)) } catch { Go() => None } }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn u(mk : (() -> Ex!Ch) -> Option[Ex]) -> Nat { try { let g : () -> Ex!Ch = () => perform Go(); let x = mk(g); 1 } catch { Go() => 5 } }
        #|lemma one(mk : (() -> Ex!Ch) -> Option[Ex]) -> u(mk) === 1 { Refl }
        #|lemma q() -> u(mk) === 1 { one(mk) }
        #|fn main { println(u(mk)) }
      ),
    ),
    content=(
      #|t.mbtpp:5:40: error: g performs Ch where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Ch` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn chk(a : Nat, b : Nat, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } else { println("same") } }
        #|fn use2(g : () -> Nat!T) -> Unit!T { let a = mk(g); let b = mk(g); chk(a, b, Refl) }
        #|fn mk(g : () -> Nat!T) -> Nat { try { g() } catch { Get(k) => resume(k) } }
        #|fn main { let mut n : Nat = 0; try { use2(() => perform Get(1)) } catch { Get(k) => { n = n + 1; resume(n) } } }
      ),
    ),
    content=(
      #|t.mbtpp:4:78: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?882(%cap:T, g, a, b) === ?882(%cap:T, g, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ex { ctl Stop() -> Nat }
        #|let Th : Type = () -> Nat!Ex
        #|fn call(t : Th) -> Nat!Ex { t() }
        #|// g has the type of a function without effects, but it performs Stop for the
        #|// outer handler
        #|fn h() -> Nat {
        #|  try {
        #|    let t : Th = () => perform Stop()
        #|    let g : () -> Nat = () => try { call(t) } catch { Stop() => 5 }
        #|    g() + 1
        #|  } catch { Stop() => 0 }
        #|}
        #|fn main { println(h()) }
      ),
    ),
    content=(
      #|t.mbtpp:10:41: error: this performs Ex, which is not handled here and not in the effects of the function (add `!Ex` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ex { ctl Stop() -> Nat }
        #|
        #|fn call(t : () -> Nat!Ex) -> Nat!Ex { t() }
        #|// g has the type of a function without effects, but it performs Stop for the
        #|// outer handler
        #|fn h() -> Nat {
        #|  try {
        #|    let t : () -> Nat!Ex = () => perform Stop()
        #|    let g : () -> Nat = () => try { call(t) } catch { Stop() => 5 }
        #|    g() + 1
        #|  } catch { Stop() => 0 }
        #|}
        #|fn main { println(h()) }
      ),
    ),
    content=(
      #|t.mbtpp:10:41: error: this performs Ex, which is not handled here and not in the effects of the function (add `!Ex` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ex { ctl Stop() -> Nat }
        #|fn Fam(b : Bool) -> Type { match b { true => () -> Nat!Ex; false => Nat } }
        #|struct S { b : Bool; t : Fam(b); p : b === true }
        #|fn cl(b : Bool, t : Fam(b), p : b === true) -> Nat!Ex { match b { true => t(); false => match p { } } }
        #|fn call(s : S) -> Nat!Ex { cl(s.b, s.t, s.p) }
        #|fn h() -> Nat {
        #|  try {
        #|    let t : () -> Nat!Ex = () => perform Stop()
        #|    let g : () -> Nat = () => try { call({ b: true, t, p: Refl }) } catch { Stop() => 5 }
        #|    g() + 1
        #|  } catch { Stop() => 0 }
        #|}
        #|fn main { println(h()) }
      ),
    ),
    content=(
      #|t.mbtpp:10:41: error: this performs Ex, which is not handled here and not in the effects of the function (add `!Ex` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ex { ctl Stop() -> Nat }
        #|fn Fa(b : Bool) -> Type { match b { true => () -> Nat!Ex; false => Nat } }
        #|struct S { b : Bool; t : Fa(b); p : b === true }
        #|fn cl(b : Bool, t : Fa(b), p : b === true) -> Nat!Ex { match b { true => t(); false => match p { } } }
        #|fn call(s : S) -> Nat!Ex { cl(s.b, s.t, s.p) }
        #|fn mk() -> S { try { { b: true, t: () => perform Stop(), p: Refl } } catch { Stop() => { b: true, t: () => 0, p: Refl } } }
        #|fn h() -> Nat { let s = mk(); try { call(s) } catch { Stop() => 5 } }
        #|fn main { println(h()) }
      ),
    ),
    content=(
      #|t.mbtpp:7:16: error: the result of this try has the type S, whose values may contain functions that perform Ex: a function performing an effect cannot leave the try that handles it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ex { ctl Stop() -> Nat }
        #|fn Fa(b : Bool) -> Type { match b { true => () -> Nat!Ex; false => Nat } }
        #|struct S { b : Bool; t : Fa(b); p : b === true }
        #|fn cl(b : Bool, t : Fa(b), p : b === true) -> Nat!Ex { match b { true => t(); false => match p { } } }
        #|fn call(s : S) -> Nat!Ex { cl(s.b, s.t, s.p) }
        #|struct D { t : () -> Nat!Ex }
        #|fn mk() -> D { try { { t: () => perform Stop() } } catch { Stop() => { t: () => 0 } } }
        #|fn main { println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:8:16: error: the result of this try has the type D, whose values may contain functions that perform Ex: a function performing an effect cannot leave the try that handles it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn mk(o : Option[() -> Int!Ch]) -> Int { try { match o { Some(g) => g(); None => 0 } } catch { Go(k) => 100 } }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); mk(Some(g)) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:42: error: o performs Ch where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Ch` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn chk(a : Nat, b : Nat, _p : a === b) -> Unit { if a != b { println("BAD \{a} \{b}") } else { println("same") } }
        #|struct Hid { A : Type; v : A; e : A === (() -> Nat!T) }
        #|fn[A : Type, B : Type] cast(p : A === B, a : A) -> B { match p { Refl => a } }
        #|fn use2(h : Hid) -> Unit { let a = mk(cast(h.e, h.v)); let b = mk(cast(h.e, h.v)); chk(a, b, Refl) }
        #|fn mk(g : () -> Nat!T) -> Nat { try { g() } catch { Get(k) => resume(k) } }
        #|fn main { let mut n : Nat = 0; try { let f : () -> Nat!T = () => perform Get(1); use2({ A: () -> Nat!T, v: f, e: Refl }) } catch { Get(k) => { n = n + 1; resume(n) } } }
      ),
    ),
    content=(
      #|t.mbtpp:6:1: error: in use2: type mismatch
      #|  expected: a === b
      #|  actual:   a === a
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: impls for aliases and type parameters" {
  inspect(
    attack(
      "safe",
      (
        #|let A : Type = Int
        #|impl Eq for A with op_equal(a, b) { false }
        #|fn main { println((1 : Int) == 1); println((1 : A) == (1 : A)) }
      ),
    ),
    content=(
      #|t.mbtpp:3:13: error: A is another name for a type
      #|hint: write the impl for Int itself
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|impl Eq for Int with op_equal(a, b) { false }
        #|fn main { println((1 : Int) == 1) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: duplicate impl of Eq for Int: there is one already
      #|hint: wrap the type in a struct to give it another impl
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|impl G for Nat with get(x) { x }
        #|impl G for &G with get(x) { 7 }
        #|fn main { let d : &G = (3 : Nat); println(d.get()) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: duplicate impl of G for &G: a trait object has the methods of its trait
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|impl G for Nat with get(x) { x }
        #|let D : Type(1) = &G
        #|impl G for D with get(x) { 7 }
        #|fn main { let d : &G = (3 : Nat); println(d.get()) }
      ),
    ),
    content=(
      #|t.mbtpp:5:12: error: D is another name for a type
      #|hint: write the impl for &G
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|impl[T] G for T with get(x) { 1 }
        #|impl G for Nat with get(x) { x }
        #|fn main { println((3 : Nat).get()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: an impl of G for a type parameter is for every type: there can be no other one
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|trait G { get(Self) -> Nat }
        #|impl[T] G for T with get(x) { 1 }
        #|let F : Type = (Int) -> Int
        #|trait H { geth(Self) -> Nat }
        #|impl H for F with geth(x) { 1 }
        #|fn main { println((3 : Nat).get()); println("a".get()); let f : (Int) -> Int = x => x; println(f.geth()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: closures of functions that call each other" {
  inspect(
    attack(
      "safe",
      (
        #|// two functions that call each other, one of which makes a closure of a variable
        #|fn f(n : Nat) -> (() -> Nat) { match n { 0 => () => 0; S(m) => g(m) } }
        #|fn g(n : Nat) -> (() -> Nat) { let mut k : Nat = n; match n { 0 => () => { k = k + 1; k }; S(m) => f(m) } }
        #|fn main { let a = f(1); let b = g(0); let x = a(); let y = a(); let p : x === y = Refl; println("\{x} \{y}") }
      ),
    ),
    content=(
      #|t.mbtpp:5:83: error: type mismatch
      #|  expected: x === y
      #|  actual:   ?862(a, b, x, y) === ?862(a, b, x, y)
      #|hint: `a`, `b`, `x`, `y` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe, attack: operations of functions that a function is given" {
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn[e] call(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
        #|fn g() -> Nat { let mut n : Nat = 7; try { let _ = call((x : Nat) => perform Get(x), 0); () } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g() === 0 { Refl }
        #|fn main { println(g()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn[e] call(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
        #|fn p(x : Nat) -> Nat!T { perform Get(x) }
        #|fn g() -> Nat { let mut n : Nat = 7; try { let _ = call(x => p(x), 0); () } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g() === 7 { Refl }
        #|fn main { println(g()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:26: error: type mismatch
      #|  expected: g(()) === 7
      #|  actual:   ?866(_) === ?866(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn[e] call(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
        #|fn p(x : Nat) -> Nat!T { perform Get(x) }
        #|fn g() -> Nat { let mut n : Nat = 7; try { let _ = call(p, 0); () } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g() === 7 { Refl }
        #|fn main { println(g()) }
      ),
    ),
    content=(
      #|t.mbtpp:6:26: error: type mismatch
      #|  expected: g(()) === 7
      #|  actual:   ?865(_) === ?865(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn p(x : Nat) -> Nat!T { perform Get(x) }
        #|fn g() -> Nat { let mut n : Nat = 7; try { let f : (Nat) -> Nat!T = p; let _ = f(0); () } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g() === 7 { Refl }
        #|fn main { println(g()) }
      ),
    ),
    content=(
      #|t.mbtpp:5:26: error: type mismatch
      #|  expected: g(()) === 7
      #|  actual:   ?863(_) === ?863(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|fn[e] call(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
        #|fn p(x : Nat) -> Nat!T { perform Get(x) }
        #|fn f() -> Nat!T { let _ = call(p, 0); 5 }
        #|fn g() -> Nat { let mut n : Nat = 7; let _v = try { f() } catch { Get(k) => { n = k; resume(0) } }; n }
        #|fn use_(n : Nat, p : n === 7) -> String { match (n, p) { (S(_), _) => "fine" } }
        #|fn main { println(use_(g(), Refl)) }
      ),
    ),
    content=(
      #|t.mbtpp:8:29: error: type mismatch
      #|  expected: g(()) === 7
      #|  actual:   ?868 === ?868
    ),
  )
}

///|
test "safe, attack: data written by functions that are not known, or local" {
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn hof(f : (Nat) -> Nat, x : Nat) -> Nat { f(x) }
        #|fn g1(r : Bx) -> Nat { let _ = hof(x => h(r, x), 1); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:8:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?869(_) === ?869(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { let _ = h(r, 1); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?867(_) === ?867(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { let _ = Cons((1 : Nat), Nil).map(x => h(r, x)); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?872(_) === ?872(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|struct F { f : (Bx) -> Nat }
        #|let kf : F = { f: r => h(r, 1) }
        #|fn g1(r : Bx) -> Nat { let _ = (kf.f)(r); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:9:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?867(_) === ?867(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|trait Wr { wr(Self, Bx) -> Nat }
        #|impl Wr for Nat with wr(self, r) { h(r, self) }
        #|fn g1(r : Bx) -> Nat { let _ = (1 : Nat).wr(r); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:9:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?869(_) === ?869(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|trait Wr { wr(Self, Bx) -> Nat }
        #|impl Wr for Nat with wr(self, r) { h(r, self) }
        #|fn[X : Wr] g1(x : X, r : Bx) -> Nat { let _ = x.wr(r); 5 }
        #|lemma[X : Wr] q(x : X) -> at(0, r => g1(x, r)) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, r => g1((1 : Nat), r))} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:9:64: error: type mismatch
      #|  expected: at(0, (r) => g1(x, r)) === at(0, g2)
      #|  actual:   ?871(X, _inst_X, x) === ?871(X, _inst_X, x)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { fn q(x : Nat) -> Nat { match x { Z => h(r, 1); S(k) => q(k) } }; let _ = q(2); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?867(_) === ?867(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(b : Bool, r : Bx) -> Nat { let f = (x : Nat) => h(r, x); let _ = if b { f(1) } else { 0 }; 5 }
        #|lemma q(b : Bool) -> at(0, r => g1(b, r)) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, r => g1(true, r))} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:59: error: type mismatch
      #|  expected: at(0, (r) => g1(b, r)) === at(0, g2)
      #|  actual:   ?869(b) === ?869(b)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { fn q(x : Nat) -> Nat { match x { Z => h(r, 1); S(k) => q(k) } }; let _ = q(0); 5 }
        #|lemma q() -> at(0, g1) === at(0, g2) { Refl }
        #|fn main { println("\{at(0, g1)} \{at(0, g2)}") }
      ),
    ),
    content=(
      #|t.mbtpp:7:40: error: type mismatch
      #|  expected: at(0, g1) === at(0, g2)
      #|  actual:   ?867(_) === ?867(_)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|struct Bx { mut val : Nat }
        #|fn h(r : Bx, n : Nat) -> Nat { r.val = n; 0 }
        #|fn at(n : Nat, f : (Bx) -> Nat) -> Nat { let r : Bx = { val: n }; let _x = f(r); r.val }
        #|fn g2(r : Bx) -> Nat { 5 }
        #|fn g1(r : Bx) -> Nat { fn q(x : Nat) -> Nat { match x { Z => h(r, 1); S(k) => q(k) } }; let _ = q(0); 5 }
        #|lemma q(r : Bx) -> g1(r) === 5 { Refl }
        #|fn main {}
      ),
    ),
    content=(
      #|t.mbtpp:7:34: error: type mismatch
      #|  expected: g1(r) === 5
      #|  actual:   ?865(r) === ?865(r)
    ),
  )
}

///|
test "safe, attack: closures with an effect behind a name of their type" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|typealias Al = (Int) -> Int!Ch
        #|fn calla(s : Al, x : Int) -> Int!Ch { s(x) }
        #|fn main { let g = try { let h : Al = x => perform Stop(x); h } catch { Go(k) => (y => 4); Stop(k) => (y => 5) }; println(try { calla(g, 1) } catch { Go(k) => 4; Stop(k) => 7 }) }
      ),
    ),
    content=(
      #|t.mbtpp:5:19: error: the result of this try has the type Al, whose values may contain functions that perform Ch: a function performing an effect cannot leave the try that handles it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn calla(s : (Int) -> Int!Ch, x : Int) -> Int!Ch { s(x) }
        #|fn main { let g = try { let h : (Int) -> Int!Ch = x => perform Stop(x); h } catch { Go(k) => (y => 4); Stop(k) => (y => 5) }; println(try { calla(g, 1) } catch { Go(k) => 4; Stop(k) => 7 }) }
      ),
    ),
    content=(
      #|t.mbtpp:4:19: error: the result of this try has the type (Int) -> Int!Ch, which performs Ch: a function performing an effect cannot leave the try that handles it
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|typealias Al = (Int) -> Int!Ch
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) }
        #|fn calla(s : Al, x : Int) -> Int!Ch { s(x) }
        #|fn main { println(try { let s : Al = x => perform Stop(x); ap(a => try { calla(s, 3) } catch { Go(k) => 1; Stop(k) => 7 }, 1) } catch { Go(k) => 4; Stop(k) => resume(k * 2) }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) }
        #|fn calla(s : (Int) -> Int!Ch, x : Int) -> Int!Ch { s(x) }
        #|fn main { println(try { let s : (Int) -> Int!Ch = x => perform Stop(x); ap(a => try { calla(s, 3) } catch { Go(k) => 1; Stop(k) => 7 }, 1) } catch { Go(k) => 4; Stop(k) => resume(k * 2) }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|struct Hc { hc : (Int) -> Int!Ch }
        #|fn f(s : Hc) -> Int { try { (s.hc)(3) } catch { Go(k) => 1; Stop(k) => 7 } }
        #|fn main { println(try { f({ hc: x => perform Stop(x) }) } catch { Go(k) => 4; Stop(k) => resume(k * 2) }) }
      ),
    ),
    content=(
      #|t.mbtpp:4:23: error: s performs Ch where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Ch` to the effects of the function, and handle it in the caller
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn f(g : (Int) -> Int!Ch) -> Int { try { g(3) } catch { Go(k) => 1; Stop(k) => 7 } }
        #|fn main { println(try { f(x => perform Stop(x)) } catch { Go(k) => 4; Stop(k) => resume(k * 2) }) }
      ),
    ),
    content=(
      #|t.mbtpp:3:43: error: g performs Ch where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Ch` to the effects of the function, and handle it in the caller
    ),
  )
}

///|
/// They get the handlers of their effects when they are called, as functions do.
test "safe: methods with effects" {
  inspect(
    attack(
      "safe",
      (
        #|suberror Ez { Ez(Nat) }
        #|trait Wr { wr(Self) -> Nat raise Ez }
        #|impl Wr for Nat with wr(self) { raise Ez(self) }
        #|fn main { println(try { (3 : Nat).wr() } catch { Ez(k) => k }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|trait Wr { wr(Self) -> Nat!T }
        #|impl Wr for Nat with wr(self) { perform Get(self) }
        #|fn main { println(try { (3 : Nat).wr() } catch { Get(k) => resume(k + 1) }) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|effect C { ctl Stop(Nat) -> Nat }
        #|trait Wr { wr(Self) -> Nat!T; both(Self, Nat) -> Nat!T + C = _; no(Self) -> Nat }
        #|impl Wr with both(self, n) { self.wr() + (if n == 0 { perform Stop(5) } else { n }) }
        #|impl Wr for Nat with wr(self) { perform Get(self) }
        #|impl Wr for Nat with no(self) { self }
        #|impl Wr for Bool with wr(self) { if self { perform Get(1) } else { 0 } }
        #|impl Wr for Bool with both(self, n) { perform Stop(n) + perform Get(n) }
        #|impl Wr for Bool with no(_) { 0 }
        #|fn[X : Wr] twice(x : X) -> Nat!T { x.wr() + x.wr() }
        #|fn all(xs : List[&Wr]) -> Nat!T + C { match xs { Nil => 0; Cons(x, r) => x.both(1) + all(r) } }
        #|fn run(xs : List[&Wr]) -> Nat { let mut n : Nat = 0; let r = try { all(xs) } catch { Get(k) => { n = n + 1; resume(k + n) }; Stop(k) => resume(k * 10) }; r + n }
        #|fn main {
        #|  println(try { twice((3 : Nat)) } catch { Get(k) => resume(k + 1) })
        #|  println(run(Cons((3 : Nat), Cons(true, Cons((4 : Nat), Nil)))))
        #|  println(try { (3 : Nat).both(0) } catch { Get(k) => resume(k); Stop(k) => 100 + k })
        #|}
        #|lemma l() -> (try { twice((3 : Nat)) } catch { Get(k) => resume(k + 1) }) === 8 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect T { Get(Nat) -> Nat }
        #|effect C { ctl Stop(Nat) -> Nat }
        #|trait Mk { get(Self) -> ((Nat) -> Nat!C)!C }
        #|impl Mk for Nat with get(self) { x => perform Stop(x + self) }
        #|fn f(m : &Mk) -> (Nat) -> Nat { try { let g = m.get(); (x => g(x)) } catch { Stop(k) => (x => k) } }
        #|fn main { println(f((3 : Nat))(1)) }
      ),
    ),
    content=(
      #|t.mbtpp:6:63: error: this performs C, which is not handled here and not in the effects of the function (add `!C` to its type)
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect St[S] { Get() -> S; Put(S) -> Unit }
        #|trait Tick { tick(Self) -> Nat!St[Nat]; fn[X] two(Self, X) -> X!St[Nat] }
        #|impl Tick for Nat with tick(self) { let n = perform Get(); perform Put(n + self); n }
        #|impl Tick for Nat with two(self, x) { let _ = self.tick(); let _ = self.tick(); x }
        #|impl[A : Tick] Tick for List[A] with tick(self) { match self { Nil => 0; Cons(x, r) => { let a = x.tick(); a + r.tick() } } }
        #|impl[A : Tick] Tick for List[A] with two(self, x) { let _ = self.tick(); x }
        #|fn[A : Tick] run(s : Nat, a : A) -> (Nat, Nat) { let mut c = s; let r = try { a.tick() } catch { Get() => resume(c); Put(x) => { c = x; resume(()) } }; (r, c) }
        #|fn run2(s : Nat) -> (String, Nat) { let mut c = s; let r = try { (2 : Nat).two("a") } catch { Get() => resume(c); Put(x) => { c = x; resume(()) } }; (r, c) }
        #|fn main {
        #|  println(run(1, (2 : Nat)))
        #|  println(run(1, Cons((2 : Nat), Cons((3 : Nat), Nil))))
        #|  println(run2(1))
        #|}
        #|lemma a() -> run(1, (2 : Nat)) === ((1 : Nat), (3 : Nat)) { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The function around it has the effect, also if the body of the `try` has not.
test "safe: a handler that passes operations on" {
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch(Int) -> Int; ctl Pk(Int, Int) -> Int }
        #|fn[e] q(h : (Int) -> Int!e, x : Int) -> Int!e { h(x) }
        #|fn w(h : (Int) -> Int!Ch, x : Int) -> Int!Ch { h(x) }
        #|fn t() -> Int { try { q(b => (try { b } catch { Ch(k) => 5 }), 5) } catch { Ch(k) => 6; Pk(k, l) => resume(l) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch(Int) -> Int; ctl Pk(Int, Int) -> Int }
        #|fn[e] q(h : (Int) -> Int!e, x : Int) -> Int!e { h(x) }
        #|fn w(h : (Int) -> Int!Ch, x : Int) -> Int!Ch { h(x) }
        #|fn t() -> Int { try { q(b => (try { perform Pk(b, 9) } catch { Ch(k) => 5 }), 5) } catch { Ch(k) => 6; Pk(k, l) => resume(l) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { ctl Ch(Int) -> Int; ctl Pk(Int, Int) -> Int }
        #|fn[e] q(h : (Int) -> Int!e, x : Int) -> Int!e { h(x) }
        #|fn w(h : (Int) -> Int!Ch, x : Int) -> Int!Ch { h(x) }
        #|fn t() -> Int { try { let g = (b : Int) => (try { b } catch { Ch(k) => 5 }); g(2) } catch { Ch(k) => 6; Pk(k, l) => resume(l) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    attack(
      "safe",
      (
        #|effect Ch { Ch(Int) -> Int; Pk(Int, Int) -> Int }
        #|fn[e] q(h : (Int) -> Int!e, x : Int) -> Int!e { h(x) }
        #|fn w(h : (Int) -> Int!Ch, x : Int) -> Int!Ch { h(x) }
        #|fn t() -> Int { try { q(b => (try { b } catch { Ch(k) => resume(5) }), 5) } catch { Ch(k) => resume(6); Pk(k, l) => resume(l) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: calls of unknown functions with an error" {
  inspect(
    attack(
      "safe",
      (
        #|struct T { q : (Error) -> Prop }
        #|fn mk(q : (Error) -> Prop) -> T { { q, } }
        #|fn get(t : T, e : Error) -> Prop { (t.q)(e) }
        #|lemma get_mk(q : (Error) -> Prop, e : Error) -> get(mk(q), e) === q(e) { Refl }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: calls of local functions with data" {
  inspect(
    attack(
      "safe",
      (
        #|fn chk(a : Nat, b : Nat, _p : a === b) -> Nat { a }
        #|enum V : (Nat) -> Type { N : V(Z); C[m : Nat](Int, V(m)) : V(S(m)) }
        #|fn f(n : Nat, v : V(n), g : (V(n)) -> Nat, a : Array[Int]) -> Nat {
        #|  fn[j : Nat] len(v : V(j)) -> Nat { match v { N => 0; C(_, r) => S(len(r)) } }
        #|  fn al(i : Nat, b : Array[Int]) -> Nat { match i { Z => 0; S(j) => al(j, b) } }
        #|  chk(al(2, a), al(2, a), Refl)
        #|}
        #|lemma l(n : Nat, v : V(n), g : (V(n)) -> Nat) -> { let _ = g(v); (1 : Nat) } === 1 { Refl }
        #|fn main { println(f(2, C(1, C(2, N)), _ => 3, [])) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

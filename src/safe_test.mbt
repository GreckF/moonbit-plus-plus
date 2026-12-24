///|
/// Safe mode (`#extension(safe)`, doc/mbtpp/safe.md): each test has programs
/// that prove something false without the check, and programs that the check
/// has to accept.

///|
fn ext(name : String, src : String) -> String {
  @mbtpp.check_source("t.mbtpp", "#extension(" + name + ")\n" + src)
}

///|
fn run_ext(name : String, src : String) -> String {
  @mbtpp.run_source("t.mbtpp", "#extension(" + name + ")\n" + src)
}

///|
fn safe(src : String) -> String {
  ext("safe", src)
}

///|
test "safe: strictly positive datatypes" {
  inspect(
    ext(
      "positivity",
      (
        #|enum Good { Leaf; Node((Nat) -> Good); Rose(List[Good]); A(Array[(Int) -> Good]) }
        #|enum Mut1 { M1(Mut2) }
        #|enum Mut2 { M2((Nat) -> Mut1); E }
        #|struct Box[T] { f : (T) -> T }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    ext(
      "positivity",
      (
        #|enum Bad { MkBad((Bad) -> False) }
      ),
    ),
    content=(
      #|t.mbtpp:2:12: error: Bad is not strictly positive: the constructor MkBad takes Bad to the left of an arrow
      #|hint: this is an error because of #extension(positivity)
    ),
  )
  inspect(
    ext(
      "positivity",
      (
        #|struct Box[T] { f : (T) -> T }
        #|enum Bad { MkBad(Box[Bad]) }
      ),
    ),
    content=(
      #|t.mbtpp:3:12: error: Bad is not strictly positive: the constructor MkBad takes Bad as an argument of Box, which does not use it strictly positively
      #|hint: this is an error because of #extension(positivity)
    ),
  )
  inspect(
    ext(
      "positivity",
      (
        #|effect Knot { Get() -> ((Unit) -> Unit!Knot) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: Knot is not strictly positive: an operation takes Knot in the effects of a function
      #|hint: this is an error because of #extension(positivity)
    ),
  )
  inspect(
    ext(
      "positivity",
      (
        #|suberror Loop { Loop((Error) -> False) }
      ),
    ),
    content=(
      #|t.mbtpp:2:17: error: Loop is not strictly positive: the constructor Loop takes Error to the left of an arrow, and Error contains Loop
      #|hint: this is an error because of #extension(positivity)
    ),
  )
  inspect(
    safe(
      (
        #|struct S { f : (S) -> False }
        #|fn app(s : S) -> False { (s.f)(s) }
        #|fn bad() -> False { app({ f: app }) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: S is not strictly positive: a field takes S to the left of an arrow
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum Bad { B((Array[Bad]) -> False) }
      ),
    ),
    content=(
      #|t.mbtpp:2:12: error: Bad is not strictly positive: the constructor B takes Bad to the left of an arrow
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum E(A : Type) { MkE((E(A)) -> A) }
      ),
    ),
    content=(
      #|t.mbtpp:2:20: error: E is not strictly positive: the constructor MkE takes E to the left of an arrow
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: structural recursion" {
  inspect(
    run_ext(
      "termination",
      (
        #|fn add(a : Nat, b : Nat) -> Nat { match a { Z => b; S(n) => S(add(n, b)) } }
        #|fn even(n : Nat) -> Bool { match n { Z => true; S(m) => odd(m) } }
        #|fn odd(n : Nat) -> Bool { match n { Z => false; S(m) => even(m) } }
        #|fn ack(m : Nat, n : Nat) -> Nat {
        #|  match m { Z => S(n); S(k) => match n { Z => ack(k, S(Z)); S(j) => ack(k, ack(m, j)) } }
        #|}
        #|enum Tree { Leaf; Node(Tree, Int, Tree) } derive(Show, Eq, Compare, DecEq)
        #|fn size(t : Tree) -> Int { match t { Leaf => 0; Node(l, _, r) => size(l) + 1 + size(r) } }
        #|enum Rose { Rose(Int, List[Rose]) } derive(Show, Eq)
        #|fn sum(r : Rose) -> Int { match r { Rose(n, rs) => n + sums(rs) } }
        #|fn sums(rs : List[Rose]) -> Int { match rs { Nil => 0; Cons(x, xs) => sum(x) + sums(xs) } }
        #|fn rev(xs : List[Int]) -> List[Int] {
        #|  fn go(xs : List[Int], acc : List[Int]) -> List[Int] { match xs { Nil => acc; Cons(y, ys) => go(ys, Cons(y, acc)) } }
        #|  go(xs, Nil)
        #|}
        #|enum W { Sup((Bool) -> W) }
        #|fn depth(w : W) -> Nat { match w { Sup(f) => S(depth(f(true)) + depth(f(false))) } }
        #|#partial
        #|fn collatz(n : Int) -> Int { if n <= 1 { 0 } else if n % 2 == 0 { 1 + collatz(n / 2) } else { 1 + collatz(3 * n + 1) } }
        #|fn main { println(collatz(27)); println(Rose(1, Cons(Rose(2, Nil), Nil))) }
      ),
    ),
    content=(
      #|111
      #|Rose(1, Cons(Rose(2, Nil), Nil))
      #|
    ),
  )
  inspect(
    safe(
      (
        #|let a : False = b
        #|let b : False = a
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that a, b terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|trait T { f(Self) -> False }
        #|struct X { n : Int }
        #|impl T for X with f(x) { X::g(x) }
        #|fn X::g(x : X) -> False { T::f(x) }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: cannot show that impl T for X, X::g terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|fn f() -> False { ${ code { f() } } }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|fn bad(n : Int) -> False { if n == 0 { bad(1) } else { bad(0) } }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that bad terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum No { }
        #|effect Op { ctl Op() -> No }
        #|fn bad() -> No { try { perform Op() } catch { Op() => bad() } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: cannot show that bad terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|fn mutu(n : Nat) -> False { mutu2(S(n)) }
        #|fn mutu2(n : Nat) -> False { match n { Z => mutu(Z)
        #| S(k) => mutu(k) } }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that mutu, mutu2 terminate: when they call each other, it must be on parts of their arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|let f : (Unit) -> False = (_) => f(())
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that f terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|fn bad() -> False { return bad() }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that bad terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|fn go(n : Nat) -> False { fn h(m : Nat) -> False { go(m) }
        #| h(n) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: cannot show that go terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: what may not return has an inhabited type" {
  inspect(
    safe(
      (
        #|#partial
        #|fn[T] bad(n : Int) -> T { bad(n) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in bad: it is partial, and the type [T : Type](n : Int) -> T is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|#partial
        #|fn ok(n : Int) -> Int { ok(n + 1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    safe(
      (
        #|fn bad() -> False { abort("x") }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in bad: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|#partial
        #|fn bad(n : Int) -> False { bad(n) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in bad: it is partial, and the type (n : Int) -> False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum Empty {}
        #|fn bad() -> Empty { let xs : Array[Empty] = []
        #| xs[0] }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in bad: `xs[i]` may not return a value, and the type Empty is not known to be inhabited
      #|hint: `xs.get(i)` gives an Option
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum Empty {}
        #|fn[A : Type] un(xs : Array[A], i : Int) -> A { xs[i] }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in un: `xs[i]` may not return a value, and the type A is not known to be inhabited
      #|hint: `xs.get(i)` gives an Option
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|fn[A] first(xs : Array[A]) -> Option[A] { xs.get(0) }
        #|fn main {
        #|  println(first([7, 8]))
        #|  println(first([1].slice(0, 0)))
        #|}
      ),
    ),
    content=(
      #|Some(7)
      #|None
      #|
    ),
  )
  inspect(
    safe(
      (
        #|fn[A] first(xs : Array[A]) -> Option[A] { if xs.length() > 0 { Some(xs[0]) } else { None } }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in first: `xs[i]` may not return a value, and the type A is not known to be inhabited
      #|hint: `xs.get(i)` gives an Option
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: universe levels" {
  inspect(
    ext(
      "type-in-type(off)",
      (
        #|fn[A] id(x : A) -> A { x }
        #|fn[A : Type(u)] id2.{u}(x : A) -> A { x }
        #|let a : Type = id(Nat)
        #|let b : Nat = id2(Z)
        #|fn[A, B, C] comp(f : (B) -> C, g : (A) -> B) -> (A) -> C { (x) => f(g(x)) }
        #|struct Monoid.{u} { carrier : Type(u); unit : carrier; op : (carrier, carrier) -> carrier }
        #|let nat : Monoid.{0} = { carrier: Nat, unit: Z, op: (a, b) => a + b }
        #|fn fold(m : Monoid, xs : List[m.carrier]) -> m.carrier { match xs { Nil => m.unit; Cons(x, r) => (m.op)(x, fold(m, r)) } }
        #|let r : fold(nat, Cons(S(Z), Cons(S(Z), Nil))) === S(S(Z)) = Refl
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    ext(
      "type-in-type(off)",
      (
        #|let t : Type = Type
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in t: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(type-in-type(off))
    ),
  )
  inspect(
    ext(
      "type-in-type(off)",
      (
        #|struct Big { carrier : Type }
        #|let t : Type = Big
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in t: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(type-in-type(off))
    ),
  )
  inspect(
    ext(
      "type-in-type(off)",
      (
        #|enum U : Type { MkU((A : Type) -> (A) -> U) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in U: the universe level 1 is not below 0: the constructor MkU takes (A : Type) -> (A) -> U, which is in Type(1), so U cannot be in Type
      #|hint: `enum D : .. -> Type(1)` declares a datatype of that universe
      #|hint: this is an error because of #extension(type-in-type(off))
    ),
  )
  inspect(
    ext(
      "type-in-type(off)",
      (
        #|fn f.{u}(A : Type(u + 1)) -> Type(u) { A }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in f: type mismatch
      #|  expected: Type(u)
      #|  actual:   Type(u + 1)
      #|hint: this is an error because of #extension(type-in-type(off))
    ),
  )
  inspect(
    safe(
      (
        #|struct U { X : Type
        #| f : (X) -> X }
        #|fn t() -> U { { X: U, f: (x) => x } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in t: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum V { MkV(Type) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    safe(
      (
        #|fn[A : Type(u)] id0.{u}(x : A) -> A { x }
        #|let t : Type = id0(Type)
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in t: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|struct Wrap { p : (Bool) -> Type }
        #|let w : Wrap = { p: _ => Wrap }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in w: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum W[A : Type(1), B : (A) -> Type(1)] : Type { Sup(a : A, (B(a)) -> W[A, B]) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in W: the universe level 1 is not below 0: the constructor Sup takes a : a, which is in Type(1), so W cannot be in Type
      #|hint: `enum D : .. -> Type(1)` declares a datatype of that universe
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|suberror E { A(Type) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in E: the universe level 1 is not below 0: the constructor A takes Type, which is in Type(1), so E cannot be in Type
      #|hint: `enum D : .. -> Type(1)` declares a datatype of that universe
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: a datatype in a larger universe" {
  inspect(
    safe(
      (
        #|enum Vector[T] : Nat -> Type {
        #|  Nil : Vector[T](0)
        #|  Cons[n : Nat](T, Vector[T](n)) : Vector[T](S(n))
        #|}
        #|
        #|// 索引写在 [] 中：GADT
        #|enum Exp : [T] -> Type {
        #|  IntLit(Int) : Exp[Int]
        #|  BoolLit(Bool) : Exp[Bool]
        #|  Add(Exp[Int], Exp[Int]) : Exp[Int]
        #|  If[T](Exp[Bool], Exp[T], Exp[T]) : Exp[T]
        #|}
        #|
        #|fn[T] Exp::eval(self : Exp[T]) -> T {
        #|  match self {
        #|    IntLit(n) => n
        #|    BoolLit(b) => b
        #|    Add(l, r) => l.eval() + r.eval()
        #|    If(c, t, f) => if c.eval() { t.eval() } else { f.eval() }
        #|  }
        #|}
        #|
        #|fn main {
        #|  let e = If(BoolLit(true), Add(IntLit(1), IntLit(2)), IntLit(0))
        #|  println(e.eval())
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in Exp: the universe level 1 is not below 0: the constructor If takes T : Type, which is in Type(1), so Exp cannot be in Type
      #|hint: `enum D : .. -> Type(1)` declares a datatype of that universe
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum Vector[T] : Nat -> Type {
        #|  Nil : Vector[T](0)
        #|  Cons[n : Nat](T, Vector[T](n)) : Vector[T](S(n))
        #|}
        #|
        #|// 索引写在 [] 中：GADT
        #|enum Exp : [T] -> Type(1) {
        #|  IntLit(Int) : Exp[Int]
        #|  BoolLit(Bool) : Exp[Bool]
        #|  Add(Exp[Int], Exp[Int]) : Exp[Int]
        #|  If[T](Exp[Bool], Exp[T], Exp[T]) : Exp[T]
        #|}
        #|
        #|fn[T] Exp::eval(self : Exp[T]) -> T {
        #|  match self {
        #|    IntLit(n) => n
        #|    BoolLit(b) => b
        #|    Add(l, r) => l.eval() + r.eval()
        #|    If(c, t, f) => if c.eval() { t.eval() } else { f.eval() }
        #|  }
        #|}
        #|
        #|fn main {
        #|  let e = If(BoolLit(true), Add(IntLit(1), IntLit(2)), IntLit(0))
        #|  println(e.eval())
        #|}
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: types do not depend on what a program reads" {
  inspect(
    safe(
      (
        #|struct Pair2 { a : Int; b : Int; p : a === b }
        #|fn bad() -> Pair2 {
        #|  let mut x = 0
        #|  let f = () => x
        #|  let a = f()
        #|  x = 1
        #|  let b = f()
        #|  { a, b, p: Refl }
        #|}
        #|lemma l() -> 0 === 1 { bad().p }
      ),
    ),
    content=(
      #|t.mbtpp:9:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?864(_, x, a, b) === ?864(_, x, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    safe(
      (
        #|struct Pair2 { a : Int; b : Int; p : a === b }
        #|fn bad(xs : Array[Int]) -> Pair2 {
        #|  let a = xs[0]
        #|  xs[0] = 1
        #|  let b = xs[0]
        #|  { a, b, p: Refl }
        #|}
        #|lemma l() -> 0 === 1 { bad([0]).p }
      ),
    ),
    content=(
      #|t.mbtpp:7:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?865(xs, a, b) === ?865(xs, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    safe(
      (
        #|struct Pair2 { a : Int; b : Int; p : a === b }
        #|fn bad() -> Pair2 {
        #|  let mut x = 0
        #|  let a = x
        #|  x = 1
        #|  { a, b: x, p: Refl }
        #|}
        #|lemma l() -> 0 === 1 { bad().p }
      ),
    ),
    content=(
      #|t.mbtpp:7:17: error: type mismatch
      #|  expected: a === x
      #|  actual:   ?862(_, x, a) === ?862(_, x, a)
      #|hint: `a` is only known when the program runs, so types have no equation about it
    ),
  )
  inspect(
    safe(
      (
        #|struct R { mut v : Int }
        #|struct Pair2 { a : Int; b : Int; p : a === b }
        #|fn bad() -> Pair2 {
        #|  let r : R = { v: 0 }
        #|  let a = r.v
        #|  r.v = 1
        #|  { a, b: r.v, p: Refl }
        #|}
        #|lemma l() -> 0 === 1 { bad().p }
      ),
    ),
    content=(
      #|t.mbtpp:8:19: error: type mismatch
      #|  expected: a === Array::op_get(R::v(mk([0])), 0)
      #|  actual:   ?865(_, a) === ?865(_, a)
      #|hint: `a` is only known when the program runs, so types have no equation about it
    ),
  )
  inspect(
    safe(
      (
        #|effect C { ctl Choose() -> Bool }
        #|struct P2 { a : Bool; b : Bool; p : a === b }
        #|fn two() -> P2!C { { a: perform Choose(), b: perform Choose(), p: Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in two: type mismatch
      #|  expected: <unknown C::Choose(%cap:C, ())> === <unknown C::Choose(%cap:C, ())>
      #|  actual:   C::Choose(%cap:C, ()) === C::Choose(%cap:C, ())
      #|hint: <unknown e> is what `e` gives when it runs, which types cannot say; `let x = e` gives it a name
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|effect C { ctl Choose() -> Bool }
        #|struct P2 { a : Bool; b : Bool; p : a === b }
        #|fn two() -> P2!C {
        #|  let a = perform Choose()
        #|  let b = perform Choose()
        #|  { a, b, p: Refl }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:7:14: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?862(%cap:C, _, a, b) === ?862(%cap:C, _, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    safe(
      (
        #|effect C { ctl Choose() -> Bool }
        #|struct P2 { a : Bool; b : Bool; p : a === b }
        #|fn ask() -> Bool!C { perform Choose() }
        #|fn two() -> P2!C { { a: ask(), b: ask(), p: Refl } }
      ),
    ),
    content=(
      #|t.mbtpp:5:1: error: in two: type mismatch
      #|  expected: <unknown ask(())> === <unknown ask(())>
      #|  actual:   ask(()) === ask(())
      #|hint: <unknown e> is what `e` gives when it runs, which types cannot say; `let x = e` gives it a name
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|effect Get { Get() -> Int }
        #|struct P2 { a : Int; b : Int; p : a === b }
        #|fn two() -> P2!Get { { a: perform Get(), b: perform Get(), p: Refl } }
        #|fn bad() -> P2 {
        #|  let mut x = 0
        #|  try { two() } catch { Get() => { x = x + 1
        #|     resume(x) } }
        #|}
        #|lemma l() -> 1 === 2 { bad().p }
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in two: type mismatch
      #|  expected: <unknown Get::Get(%cap:Get, ())> === <unknown Get::Get(%cap:Get, ())>
      #|  actual:   Get::Get(%cap:Get, ()) === Get::Get(%cap:Get, ())
      #|hint: <unknown e> is what `e` gives when it runs, which types cannot say; `let x = e` gives it a name
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum Empty {}
        #|struct Bx { b : Bool
        #| t : if b { Int } else { Empty } }
        #|fn bad() -> Empty { let mut c = true
        #| let v : Bx = { b: c, t: 1 }
        #| c = false
        #| v.t }
      ),
    ),
    content=(
      #|t.mbtpp:6:26: error: type mismatch
      #|  expected: match c { true => Int; _ => Empty }
      #|  actual:   Int
    ),
  )
  inspect(
    safe(
      (
        #|enum Empty {}
        #|fn bad() -> Empty { let mut c = true
        #| let p : c === true = match c { true => Refl
        #|   false => abort("") }
        #| c = false
        #| match c { true => abort("")
        #|   false => match p { } } }
      ),
    ),
    content=(
      #|t.mbtpp:4:41: error: type mismatch
      #|  expected: c === true
      #|  actual:   ?862(_, c) === ?862(_, c)
    ),
  )
  inspect(
    safe(
      (
        #|enum Empty {}
        #|struct E1 { v : Int
        #| p : v === 0 }
        #|fn mk0(xs : Array[Int]) -> Option[E1] { match xs[0] { 0 => Some({ v: xs[0], p: Refl })
        #|  _ => None } }
      ),
    ),
    content=(
      #|t.mbtpp:5:80: error: type mismatch
      #|  expected: Array::op_get(xs, 0) === 0
      #|  actual:   ?865(xs) === ?865(xs)
    ),
  )
  inspect(
    safe(
      (
        #|fn ok(n : Int) -> Int {
        #|  let mut s = 0
        #|  let mut i = 0
        #|  while i < n { s = s + i
        #|    i = i + 1 }
        #|  s
        #|}
        #|lemma l() -> ok(5) === 10 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: a function that makes a closure on a mutable variable is not computed" {
  inspect(
    safe(
      (
        #|struct P2 { a : Int; b : Int; p : a === b }
        #|fn g(f : () -> Int) -> P2 { { a: f(), b: f(), p: Refl } }
        #|fn bad() -> P2 {
        #|  let mut x = 0
        #|  g(() => { x = x + 1
        #|    x })
        #|}
        #|lemma l() -> 1 === 2 { bad().p }
      ),
    ),
    content=(
      #|t.mbtpp:9:30: error: type mismatch
      #|  expected: 1 === 2
      #|  actual:   P2::a(bad(())) === P2::b(bad(()))
    ),
  )
  inspect(
    safe(
      (
        #|effect C { ctl Choose() -> Int }
        #|struct P2 { a : Int; b : Int; p : a === b }
        #|fn g(f : (Int) -> Int) -> P2 { { a: f(0), b: f(0), p: Refl } }
        #|fn bad() -> Int {
        #|  try { perform Choose() } catch { Choose() => g(resume).a }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:6:50: error: type mismatch
      #|  expected: (Int) -> Int
      #|  actual:   (v : Int) -> Int!%Resume
    ),
  )
}

///|
test "safe: effects with handlers in types" {
  inspect(
    safe(
      (
        #|effect Choice { ctl Choose() -> Bool }
        #|fn bits(n : Nat) -> Nat!Choice { match n { Z => Z; S(k) => { let b = perform Choose(); if b { S(bits(k)) } else { bits(k) } } } }
        #|fn all0(n : Nat) -> List[Nat] {
        #|  try { Cons(bits(n), Nil) } catch { Choose() => resume(true) }
        #|}
        #|lemma a0() -> all0(Z).length() === 1 { Refl }
        #|lemma a1() -> all0(S(Z)).length() === 1 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: axioms, proofs in data" {
  inspect(
    safe(
      (
        #|fn bad() -> False = "%axiom"
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: bad is only declared, so what it says is not proved
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      (
        #|enum Or2(A : Prop, B : Prop) : Prop { L(A); R(B) }
        #|struct W[A : Prop] { p : A
        #| n : Nat }
        #|fn[A : Prop, B : Prop] leak(w : W[Or2(A, B)]) -> Bool { match w { { p: L(_), .. } => true
        #| { p: R(_), .. } => false } }
      ),
    ),
    content=(
      #|t.mbtpp:5:57: error: cannot eliminate a proof of Or2 into a type that is not a proposition
    ),
  )
  inspect(
    safe(
      (
        #|enum Ex : Prop { MkEx(Bool) }
        #|fn get(e : Ex) -> Bool { match e { MkEx(b) => b } }
      ),
    ),
    content=(
      #|t.mbtpp:3:26: error: cannot eliminate a proof of Ex into a type that is not a proposition
    ),
  )
}

///|
test "safe: with cubical" {
  inspect(
    safe(
      "#extension(cubical)\n" +
      (
        #|lemma a() -> Nat === Nat { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in a: the universe levels 0 and 1 differ
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      "#extension(cubical)\n" +
      (
        #|lemma a(n : Nat) -> n === n { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    safe(
      "#extension(cubical)\n" +
      (
        #|fn t() -> Type { Path(Nat, Nat) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in t: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    safe(
      "#extension(cubical)\n" +
      (
        #|fn bad(n : Nat) -> Path(Z, S(Z)) { (i) => bad(n)(i) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: cannot show that bad terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: with set-level cubical" {
  inspect(
    safe(
      "#extension(set-level-cubical)\n" +
      (
        #|fn[A : Type, x : A, y : A] u(p : Path(x, y), q : Path(x, y)) -> Path(p, q) { (i, j) => p(j) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    safe(
      "#extension(set-level-cubical)\n" +
      (
        #|lemma a() -> Nat === Nat { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: the switches" {
  let one = "let a : Int = 1"
  inspect(
    ext("safe, termination(off)", one),
    content=(
      #|t.mbtpp:1:18: error: termination(off) cannot be used with safe, which needs termination(on) (without safe, each check can be switched on alone)
    ),
  )
  inspect(
    ext("positivity, positivity(off)", one),
    content=(
      #|t.mbtpp:1:24: error: the extension positivity is switched both on and off
    ),
  )
  inspect(
    ext("safe, cubical", one),
    content=(
      #|ok
    ),
  )
  inspect(
    ext("safe, type-in-type(off)", one),
    content=(
      #|ok
    ),
  )
  inspect(
    ext("termination(off)", one),
    content=(
      #|ok
    ),
  )
}

///|
/// Check `src`, which imports as `@geo` a package with the interface `mbti`
/// and the source `lib`.
fn import_from(
  mbti : String,
  lib : String,
  extensions~ : Array[String]? = Some(["safe"]),
  src : String,
) -> String {
  let im : @tt.Import = {
    pkg_alias: "geo",
    path: "u/geo",
    mbti,
    extensions,
    meanings: None,
  }
  try {
    @tt.check_package([("geo.mbtpp", lib)], extensions=extensions.unwrap_or([]))
    im.meanings = Some(@tt.package_meanings(im.path))
    @tt.check_program("t.mbtpp", src, imports=[im])
  } catch {
    @tt.CheckError(msg) => return msg
  }
  "ok"
}

///|
test "safe: imports" {
  let mbti =
    #|package "u/geo"
    #|
    #|pub fn area(Int) -> Int
    #|
  let check = (extensions : Array[String]?, src : String) => {
    import_from(mbti, "pub fn area(x : Int) -> Int { x * x }", extensions~, src)
  }
  let user = "#extension(safe)\nfn f(x : Int) -> Int { @geo.area(x) }"
  inspect(
    check(Some(["safe"]), user),
    content=(
      #|ok
    ),
  )
  inspect(
    check(Some(["safe", "cubical"]), user),
    content=(
      #|t.mbtpp:1:12: error: this package and u/geo cannot be used together: u/geo is checked with cubical, which has univalence, and the other one is not, so it may use the K rule
    ),
  )
  inspect(
    check(Some([]), user),
    content=(
      #|t.mbtpp:1:12: error: a package with #extension(safe) can only import packages with #extension(safe), but u/geo is not checked with positivity(on), termination(on), purity(on), type-in-type(off), axioms(off)
    ),
  )
  inspect(
    check(Some(["positivity", "termination"]), user),
    content=(
      #|t.mbtpp:1:12: error: a package with #extension(safe) can only import packages with #extension(safe), but u/geo is not checked with purity(on), type-in-type(off), axioms(off)
    ),
  )
  inspect(
    check(None, user),
    content=(
      #|t.mbtpp:1:12: error: a package with #extension(safe) can only import packages with #extension(safe), but u/geo is a MoonBit package, which has no such checks
    ),
  )
  inspect(
    check(
      Some(["termination"]),
      "#extension(termination)\nfn f(x : Int) -> Int { @geo.area(x) }",
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    check(None, "fn f(x : Int) -> Int { @geo.area(x) }"),
    content=(
      #|ok
    ),
  )
}

///|
/// The interface of a package is not proof: `moon info` writes it from the
/// compiled code, where proofs are erased, and it may be old. A safe package
/// imports the items that are as in the source.
test "safe: an interface is compared with the source" {
  let user = (body : String) => "#extension(safe)\n" + body
  // the parameter `h` is a proof, so the interface does not have it
  inspect(
    import_from(
      (
        #|package "u/geo"
        #|
        #|pub fn pos(Int) -> Int
        #|pub fn twice(Int) -> Int
        #|
      ),
      (
        #|pub fn pos(x : Int, h : x === 1) -> Int { x }
        #|pub fn twice(x : Int) -> Int { x + x }
      ),
      user("fn f() -> Int { @geo.pos(0) }"),
    ),
    content=(
      #|t.mbtpp:2:17: error: @geo.pos cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, its type is (x : Int, h : x === 1) -> Int)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    import_from(
      (
        #|package "u/geo"
        #|
        #|pub fn pos(Int) -> Int
        #|pub fn twice(Int) -> Int
        #|
      ),
      (
        #|pub fn pos(x : Int, h : x === 1) -> Int { x }
        #|pub fn twice(x : Int) -> Int { x + x }
      ),
      user("fn f() -> Int { @geo.twice(0) }"),
    ),
    content=(
      #|ok
    ),
  )
  // an old interface: other constructors, and a function that is gone
  let old =
    #|package "u/geo"
    #|
    #|pub fn gone() -> Int
    #|
    #|pub(all) enum Shape {
    #|  Dot
    #|}
    #|
  let lib = "pub(all) enum Shape { Dot; Line(Int) }"
  inspect(
    import_from(old, lib, user("fn f() -> Int { @geo.gone() }")),
    content=(
      #|t.mbtpp:2:17: error: @geo.gone cannot be imported: the interface (.mbti) of its package does not say what it is (its source does not define it)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    import_from(
      old,
      lib,
      user("fn f(s : @geo.Shape) -> Int { match s { Dot => 0 } }"),
    ),
    content=(
      #|t.mbtpp:2:10: error: @geo.Shape cannot be imported: the interface (.mbti) of its package does not say what it is (its source has other constructors)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  let shape =
    #|package "u/geo"
    #|
    #|pub(all) enum Shape {
    #|  Dot
    #|  Line(Int)
    #|}
    #|
  inspect(
    import_from(
      shape,
      lib,
      user("fn f(s : @geo.Shape) -> Int { match s { Dot => 0; Line(n) => n } }"),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Hurkens' paradox: a proof of `False` with no recursion, no datatype and no
/// axiom, which only the universe levels reject.
test "safe: Hurkens' paradox" {
  let src =
    #|// Hurkens, A simplification of Girard's paradox
    #|fn P(X : Type) -> Type { (X) -> Prop }
    #|let U : Type = (X : Type) -> ((P(P(X))) -> X) -> P(P(X))
    #|fn tau(t : P(P(U))) -> U { (X) => (f) => (p) => t((x) => p(f(x(X)(f)))) }
    #|fn sigma(s : U) -> P(P(U)) { s(U)((t) => tau(t)) }
    #|fn delta(y : U) -> Prop { ((p : P(U)) -> (sigma(y)(p)) -> p(tau(sigma(y)))) -> False }
    #|let omega : U = tau((p) => (x : U) -> (sigma(x)(p)) -> p(x))
    #|lemma lem0(p : P(U), h : (x : U) -> (sigma(x)(p)) -> p(x)) -> p(omega) {
    #|  h(omega)((x) => h(tau(sigma(x))))
    #|}
    #|lemma lem2(d : (p : P(U)) -> (sigma(omega)(p)) -> p(tau(sigma(omega)))) -> False {
    #|  lem0(delta, (x) => (h2) => (h3) => h3(delta)(h2)((p) => h3((y) => p(tau(sigma(y))))))(d)
    #|}
    #|lemma paradox() -> False { lem2((p) => (h) => lem0((y) => p(tau(sigma(y))), h)) }
  inspect(
    ext("positivity, termination, purity, axioms(off)", src),
    content=(
      #|ok
    ),
  )
  inspect(
    ext("type-in-type(off)", src),
    content=(
      #|t.mbtpp:4:1: error: in U: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(type-in-type(off))
    ),
  )
  inspect(
    ext("safe, set-level-cubical", src),
    content=(
      #|t.mbtpp:4:1: error: in U: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// `Glue(A, ..)` is a copy of `A` where it has no sides, so it is as large.
test "safe: a glued type is as large as its base" {
  inspect(
    ext(
      "safe, cubical",
      (
        #|let Small : Type = Glue(Type, [])
        #|fn up(s : Small) -> Type { unglue(s) }
        #|fn down(t : Type) -> Small { glue([], t) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in Small: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  // univalence, in a larger universe
  inspect(
    ext(
      "safe, cubical",
      (
        #|fn[A : Type(1), B : Type(1)] ua1(e : Equiv(A, B)) -> Path(A, B) {
        #|  (i) => Glue(B, [i = i0 => (A, e), i = i1 => (B, Equiv::id(B))])
        #|}
        #|let Copy : Type(1) = Glue(Type, [])
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// An abstract type is taken for a type in the first universe, and a `mut`
/// field may change between two reads.
test "safe: abstract types and mutable fields of imports" {
  let big =
    #|package "u/geo"
    #|
    #|type Big
    #|
    #|type Box[T]
    #|
  let lib = "pub struct Big { t : Type }\npub struct Box[T] { t : T }"
  inspect(
    import_from(
      big, lib, "#extension(safe)\nfn f(b : Array[@geo.Big]) -> Int { 1 }",
    ),
    content=(
      #|t.mbtpp:2:16: error: @geo.Big cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, its type is Type(1))
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    import_from(
      big, lib, "#extension(safe)\nfn f(b : Array[@geo.Box[Int]]) -> Int { 1 }",
    ),
    content=(
      #|ok
    ),
  )
  let r =
    #|package "u/geo"
    #|
    #|pub fn set(R) -> Unit
    #|
    #|pub struct R {
    #|  mut x : Int
    #|}
    #|
  let set = "pub fn set(r : R) -> Unit { r.x = 1 }"
  let lib = "pub struct R { mut x : Int }\n" + set
  let reads = "#extension(safe)\nfn f(r : @geo.R) -> Int { r.x }"
  inspect(
    import_from(r, lib, reads),
    content=(
      #|ok
    ),
  )
  let user =
    #|#extension(safe)
    #|fn f(r : @geo.R) -> Bool {
    #|  let a = r.x
    #|  @geo.set(r)
    #|  let b = r.x
    #|  let h : a === b = Refl
    #|  true
    #|}
  inspect(
    import_from(r, lib, user),
    content=(
      #|t.mbtpp:6:21: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?863(r, a, b) === ?863(r, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  let r2 = r.replace(old="mut x", new="x")
  inspect(
    import_from(r2, lib, reads),
    content=(
      #|t.mbtpp:2:10: error: @geo.R cannot be imported: the interface (.mbti) of its package does not say what it is (its source has other `mut` fields)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: handlers, and functions with `ctl` operations" {
  inspect(
    run_ext(
      "safe",
      (
        #|effect C { ctl Get() -> Int }
        #|fn f(x : Int) -> Int!C { perform Get() + x }
        #|fn id(x : Int) -> Int { x }
        #|lemma t(x : Int) -> id(x) === x { Refl }
        #|fn g(x : Int) -> Subset {
        #|  let y = try { f(x) } catch { Get() => 1 }
        #|  { v: y, p: t(y) }
        #|}
        #|struct Subset { v : Int; p : id(v) === v }
        #|fn h(x : Int) -> Int { try { f(x) } catch { Get() => 1 } }
        #|lemma t2(x : Int) -> h(x) === h(x) { Refl }
        #|lemma t3() -> h(3) === 1 { Refl }
        #|fn main { println(g(3).v) }
      ),
    ),
    content=(
      #|1
      #|
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|effect C { ctl Get() -> Int }
        #|effect R { Ask() -> Int }
        #|fn[e] each(xs : List[Int], f : (Int) -> Unit!e) -> Unit!e { match xs { Nil => () 
        #|  Cons(x, r) => { f(x)
        #|   each(r, f) } } }
        #|suberror Bad { Bad }
        #|fn risky(x : Int) -> Int raise Bad { if x > 1 { raise Bad } else { x } }
        #|fn main {
        #|  // the arm handles its own errors
        #|  println(try { perform Ask() + 1 } catch { Ask() => resume(try { risky(5) } catch { Bad => 0 }) })
        #|  // the arm uses ordinary functions, prints, and assigns
        #|  let mut n = 0
        #|  try { each(Cons(1, Cons(2, Nil)), x => { n += perform Ask() + x }) } catch { Ask() => { println("ask")
        #|     resume(10) } }
        #|  println(n)
        #|  // a ctl try inside of a lambda of the arm
        #|  println(try { perform Get() } catch { Get() => resume(1) + resume(2) })
        #|  // a variable of the try itself
        #|  println(try { let f = () => perform Get()
        #|     f() + f() } catch { Get() => resume(4) })
        #|}
      ),
    ),
    content=(
      #|1
      #|ask
      #|ask
      #|23
      #|3
      #|8
      #|
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|effect Y { Yield(Int) -> Unit }
        #|fn each2(h : (Int) -> Unit) -> Unit { try { perform Yield(1)
        #|  perform Yield(2) } catch { Yield(x) => { h(x)
        #|  resume() } } }
        #|fn main { each2(x => println(x)) }
      ),
    ),
    content=(
      #|1
      #|2
      #|
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|effect C { ctl Get() -> Int }
        #|struct Bx { f : (Int) -> Int!C }
        #|enum L { Nl
        #| Cn((Int) -> Int!C, L) }
        #|struct G[T] { g : T }
        #|fn mk(f : (Int) -> Int!C) -> Bx { { f, } }
        #|fn sum(l : L, x : Int) -> Int!C { match l { Nl => 0
        #| Cn(f, r) => f(x) + sum(r, x) } }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|struct E[e] { h : (Int) -> Int!e }
        #|fn[e] ape(s : E[e]) -> Int!e { (s.h)(1) }
        #|fn main { println(try { let b = mk(x => perform Get() + x)
        #|   (b.f)(1) + (b.f)(2) } catch { Get() => resume(10) })
        #| println(try { sum(Cn(x => perform Get() * x, Cn(x => x, Nl)), 3) } catch { Get() => resume(1) + resume(2) })
        #| println(try { let g : G[(Int) -> Int!C] = { g: x => perform Get() - x }
        #|   (g.g)(1) } catch { Get() => resume(5) })
        #| println(try { ap(x => perform Get() + x, 4) } catch { Get() => resume(5) })
        #| println(try { ape({ h: x => perform Get() + x }) } catch { Get() => resume(5) }) }
      ),
    ),
    content=(
      #|23
      #|15
      #|4
      #|10
      #|6
      #|
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|enum AB { A
        #| B }
        #|effect C { ctl Get() -> AB }
        #|effect P { Put(() -> AB!C) -> Unit }
        #|fn main { let fs : Array[() -> AB!C] = []
        #| try { try { perform Put(() => perform Get()) } catch { Get() => () } } catch { Put(f) => { fs.push(f)
        #|  resume() } }
        #| let r = try { (fs[0])() } catch { Get() => AB::A }
        #| println(match r { A => "A"
        #|  B => "B" }) }
      ),
    ),
    content=(
      #|runtime error: an operation was performed after the `try` that handles it had ended
    ),
  )
}

///|
test "safe: reads of `mut` fields, annotated elements" {
  inspect(
    run_ext(
      "safe",
      (
        #|struct Rf[T] { mut x : T }
        #|enum Empty { }
        #|fn[T] rd(r : Rf[T]) -> T { r.x }
        #|fn main { println(rd({ x: 3 })); println([(1 : Int), 2]) }
      ),
    ),
    content=(
      #|3
      #|[1, 2]
      #|
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|struct Co { mut n : Int }
        #|trait Ctr { bump(Self) -> Unit }
        #|impl Ctr for Co with bump(self) { self.n = 1 }
        #|fn main { let c : Co = { n: 0 }
        #| c.bump()
        #| println(c.n) }
      ),
    ),
    content=(
      #|1
      #|
    ),
  )
}

///|
test "strings by characters, targets of assignments computed once" {
  inspect(
    run_ext(
      "safe",
      (
        #|fn f(xs : Array[Int]) -> Unit { for x in xs { print(x) } }
        #|fn main { for c in "a😀b" { print(c); print(",") }
        #| for i, c in "x😀y" { println((i, c)) }
        #| let mut n = 0
        #| for x in [1,2] { n += x }
        #| println(n)
        #| for i, x in [3,4] { println(i * x) }
        #| let mut ys = [1, 2]
        #| for y in ys { ys = [9]; println(y) }
        #| f([5,6])
        #| println((12345 : Nat).to_string())
        #| println((0 : Nat).to_string())
        #|}
        #|lemma t() -> (123 : Nat).to_string() === "123" { Refl }
        #|lemma t0() -> (0 : Nat).to_string() === "0" { Refl }
      ),
    ),
    content=(
      #|a,😀,b,(0, x)
      #|(1, 😀)
      #|(3, y)
      #|3
      #|0
      #|4
      #|1
      #|2
      #|5612345
      #|0
      #|
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|fn main { let a = [1, 2]
        #| let c = [0]
        #| fn nx() -> Int { c[0] = c[0] + 1
        #|  c[0] - 1 }
        #| a[nx()] += 10
        #| println(a)
        #| println(c) }
      ),
    ),
    content=(
      #|[11, 2]
      #|[1]
      #|
    ),
  )
  inspect(
    run_ext(
      "safe",
      (
        #|fn main { let m : HashMap[String, Int] = {}
        #| m["😀"] = 1
        #| println(m["😀"]) }
      ),
    ),
    content=(
      #|Some(1)
      #|
    ),
  )
}

# Higher Inductive Types

With [`#extension(cubical)`](cubical.md) a constructor of an `enum` may return a **path** between elements
of the type instead of an element. The type then has these equations built in.

```moonbit
#extension(cubical)

enum Circle {
  Base
  Loop : Path(Circle::Base, Circle::Base)
}

enum Quotient(A : Type, R : (A, A) -> Type) {
  Class(a : A)
  Equal(a : A, b : A, r : R(a, b)) : Path(Quotient::Class(a), Quotient::Class(b))
}

enum Trunc(A : Type) {
  In(a : A)
  Squash(x : Trunc(A), y : Trunc(A)) : Path(x, y)
}

enum Torus {
  Point
  LineA : Path(Torus::Point, Torus::Point)
  LineB : Path(Torus::Point, Torus::Point)
  Surface : PathP((i) => Path(Torus::LineA(i), Torus::LineA(i)), Torus::LineB, Torus::LineB)
}
```

The path may be between paths (`Surface`), and its ends may mention earlier constructors and the
arguments of this one. As an expression `Circle::Loop` is a path, so `Loop(i)` is an element of
`Circle`, and `Loop(i0)` is `Base` by definition. As for other types, strict positivity is
only checked with `positivity` (see [Safe Mode](safe.md)).

## Matching

In a pattern a path constructor takes its dimensions as further arguments. The branch must agree with
the match itself on the boundary of the constructor: a function on `Circle` is a point and a loop at
that point.

```moonbit
#extension(cubical)

enum Quotient(A : Type, R : (A, A) -> Type) {
  Class(a : A)
  Equal(a : A, b : A, r : R(a, b)) : Path(Quotient::Class(a), Quotient::Class(b))
}

fn[A : Type, R : (A, A) -> Type, B : Type] lift(f : (A) -> B, h : (a : A, b : A, R(a, b)) -> Path(f(a), f(b)), q : Quotient(A, R)) -> B {
  match q {
    Class(a) => f(a)
    Equal(a, b, r, i) => h(a, b, r)(i)
  }
}
```

If they do not agree, it is an error:

```text
fn f(c : Circle) -> Bool {
  match c {
    Base => true
    Loop(i) => false
  }
}

error: the case of Loop(i) does not agree with its boundary when i = i0:
  expected: true
  actual:   false
```

So `c is Base`, which is `false` on `Loop(i)`, is rejected too. A match on such a type must be pure: without
effects, errors, `return` or mutable variables. Its constructors are neither injective nor disjoint
(`Trunc::In(1)` and `Trunc::In(2)` are equal), so equations between them cannot be matched. `derive`
does not support path constructors.

## Example: the winding number

The loops of the circle are the integers: the successor function is an equivalence, so the circle has a
family of types that is `Z2` over `Base` and goes one up along `Loop`. Transport in it counts how often
a loop goes around.

```moonbit
#extension(cubical)

enum Circle {
  Base
  Loop : Path(Circle::Base, Circle::Base)
}

enum Z2 {
  Pos(Nat)
  NegSuc(Nat)
}

fn suc(x : Z2) -> Z2 {
  match x {
    Pos(n) => Pos(S(n))
    NegSuc(Z) => Pos(Z)
    NegSuc(S(n)) => NegSuc(n)
  }
}

fn pred(x : Z2) -> Z2 {
  match x {
    Pos(Z) => NegSuc(Z)
    Pos(S(n)) => Pos(n)
    NegSuc(n) => NegSuc(S(n))
  }
}

let suc_iso : Iso(Z2, Z2) = {
  f: suc,
  g: pred,
  right: (x) => match x {
    Pos(Z) => Path::refl
    Pos(S(_)) => Path::refl
    NegSuc(_) => Path::refl
  },
  left: (x) => match x {
    Pos(_) => Path::refl
    NegSuc(Z) => Path::refl
    NegSuc(S(_)) => Path::refl
  },
}

fn cover(c : Circle) -> Type {
  match c {
    Base => Z2
    Loop(i) => Equiv::ua(Equiv::from_iso(suc_iso))(i)
  }
}

fn winding(p : Path(Circle::Base, Circle::Base)) -> Z2 {
  transp((i) => cover(p(i)), i0, Pos(Z))
}

fn show(x : Z2) -> String {
  match x {
    Pos(n) => n.to_string()
    NegSuc(n) => "-" + S(n).to_string()
  }
}

let loop_ : Path(Circle::Base, Circle::Base) = Circle::Loop

fn main {
  println(show(winding(loop_.trans(loop_).trans(loop_))))
  println(show(winding(loop_.sym().trans(loop_.sym()))))
}
```

```text
3
-2
```

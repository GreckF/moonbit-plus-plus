# Universe Polymorphism

By default `Type : Type`, and levels mean nothing: they can be written but are not checked. With
`type-in-type(off)` (or [`safe`](safe.md)), universes have levels, as in Lean 4:

- `Type` is `Type(0)`, `Type(0) : Type(1)`, `Type(1) : Type(2)`, and so on (a number may be at most 1000);
- `Prop : Type`.

```text
let t : Type = Type
```

```text
error: in t: type mismatch
  expected: Type
  actual:   Type(1)
```

Without levels one can prove false propositions: Hurkens' paradox is a `lemma` of a dozen lines that checks.
It has no recursion and no negative datatype, so only the check of the levels rejects it.

## Level Parameters

A definition can hold for all levels. Its level parameters come after its name in `.{ }`, and can be given in
the same way where it is used:

```moonbit
#extension(type-in-type(off))

fn[A : Type(u)] id.{u}(x : A) -> A {
  x
}

fn[A] same(x : A) -> A {
  x
}

let three : Nat = id(3)
let nat : Type = id(Nat)
let nat2 : Type = id.{1}(Nat)
let nat3 : Type = same(Nat)

fn main {
  println(three)
}
```

- Levels that are not written are inferred. `[A]` (a parameter without a type) is at any level, so `same` is as
  general as `id`;
- `Type`, when written, is always `Type(0)`;
- A `suberror` has no level parameters, as `Error` does not say at which levels an error was raised.

## Level Expressions

Levels are made of numbers, level parameters, `u + 1` and `max(u, v)`. A function type is in the larger of the
universes of its argument and result; if the result is a proposition, so is the function type.

```moonbit
#extension(type-in-type(off))

fn arrow.{u, v}(A : Type(u), B : Type(v)) -> Type(max(u, v)) {
  (A) -> B
}

struct Magma.{u} {
  carrier : Type(u)
  op : (carrier, carrier) -> carrier
}

let magmas : Type(2) = Magma.{1}

enum Tree.{u}[A : Type(u)] : Type(u) {
  Leaf
  Node(Tree[A], A, Tree[A])
}

fn main {
  let f : arrow(Int, Int) = x => x + 1
  println(f(1))
}
```

## Levels of Datatypes

The types of the arguments of a constructor cannot be in a larger universe than the datatype. A GADT whose
constructors have type parameters is therefore in `Type(1)`:

```moonbit
#extension(type-in-type(off))

enum Exp : [T] -> Type(1) {
  Num(Int) : Exp[Int]
  Less(Exp[Int], Exp[Int]) : Exp[Bool]
  If[T](Exp[Bool], Exp[T], Exp[T]) : Exp[T]
}

fn[T] Exp::eval(self : Exp[T]) -> T {
  match self {
    Num(n) => n
    Less(a, b) => a.eval() < b.eval()
    If(c, t, e) => if c.eval() { t.eval() } else { e.eval() }
  }
}

fn main {
  println(Exp::If(Less(Num(1), Num(2)), Num(10), Num(20)).eval())
}
```

With `[T] -> Type` there is an error, with a hint:

```text
error: in Exp: the universe level 1 is not below 0: the constructor If takes T : Type, which is in
Type(1), so Exp cannot be in Type
hint: `enum D : .. -> Type(1)` declares a datatype of that universe
```

An `enum` or `struct` without a universe gets the lowest one that has room for all its arguments:
`struct Magma { carrier : Type; … }` is in `Type(1)`. Datatypes in `Prop` do not have this restriction, but
their proofs cannot be eliminated into data.

## No Cumulativity

As in Lean, `Nat : Type` does not mean `Nat : Type(1)`. Use a polymorphic definition, or wrap the type:

```moonbit
#extension(type-in-type(off))

enum Lift.{u, v}[A : Type(u)] : Type(max(u, v)) {
  Up(A)
}

let big : Type(1) = Lift.{0, 1}[Nat]

fn main {
  println("ok")
}
```

The only exception are propositions: a type parameter that is found from the arguments can be a proposition, as
in `id(h)` for a proof `h`. Written out, a proposition is not a `Type(u)`: `List[P]` is an error.

`Prop` itself is in `Type(0)`; in [cubical type theory](cubical.md) it is in `Type(1)`.

Levels are only used for checking. They do not affect how programs run, and are not in the compiled code.

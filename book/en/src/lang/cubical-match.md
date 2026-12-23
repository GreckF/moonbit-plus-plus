# Matching without K

Matching a proof of `x === x` with `Refl`, as [dependent matching](dependent-match.md) normally allows, says
that `Refl` is the only one (the *K rule*). In cubical type theory there may be others: `Equiv::ua` gives
two different paths from `Bool` to `Bool`. So with [`#extension(cubical)`](cubical.md) matching on
[indexed types](enum.md) is restricted, and computes on more than constructors.

## What can be matched

The indices of the type of the scrutinee must be distinct variables, or constructors applied to such, and
the variables must not occur in the parameters of the type. The usual functions on `Vector[T](n)`,
`Vector[T](S(n))` or `x === y` are fine:

```moonbit
#extension(cubical)

enum Vector[T] : Nat -> Type {
  Nil : Vector[T](Z)
  Cons[n : Nat](T, Vector[T](n)) : Vector[T](S(n))
}

fn[T, n : Nat] tail(v : Vector[T](S(n))) -> Vector[T](n) {
  match v {
    Cons(_, xs) => xs
  }
}

fn[A : Type, x : A, y : A, z : A] trans(p : x === y, q : y === z) -> x === z {
  match p {
    Refl => q
  }
}

fn[a : Nat, b : Nat] injective(p : S(a) === S(b)) -> a === b {
  match p {
    Refl => Refl
  }
}

fn[a : Nat] disjoint(p : Z === S(a)) -> Int {
  match p {}
}
```

Others are refused:

```text
fn[A : Type, x : A] uip(p : x === x) -> p === Refl {
  match p {
    Refl => Refl
  }
}

error: cannot match on a value of type x === x without the K rule: the index x is also
in its parameters. Its indices must be distinct variables or constructors applied to such;
generalize them with `match e as x in T return R`
```

When two equations have to be matched, matching the first may identify the ends of the second. Do what
does not need the second match first, and match the equations last. `derive(DecEq)` does so, but then
the type of a field cannot depend on another field.

The definitions of the Prelude that need K do not exist in these packages; using one is an error that says
so. (Today every definition of the Prelude passes.)

## transpX

A vector can be transported along a path of lengths. The result need not have the length that `Nil` and
`Cons` give, so it is a new kind of element, as in Cubical Agda: each indexed type has a further
constructor, `transpX(line, phi, x)`, which moves `x` along a line of types where only the indices vary.
It has no syntax; it appears in error messages. `transp` first moves the parameters, through the
constructors, and then puts one `transpX` on the outside; `transpX` of a line that is constant on `phi = i1`
is `x`.

A match needs no branch for it: the compiler adds one, which transports the result of matching `x` along
the same path. So functions on indexed types compute on transported values:

```moonbit
#extension(cubical)

enum Vector[T] : Nat -> Type {
  Nil : Vector[T](Z)
  Cons[n : Nat](T, Vector[T](n)) : Vector[T](S(n))
}

fn[n : Nat] sum(v : Vector[Int](n)) -> Int {
  match v {
    Nil => 0
    Cons(x, xs) => x + sum(xs)
  }
}

fn[T, n : Nat] tail(v : Vector[T](S(n))) -> Vector[T](n) {
  match v {
    Cons(_, xs) => xs
  }
}

fn plus_zero(n : Nat) -> Path(n + Z, n) {
  match n {
    Z => Path::refl
    S(m) => (i) => S(plus_zero(m)(i))
  }
}

let v : Vector[Int](3 + Z) = Cons(1, Cons(2, Cons(3, Nil)))

let w : Vector[Int](3) = transp((i) => Vector[Int](plus_zero(3)(i)), i0, v)

let computes : Path(sum(tail(w)), 5) = Path::refl

fn main {
  println(sum(w))
}
```

```text
6
```

## Injectivity

In `tail(w)` the lengths along the path are `S(..)`, and the branch for `transpX` needs the lengths of the
tail: what is under `S`. Constructors are injective, also along a path: if both ends of a path of `Nat`
are successors so is every point of it, and the predecessor of each point is defined. The checker uses
this for any path between `S(a)` and `S(b)`, also a variable one:

```moonbit
#extension(cubical)

enum Vector[T] : Nat -> Type {
  Nil : Vector[T](Z)
  Cons[n : Nat](T, Vector[T](n)) : Vector[T](S(n))
}

fn[T, n : Nat] head(v : Vector[T](S(n))) -> T {
  match v {
    Cons(x, _) => x
  }
}

fn[a : Nat, b : Nat] along(q : Path(S(a), S(b)), v : Vector[Int](a)) -> Path(head(transp((j) => Vector[Int](q(j)), i0, Cons(5, v))), 5) {
  Path::refl
}
```

The constructors of [higher inductive types](hits.md) are not injective, and an index of such a type can
only be matched when it is a variable.

A match with effects, errors or mutable variables, or guards that have them, is run as usual but does
not compute on `transpX` in types.

# Safe Mode

By default MoonBit++ is a programming language with dependent types, not a consistent logic: `Type : Type`,
endless recursion and arbitrary axioms can all be used to "prove" false propositions. **Safe mode** removes
these: in a package that uses it, a `lemma` that checks is a proof.

```moonbit
#extension(safe)

fn plus(a : Nat, b : Nat) -> Nat {
  match a {
    Z => b
    S(k) => S(plus(k, b))
  }
}

lemma plus_zero(n : Nat) -> plus(n, 0) === n {
  match n {
    Z => Refl
    S(k) => Id::cong(m => S(m), plus_zero(k))
  }
}

fn main {
  println(plus(2, 3))
}
```

`safe` can be used together with `cubical` or `set-level-cubical` (see [Cubical Type Theory](cubical.md)). It
only adds checks: what programs do and the compiled code stay the same.

## Switches

`safe` switches on all the checks below. Each can also be switched on alone, at the start of a file or in
`"mbtpp-extensions"` in `moon.pkg`:

| Switch | Check |
| --- | --- |
| `positivity` | Datatypes are strictly positive |
| `termination` | Recursion is on parts of the arguments; what may not return has a type with a value |
| `purity` | Types do not depend on values only known when the program runs |
| `type-in-type(off)` | Universes have levels, see [Universe Polymorphism](universes.md) |
| `axioms(off)` | No functions that are only declared, such as `= "%axiom"` |

```text
#extension(positivity, termination)
#extension(type-in-type(off))
```

`positivity` means `positivity(on)`. `safe` cannot be combined with a switch that relaxes a check, such as
`termination(off)`: if you want only some of the checks, leave out `safe` and switch on those. All the files
of a package share the switches.

## Strict Positivity

A datatype cannot occur to the left of an arrow in the arguments of its constructors, nor as an argument of a
type that does not use it strictly positively. The same holds for `struct`, `suberror` and the operations of
effects. What the types of the indices and the ends of path constructors mention counts too.

```text
enum Bad {
  MkBad((Bad) -> False)
}
```

```text
error: Bad is not strictly positive: the constructor MkBad takes Bad to the left of an arrow
```

## Termination

Recursive calls must be on parts of the arguments. Several functions can call each other, and the arguments
can take turns getting smaller: the checker uses the size-change principle, so the Ackermann function and
merging two lists are accepted. Local recursive functions, methods and `impl`s are checked too.
When a method of an `impl` passes that `impl` to a generic function (`b` calls `twice(self)`, and `twice` only
uses the method `a`), the checker assumes that all its methods are called, and may reject it; write the calls
in `b` itself then.

All proofs of a proposition are equal, so what is in a proof is usually not smaller than the proof. Only an
argument whose declared type is the proposition of the recursion, or is made of it (`(Nat) -> Acc(..)`,
`And(Tr, Tr)`), is a part of a proof.

With `cubical`, a part must also have a type that is a datatype in the signature of the function, not a type
variable: a path between types may say that the type of a part is the type of the whole. A parameter that the
definition of a datatype changes (`K[A]` has a field of type `K[(A) -> A]`) counts as a type variable. In a type
with path constructors, values stop being parts once a `match` says that they are equal to something (`Refl`),
as equal values can have different sizes.

Recursion on numbers (`f(n - 1)` with `n : Int`) is not accepted, as an `Int` has no "parts". Use `Nat` or a
loop, or write `#partial`:

```moonbit
#extension(safe)

#partial
fn collatz(n : Int) -> Int {
  if n <= 1 {
    0
  } else if n % 2 == 0 {
    1 + collatz(n / 2)
  } else {
    1 + collatz(3 * n + 1)
  }
}

fn main {
  println(collatz(27))
}
```

A `#partial` function runs as usual, but the type checker does not compute it, and its type must have a value
(as for `partial` in Lean). In proofs it only stands for some unknown value of that type.

`abort`, `panic` and `xs[i]` may not return either, so the type must also have a value where they are used. For
an array whose element type is unknown, use `xs.get(i)`, which returns an `Option`.

The check is about the calls that are written. A function that calls itself through a mutable field or an array
(`r.f = x => (r.f)(x)`) is accepted, and may run forever. The type checker never computes such a call, so
nothing false can be proved with it.

## Purity

A `let mut` variable, an element of an array, a mutable field or a call with effects may give another value
each time. The type checker computes with equations, so it would go wrong if types could speak of these:

```text
fn bad() -> Pair {
  let mut x = 0
  let f = () => x
  let a = f()
  x = 1
  let b = f()
  { a, b, p: Refl }     // p : a === b, but a is 0 and b is 1
}
```

In safe mode such a value is an unknown in types, a new one each time it is read. Give it a name with `let`,
and types can speak of that name:

```moonbit
#extension(safe)

struct Small {
  value : Int
  ok : (value <= 100) === true
}

fn small(xs : Array[Int], i : Int) -> Option[Small] {
  match xs.get(i) {
    None => None
    Some(x) =>
      match reflect(x <= 100) {
        IsTrue(p) => Some({ value: x, ok: p })
        IsFalse(_) => None
      }
  }
}

fn main {
  match small([7], 0) {
    Some(s) => println(s.value)
    None => println("none")
  }
}
```

- Functions with loops and `let mut` are still computed in types: `sum_to(5) === 10` is proved by `Refl`.
- If a function has a lambda that uses an outer `let mut` variable, the type checker does not compute that
  function: the type of the lambda does not say that it changes variables. The arms of effect handlers are not
  restricted.
- Each call of such a lambda, or of one that reads an array or a mutable field, gives a new unknown. The same
  holds when the lambda is in a struct, an `Option` or an array, or is passed to another function.
- In a function that takes a type with a trait bound (`fn[T : Show] f(x : T)`) or a trait object, the methods of
  the trait may read something mutable, so `let a = x.to_string()` gives a new unknown each time. The methods of
  a type that is known are computed.
- A constant that comes from such a computation (`let c = counter()`) is also unknown in types: `c` only equals
  itself.
- A match reads such a value once, so the two `x` in `match (x, f(), x) { .. }` may differ, and all the cases
  have to be written.
- Types do not compute `hash`: the interpreter and compiled programs give different hashes.
- For the same reason, there is no error when such a lambda is given to a function that takes its parameter to
  be pure: at run time, a proof of `f(()) === f(())` may then be about two different values. The type checker
  does not compute such calls, so this proves no false proposition; but in the running program, an equation
  obtained in this way need not hold.
- The length of a mutable array changes too, so a field saying "the length of `data` is `len`" cannot simply be
  proved by `Refl`.

## Imports

A safe package can only import safe packages. The checks that are on in a package must also be on in the
packages it imports; `moonpp` checks these as well. Ordinary MoonBit packages have no such checks, so a safe
package cannot import them, including those of `moonbitlang/core`:

```text
error: a package with #extension(safe) can only import packages with #extension(safe), but
moonbitlang/core/math is a MoonBit package, which has no such checks
```

What the interface (`.mbti`) says about each item of the imported package is compared with what it is in the
source, including its universe levels, the defaults of labelled parameters, and the other instances that an
`impl` uses. If they differ, the item cannot be used, and the error says why:

```text
error: bad uses @lib.W, which cannot be imported: the interface (.mbti) of its package does not say what it is
(it mentions @lib.not, which is not in the interface)
```

There are three common reasons. The interface is old: generate it again. The item mentions a private type,
function or `impl` of the package: make it public. Or the item lacks a parameter that is a proof, as proofs are
erased in the interfaces that the compiler generates: a function with such a parameter cannot be used by other
safe packages yet. If an item mentions a type of another package, import that package too, unless the type is
in `Type`: then it is an abstract type. A method that two of the imported packages define for the same type of
the Prelude cannot be used either, as its name does not say which of them it is.

A package with `cubical` and one without it cannot import each other, as univalence contradicts the K rule. All
the packages that are checked together must use the same version (directory) of a package.

When you need a MoonBit package, put the proofs and algorithms in a safe package, and import that from another
package that is not safe.

## Relation to Other Features

| Feature | In safe mode |
| --- | --- |
| [Propositions](proofs.md) | `Prop` stays impredicative. Proofs cannot be eliminated into data, including proofs inside of data |
| [Errors](errors.md) | Allowed. A function that returns a proof cannot raise errors, nor leave one uncaught. `Nat raise E` can only be the result of a function, and cannot stand for a type variable |
| [Algebraic effects](effects.md) | Allowed, and handlers are computed in types as usual; the results of operations are unknowns. A `try` that handles `ctl` operations cannot be written in a type: put it in a function |
| [async](async.md) | Allowed; the type checker never runs async functions |
| [Staging](staging.md) | Allowed; generators have to pass the checks too. What code gives that is not known is an unknown |
| [Controlled unfolding](unfolding.md) | Does not affect consistency. The checks see the definitions of opaque functions |
| [Traits](traits.md) | Allowed; recursion between `impl`s has to end too. Trait objects are in `Type(1)` |
| `derive` | Allowed; a derived method that is not structurally recursive counts as `#partial` |
| [Cubical type theory](cubical.md) | Univalence and higher inductive types are available; a datatype must be in the universes of the types of its indices, which must be in `Type` for a proposition, `Prop` is in `Type(1)`, and the types in [`PreType`](cubical.md) have no transport, so they are not indices of datatypes |
| [Set-level](set-level.md) | Allowed; the K rule is consistent with having no `Glue` |

## What Is Trusted

The checks are not machine-verified. The claim rests on the type checker itself being correct, where coverage,
effect rows and the boundaries of path constructors are only checked once; and on the axioms of the Prelude
about basic types (such as `==` agreeing with `===`) and a few recursive functions on numbers, which were
reviewed by hand. The interface (`.mbti`) of an imported package is compared with
its source, so it need not be trusted.

The design is explained in `doc/mbtpp/safe.md` in the repository.

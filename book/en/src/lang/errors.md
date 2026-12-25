# Error Handling

```moonbit
suberror DivError {
  DivError(String)
}

fn div(a : Int, b : Int) -> Int raise DivError {
  if b == 0 {
    raise DivError("division by zero")
  }
  a / b
}

fn main {
  let r = try div(10, 0) catch {
    DivError(msg) => {
      println("caught: " + msg)
      0
    }
  }
  println(r)
  println(try? div(10, 2))      // Ok(5)
}
```

- **Error types**: `suberror Name { C(…) }`, or the single-constructor shorthand
  `suberror Name(String)`.
- **Declaration**: function type `-> T raise E`; `raise` without a type means `Error` (any error).
- **Raising**: `raise e`.
- **Catching**: `try e catch { pattern => … }`. Arms match on the error's constructor; errors that
  match no arm keep propagating outward, and the enclosing function must declare them (`_ => …` catches
  the rest).
- **Checking**: a function declared with `raise E` can only raise errors of type `E`; one declared with
  `raise` can raise any. A function `(A) -> B raise E` can be used where `(A) -> B raise` is expected.
- **`try? e`**: produces a `Result[T, Error]` instead of raising.
- `fail(msg)` in the Prelude raises `Failure(msg)`.

Like functions with mutable state, functions that use `raise` and `try` are run during type
checking, and stay folded when the run cannot finish (see [Mutable State and Loops](mutation.md)).

## `catch` without `try`, and `noraise`

```moonbit
suberror Oops {
  Oops(Int)
}

fn risky(n : Int) -> Int raise Oops {
  if n < 0 {
    raise Oops(n)
  } else {
    n * 2
  }
}

fn safe(n : Int) -> Int {
  risky(n) catch {
    Oops(k) => k
  }
}

fn describe(n : Int) -> String {
  try risky(n) catch {
    Oops(k) if k < -5 => "very bad"
    _ => "bad"
  } noraise {
    v => "ok \{v}"
  }
}

fn main {
  println(safe(-3))
  println(describe(4))
  println(describe(-9))
}
```

- `e catch { … }` is the same as `try e catch { … }`; `catch` must be on the same line as `e`.
- `noraise { pattern => … }` handles the result when no error was raised. Errors raised in the
  `catch` and `noraise` arms are not caught by the same `try`.
- `catch` arms can use or-patterns, `as` and guards. In `cubical`, their patterns cannot look into a value
  of a type with path constructors or indices; catch it as a variable, and `match` on that in the arm.

## Errors as values of the logic

During type checking, a call that raises an error computes to the value `raise e`. It can be written in
types, compared and caught by `try`, so you can prove when a function raises and when it does not:

```moonbit
suberror Empty

fn head(xs : List[Int]) -> Int raise Empty {
  match xs {
    Nil => raise Empty
    Cons(x, _) => x
  }
}

fn const0(x : Int) -> Int { 0 }

lemma head_nil() -> head(Nil) === raise Empty { Refl }

lemma head_ok(x : Int, xs : List[Int]) ->
  (try { head(Cons(x, xs)); true } catch { _ => false }) === true { Refl }

// as at run time, the error of the argument comes first
lemma strict() -> const0(head(Nil)) === raise Empty { Refl }

enum Void {}

// an error is not a value: this equation cannot hold
lemma not_zero(p : head(Nil) === 0) -> Void { match p {} }

fn main {
  println(try { const0(head(Nil)) } catch { Empty => -1 })
}
```

The rules follow call-by-value evaluation at run time:

- A `match` on `raise e`, passing it as an explicit argument to a function or a constructor, and
  `let x = raise e` are all `raise e`. A function body does not run before the call, so `(x) => raise e`
  is a value. Implicit arguments are values and do not propagate errors.
- A function is only unfolded when its arguments are known not to raise. In `const0(head(xs))`, `xs`
  is a variable, so whether `head(xs)` raises is unknown: the call is not unfolded, and
  `const0(head(xs)) === 0` cannot be proved by `Refl`. Variables always stand for values, so
  `const0(x) === 0` can.
- A call of a variable `u : () -> Int raise E`, of a field or of a trait method may raise until it is known
  which function it is, so `try { let _ = u(); 1 } catch { _ => 0 }` is not equal to `1`.
- `raise e` differs from every constructor and literal; `raise e1` equals `raise e2` exactly when `e1`
  equals `e2`.
- Raising calls and `raise e` can only be written in types, as in the statement
  `head(Nil) === raise Empty` of a lemma. A proof itself is a pure term and cannot call a raising
  function, so no error can be built in a proof, and errors do not make the logic inconsistent.
- The parameters of a lemma (implicit ones included) stand for values: when a lemma is used,
  unification does not infer its implicit arguments as terms that may raise, or a lemma about values
  could be applied to errors; the same goes for implicit arguments that are written. A constructor's own
  implicit arguments (other than the parameters of its datatype) are values too, as a match takes them
  out. The implicit arguments of types, the parameters of the datatype in a constructor, and the implicit arguments
  of `Id::sym`, `Id::trans`, `Id::cong` and `Id::subst` have no such restriction: these hold for every term.
- The explicit arguments of a type propagate errors as those of a function do: `D(raise e)` is `raise e` for every
  datatype `D`. So a value of the type `D(f(x))` cannot be matched on if `f(x)` may raise; after `let y = f(x)`, `y`
  is a value. An equation is the exception: `x === y` says that both sides have the same value, or raise the same error.
- A function that returns a proof (a type in `Prop`) cannot declare `raise`: proofs are erased at run
  time, and the error would be lost with them.
- The argument of `raise` is the whole expression: `raise Empty === x` is `raise (Empty === x)`; write
  `(raise Empty) === x`.

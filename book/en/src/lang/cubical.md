# Cubical Type Theory

By default an equation `a === b` is a proposition: all its proofs are equal, and nothing more can be
said about them. *Cubical type theory* replaces this by **paths**: an equality of `a` and `b` is a
function from an interval that is `a` at one end and `b` at the other. Function extensionality is
then a definition, equivalent types are equal (univalence, which computes), and types can be defined
with their equations (quotients, circles). It is an extension that a package switches on.

```moonbit
#extension(cubical)

fn[A : Type, B : Type, f : (A) -> B, g : (A) -> B] funext(h : (x : A) -> Path(f(x), g(x))) -> Path(f, g) {
  (i) => (x) => h(x)(i)
}

fn[A : Type, x : A, y : A] reverse(p : Path(x, y)) -> Path(y, x) {
  (i) => p(!i)
}
```

## Switching it on

`#extension(cubical)` at the top of a file, before its declarations, switches the extension on for the
whole package. Or list it in the `moon.pkg` of the package (for a `moon.pkg.json`, the field
`"mbtpp-extensions"`):

```text
options(
  "mbtpp-extensions": [ "cubical" ],
)
```

In such a package:

- proofs are not irrelevant: two elements of a `Prop` are not equal by definition;
- pattern matching does not use the K rule (see [Matching without K](cubical-match.md));
- a function that takes functions has no implicit effect variable: write `fn[e] each(f : (Int) -> Unit!e) -> Unit!e`
  if `f` may have effects (see [Algebraic Effects](effects.md)), because the lambda given for `f` may be
  a path, and paths have none;
- programs that use transport or composition compute on types. `moonpp run` and `test` run them with the
  type checker, which is slow; `moonpp build` and `run --compiled` compile them with types as values (see
  [Compiling to MoonBit](../interop/compile.md#cubical-type-theory)), which is much faster. The others are
  run and compiled as usual.

`#extension(set-level-cubical)` is a variant where equality proofs are unique again, see
[Set-Level Cubical Type Theory](set-level.md).

## The interval and paths

The interval `I` has the ends `i0` and `i1` and the operations `i && j` (minimum), `i || j` (maximum) and
`!i` (reversal), which satisfy the laws of a de Morgan algebra by definition. (`i && !i` is not `i0`.) A
variable `i : I` is a *dimension*; it cannot be matched on.

| Type | Elements |
| --- | --- |
| `Path(x, y)` | `(i) => e`, where `e` is `x` at `i0` and `y` at `i1` |
| `PathP((i) => A, x, y)` | the same in a line of types: `x : A` at `i0`, `y : A` at `i1` |

A path is applied like a function: `p(i)`. `p(i0)` is `x` and `p(i1)` is `y` by definition. `h(x, i)` is
`h(x)(i)`.

The Prelude has the usual lemmas:

| Lemma | Type |
| --- | --- |
| `Path::refl` | `Path(x, x)` |
| `p.sym()`, `p.trans(q)` | symmetry, transitivity |
| `p.cong(f)`, `p.congd(f)` | `Path(f(x), f(y))`, and for a dependent `f` a `PathP` |
| `Path::funext(h)` | `Path(f, g)` |
| `p.subst(motive, px)` | `motive(y)` from `px : motive(x)` |
| `p.j(motive, d)` | path induction |
| `transport(p, x)` | `B` from `p : Path(A, B)` and `x : A` |
| `Path::from_id(p)`, `Path::to_id(p)` | between `x === y` and `Path(x, y)` |

`IsProp(A)`, `IsSet(A)` and `Contr(A)` say that `A` has at most one element, that its equality proofs are
unique, and that it has exactly one element, up to paths.

## Transport and composition

`transp((i) => A, phi, x)` moves `x` from `A` at `i0` to `A` at `i1`. Where `phi` is `i1` it is the identity,
and there `A` must be constant; usually `phi` is `i0`. It computes by the form of `A`:

```moonbit
#extension(cubical)

fn[A : Type, B : Type] through(p : Path(A, B), f : (A) -> A, x : A) -> (B, (B) -> B, Int) {
  transp((i) => (p(i), (p(i)) -> p(i), Int), i0, (x, f, 3))
}

fn[A : Type, B : Type] third(p : Path(A, B), f : (A) -> A, x : A) -> Path(through(p, f, x).2, 3) {
  (_) => 3
}
```

A *system* `[face => e, ..]` is an element that is only defined on some faces: a face is a condition on
dimensions such as `i = i0`, `i = i0 && j = i1` or `i = i0 || i = i1`. Clauses must agree where they
overlap. Its type is `Partial(phi, A)`, `phi` being the faces: `i || !i` for the two clauses
`i = i0`, `i = i1`.

`hcomp((j) => [face => side, ..], base)` closes an open box: `base` is the bottom, the sides are lines in
`j` which start at `base`, and the result is the lid.

```moonbit
#extension(cubical)

fn[A : Type, x : A, y : A, z : A] trans(p : Path(x, y), q : Path(y, z)) -> Path(x, z) {
  (i) => hcomp((j) => [i = i0 => x, i = i1 => q(j)], p(i))
}

fn[A : Type, x : A, y : A] trans_refl(p : Path(x, y)) -> Path(p, trans(p, Path::refl)) {
  (j) => (i) => hfill((_) => [i = i0 => x, i = i1 => y], p(i), j)
}
```

| Operation | Meaning |
| --- | --- |
| `hcomp((j) => [..], base)` | composition |
| `hfill((j) => [..], base, j)` | the inside of the box: `base` at `j = i0`, the lid at `j = i1` |
| `comp((j) => A, (j) => [..], base)` | composition in a line of types |
| `fill((j) => A, (j) => [..], base, j)` | its filler |
| `Extension(A, phi, u)` | the elements of `A` that are `u : Partial(phi, A)` on `phi`; made with `inS(x)`, used with `outS(x)` |

The interval `I`, `IsOne(phi)`, `Partial(phi, A)`, `Extension(..)` and the function types made of them have no
transport or composition: they are in `PreType`, not in `Type`. A function that returns such a type is written
`fn P(i : I) -> PreType { .. }`. In [safe mode](safe.md) they cannot be used where transport is needed: in
paths, `transp`, `hcomp`, the fields and the indices of datatypes, and the result of a match on a higher
inductive type or on a type with indices. `PreType` itself can only be the result of a function: it is not
the type of a parameter or of a field, and it is not in `PreType`.

Without a type annotation, the type of the composition is that of `base`; `hcomp[A](..)` gives it.

## Glue and univalence

A function is an equivalence if all its fibres are contractible. `Equiv(A, B)` has the fields `f` and
`is_equiv`; the usual way to make one is from two inverse functions, with `Equiv::from_iso`.

`Glue(A, [face => (T, e), ..])`, with `e : Equiv(T, A)`, is a type that is `T` on the face and `A` elsewhere,
glued along `e`. Its elements are made with `glue([face => t, ..], a)`, where `a` is `e.f(t)` on the
face, and `unglue(g)` gives `a`. With it, an equivalence is made into a path of types:

```moonbit
#extension(cubical)

fn[A : Type, B : Type] ua(e : Equiv(A, B)) -> Path(A, B) {
  (i) => Glue(B, [i = i0 => (A, e), i = i1 => (B, Equiv::id(B))])
}

fn univalence(A : Type, B : Type) -> Equiv(Path(A, B), Equiv(A, B)) {
  Equiv::univalence(A, B)
}

let swap : Iso(Bool, Bool) = {
  f: (b) => not(b),
  g: (b) => not(b),
  right: (b) => match b { true => (_) => true; false => (_) => false },
  left: (b) => match b { true => (_) => true; false => (_) => false },
}

fn main {
  let p : Path(Bool, Bool) = ua(Equiv::from_iso(swap))
  println(transport(p, true))
  println(transport(p.trans(p), true))
  println(transport((i) => List[p(i)], Cons(true, Cons(false, Nil))))
}
```

```text
false
true
Cons(false, Cons(true, Nil))
```

Univalence is not an axiom here: `Equiv::univalence` is proved in the Prelude from `Glue`, and transport
along `Equiv::ua(e)` applies `e`.

| Prelude | Type |
| --- | --- |
| `Equiv::id(A)` | `Equiv(A, A)` |
| `Equiv::from_iso(s)` | `Equiv(A, B)` from `s : Iso(A, B)` |
| `Equiv::from_path(p)` | `Equiv(A, B)` from `p : Path(A, B)` |
| `Equiv::ua(e)` | `Path(A, B)` from `e : Equiv(A, B)` |
| `Equiv::ua_beta(e, x)` | `Path(transport(Equiv::ua(e), x), e.f(x))` |
| `Equiv::ext(d, e, h)` | `Path(d, e)` from `h : Path(d.f, e.f)` |
| `Equiv::univalence(A, B)` | `Equiv(Path(A, B), Equiv(A, B))` |

## More examples

These programs can be opened in the Playground:

| Example | What it does |
| --- | --- |
| [cubical_circle](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_circle) | the loops of the circle are the integers: the whole proof (encode-decode) |
| [cubical_torus](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_torus) | the torus is the product of two circles; every case is `refl` |
| [cubical_multiset](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_multiset) | finite multisets: lists without an order, which functions have to respect |
| [cubical_binary](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_binary) | binary and unary numbers are equal; addition and its laws are moved over |
| [cubical_sets](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_sets) | set-level: the integers as a quotient, and unique proofs of equations |

# Traits

```moonbit
trait Shape {
  area(Self) -> Int
  name(Self) -> String
}

trait Solid : Shape {                          // supertrait
  volume(Self, Int) -> Int
}

struct Square {
  side : Int
}

impl Shape for Square with area(self) { self.side * self.side }
impl Shape for Square with name(self) { "square" }
impl Solid for Square with volume(self, depth) { self.area() * depth }

fn[S : Shape] describe(s : S) -> String {
  "\{s.name()} with area \{s.area()}"
}

fn[S : Solid] describe_solid(s : S) -> String {
  describe(s) + ", volume \{s.volume(2)}"     // supertrait methods are available
}

fn main {
  let sq : Square = { side: 2 }
  println(describe_solid(sq))
}
```

- **Declaration**: `trait Name : Super1 + Super2 { method(param types) -> result }`. The first
  parameter of a method is usually `Self`. Generic methods are written `fn[T] m(…)`.
- **Implementation**: `impl Tr for T with m(params) { … }`, one per method. Generic instances:
  `impl[T : Show] Show for Array[T] with to_string(self) { … }`. A type implements a trait once, so
  the impls of the Prelude (such as `Eq for Int`) cannot be written again; for another one, wrap the type
  in a `struct`.
- **Bounds**: `fn[T : Tr]`; multiple bounds are written `[T : Eq + Show]`.
- **Calls**: `x.m()` or `Tr::m(x)`.
- **Instance search**: the instances for bounds are filled in by the checker. It first looks at
  local bounds (and their supertraits), then at global instances (including generic instances).

### Bounds and implicit parameters

`[T : Add]` and `[n : Nat]` are written the same way; they are told apart by the name to the right
of the colon:

- If the right side is a trait (or several traits joined by `+`), this is a **bound**: `T` is a
  type (its kind is determined by the trait's `Self`: `Type` for `Add`, `[T] -> Type` for
  `Monad`), and each trait adds an instance parameter that the checker fills in automatically.
  Read it as "a type `T` that implements `Add`".
- If the right side is a type, this is an ordinary **implicit parameter**: `n` is a value of type
  `Nat`, as in `fn[T, n : Nat] Vector::head(…)`.

Traits and types share one namespace and cannot have the same name, so there is no ambiguity. Note:

- This rule applies only inside `[...]`. An explicit parameter `(x : Add)` is an error, because
  `Add` is a trait, not a type; for "any value implementing a trait", use a trait object `&Tr` (see
  [Trait objects](trait-objects.md); `Add` itself cannot be a trait object).
- Local names take precedence: if an enclosing parameter has the same name as a trait, the right
  side of the colon refers to that parameter.
- Multiple bounds must have the same kind (the kind of `T` is taken from the first trait);
  `[M : Monad + Show]` is an error.

## Default methods

A method declared with `= _` in a trait has a default implementation, given by
`impl Tr with m(…) { … }` (without `for`); an instance that does not implement it uses the default.
`impl Tr for T` may implement no method at all.

```moonbit
trait Describe {
  name(Self) -> String
  describe(Self) -> String = _
}

impl Describe with describe(self) {
  "<" + self.name() + ">"
}

struct Dog {
  age : Int
}

impl Describe for Dog with name(_) {
  "dog"
}

fn main {
  let d : Dog = { age: 3 }
  println(d.describe())
}
```

## Traits in the Prelude

| Trait | Methods | MoonBit trait and method |
| --- | --- | --- |
| `Show` | `to_string(Self) -> String` | `Show` (`to_string`) |
| `Eq` | `op_equal(Self, Self) -> Bool` (`==`) | `Eq` (`equal`) |
| `Compare : Eq` | `compare(Self, Self) -> Int` | `Compare` (`compare`) |
| `Add`, `Sub`, `Mul`, `Div`, `Mod` | `op_add` etc. (`+ - * / %`) | `Add` (`add`) etc. |
| `Neg` | `op_neg(Self) -> Self` (unary `-`) | `Neg` (`neg`) |
| `Default` | `default() -> Self`, called as `Default::default()` | `Default` (`default`) |
| `BitAnd`, `BitOr`, `BitXOr` | `op_land` etc. (`& \| ^`) | `BitAnd` (`land`) etc. |
| `Shl`, `Shr` | `op_shl(Self, Int) -> Self` etc. (`<<`, `>>`) | `Shl` (`shl`) etc. |
| `Hash` | `hash(Self) -> Int` | `Hash` (compiled impls define `hash_combine`) |
| `ToJson` | `to_json(Self) -> Json` | `ToJson` (`to_json`) |
| `Monad` | see [Higher-Kinded Traits and Monads](monad.md) | none |

`Json` is MoonBit's `Json` type, opaque in MoonBit++: MoonBit code (imported `@json` functions,
`derive(ToJson)`) makes and uses its values, and `json.stringify()` gives the text. `FromJson` of
`@json` and `Debug` of `@debug` are traits of imported packages (available once these packages
are imported); see derive below.

`Hash` values differ between the interpreter and compiled programs (which use MoonBit's hashes).

`println` requires `Show`. Except for `Monad`, these traits are MoonBit's own traits: in the
compiled program, the instances for `#mbt` types (types marked `#mbt` that stand for MoonBit
types, see [#mbt types and traits](../interop/mbt-types.md)) are real MoonBit impls (e.g.
`impl Eq for Shape with equal(a0, a1)`), so MoonBit code can print, compare and sort these
values; a `#mbt fn` with these bounds (`fn[T : Show + Eq]`) compiles to a MoonBit function with
the same bounds. Instances for other types are only used inside MoonBit++ (MoonBit already has
the instances for `Int`, `String`, etc.).

## derive

Write `derive(Show, Eq, Compare)` after an enum or a struct and the checker generates the
instances:

```moonbit
enum Tree[T] {
  Leaf
  Node(Tree[T], T, Tree[T])
} derive(Show, Eq, Compare)

struct Point {
  x : Int
  y : Int
} derive(Show, Eq)

fn main {
  let t : Tree[Int] = Node(Leaf, 1, Leaf)
  println(t)                      // Node(Leaf, 1, Leaf)
  println(t == t)                 // true
  println(Leaf.compare(t))        // -1
  let p : Point = { x: 1, y: 2 }
  println(p)                      // {x: 1, y: 2}
}
```

- `Show`: constructors as `C(x, y)`, structs as `{x: 1, y: 2}`, fields with their own
  `to_string`.
- `Eq`: the same constructor with equal fields.
- `Compare`: by constructor, in declaration order, then by fields from left to right. `Compare`
  needs `Eq`, so write `derive(Eq, Compare)`.
- `Hash`: the position of the constructor and the hashes of the fields.
- `DecEq`: `deq` on the fields one by one, with a proof when equal (see [Decidable
  equality](equality.md#decidable-equality)); it also derives `Eq`.
- `ToJson`, `FromJson`, `Debug`: derived by MoonBit itself, so the type must be `#mbt`; the
  generated MoonBit declaration has `derive(ToJson, @json.FromJson, Debug)` and the MoonBit++
  instances call these MoonBit methods (so they run in compiled programs only). `FromJson` needs
  `moonbitlang/core/json` among the imports, and the `Debug` instance `moonbitlang/core/debug`
  (without it, `Debug` is derived on the MoonBit side only). The format is MoonBit's: `Rgb(1, 2, 3)`
  is `["Rgb",1,2,3]`, a struct is an object.
- Type parameters get the same bound: `enum Tree[T] derive(Eq)` generates
  `impl[T : Eq] Eq for Tree[T]`.
- Only types with type parameters alone are supported: indexed types, enums whose constructors
  have a return type (GADTs) and structs with explicit parameters are not.
- If the type of a field has no instance of the trait, the error is reported on the line of the
  `derive`.

See [examples/derive.mbtpp](https://github.com/GreckF/moonbit-plus-plus/blob/main/examples/derive.mbtpp) for
a complete example.

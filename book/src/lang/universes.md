# 宇宙多态

默认情况下 `Type : Type`，层级不起作用：可以写，但不检查。打开 `type-in-type(off)`（或
[`safe`](safe.md)）后，宇宙有层级，与 Lean 4 相同：

- `Type` 即 `Type(0)`，`Type(0) : Type(1)`，`Type(1) : Type(2)`，依此类推（写出的数最大是 1000）；
- `Prop : Type`。

```text
let t : Type = Type
```

```text
error: in t: type mismatch
  expected: Type
  actual:   Type(1)
```

没有层级时可以证明假命题：Hurkens 悖论用十几行就能写成一个通过检查的 `lemma`，它不用递归，也不用负的
数据类型，只有层级检查能拒绝它。

## 层级参数

定义可以对所有层级成立。层级参数写在名字后面的 `.{ }` 中，使用时也可以这样给出：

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

- 不写层级时，检查器自己推断。`[A]`（没有写类型的参数）在任意层级，所以 `same` 与 `id` 一样通用；
- 明确写出的 `Type` 总是 `Type(0)`；
- `suberror` 不能有层级参数，因为 `Error` 中没有错误抛出时的层级。

## 层级表达式

层级由数、层级参数、`u + 1` 和 `max(u, v)` 构成。函数类型在参数与结果中较大的那个宇宙里；结果是命题时，
函数类型也是命题。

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

## 数据类型的层级

构造子参数的类型所在的宇宙不能高于数据类型自己的宇宙。构造子带类型参数的 GADT 因此在 `Type(1)` 中：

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

写成 `[T] -> Type` 时会报错，并给出提示：

```text
error: in Exp: the universe level 1 is not below 0: the constructor If takes T : Type, which is in
Type(1), so Exp cannot be in Type
hint: `enum D : .. -> Type(1)` declares a datatype of that universe
```

没有写宇宙的 `enum` 和 `struct` 取能容纳所有参数的最低一层：`struct Magma { carrier : Type; … }` 在
`Type(1)` 中。`Prop` 中的数据类型没有这个限制，但它的证明不能消去到数据。

## 没有累积性

与 Lean 相同，`Nat : Type` 并不表示 `Nat : Type(1)`。需要时用多态的定义，或包一层：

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

唯一的例外是命题：由实参推断出的类型参数可以是命题，例如 `h` 是证明时的 `id(h)`。明确写出时，命题不能当作
`Type(u)` 使用：`List[P]` 是错误。

`Prop` 本身在 `Type(0)` 中；在[立方类型论](cubical.md)中它在 `Type(1)` 中。

层级只用于检查。它们不影响运行，也不出现在编译出的代码中。

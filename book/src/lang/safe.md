# 安全模式

默认情况下，MoonBit++ 是一门带依赖类型的编程语言，而不是一个可靠的逻辑：`Type : Type`、无限递归、任意的
公理都可以用来“证明”假命题。**安全模式**去掉这些来源：在打开它的包里，一个检查通过的 `lemma` 就是一个
证明。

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

`safe` 可以与 `cubical` 或 `set-level-cubical` 一起用（见[立方类型论](cubical.md)）。它只增加检查，
不改变程序的运行结果，也不改变编译出的代码。

## 开关

`safe` 打开下面的全部检查。每一项也可以单独打开，写在文件开头，或写在 `moon.pkg` 的
`"mbtpp-extensions"` 里：

| 开关 | 检查 |
| --- | --- |
| `positivity` | 数据类型严格正 |
| `termination` | 递归在参数的一部分上进行；可能不返回的表达式，类型必须有值 |
| `purity` | 类型不依赖运行时才知道的值 |
| `type-in-type(off)` | 宇宙有层级，见[宇宙多态](universes.md) |
| `axioms(off)` | 不能用 `= "%axiom"` 等只有声明的函数 |

```text
#extension(positivity, termination)
#extension(type-in-type(off))
```

`positivity` 即 `positivity(on)`。`safe` 与放松某一项的开关（如 `termination(off)`）不能同时出现：
只想要一部分检查时，不写 `safe`，单独打开那几项。同一个包的所有文件共用这些开关。

## 严格正性

数据类型不能出现在自己的构造子参数的箭头左边，也不能作为不严格正的类型的参数。这对 `struct`、`suberror`
和效应的操作同样适用。类型的索引和路径构造子的两端也算在内。

```text
enum Bad {
  MkBad((Bad) -> False)
}
```

```text
error: Bad is not strictly positive: the constructor MkBad takes Bad to the left of an arrow
```

## 终止性

递归调用必须在参数的一部分上进行。多个函数可以互相调用，几个参数可以轮流变小：检查器使用
size-change 原理，所以 Ackermann 函数和归并都能通过。局部递归函数、方法和 `impl` 也在检查范围内。
`impl` 的方法把 `impl` 自己传给泛型函数（在 `b` 中调用 `twice(self)`，而 `twice` 只用到方法 `a`）时，检查器
认为所有方法都会被调用，可能因此拒绝；这时把用到的方法直接写在 `b` 里。

一个命题的证明都相等，所以证明的一部分通常不比整个证明小。只有声明的类型就是正在递归的命题（或者由它构成，如
`(Nat) -> Acc(..)`、`And(Tr, Tr)`）的参数，才算证明的“一部分”。

在 `cubical` 中，“一部分”的类型还必须在函数签名中就是数据类型，不能是类型变量：类型之间的路径可以说明一部分的
类型就是整体的类型。如果数据类型的定义改变自己的参数（`K[A]` 的字段的类型是 `K[(A) -> A]`），这个参数也当作类型变量。
在有路径构造子的类型中，`match` 得知两个值相等之后（`Refl`），它们不再算“一部分”：相等的值大小可以不同。

在数上递归（`f(n - 1)`，`n : Int`）不会被接受，因为 `Int` 没有“部分”。可以改用 `Nat` 或循环，或者写
`#partial`：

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

`#partial` 函数照常运行，但类型检查器不计算它，它的类型还必须有值（与 Lean 的 `partial` 相同）。
于是它在证明里只代表那个类型的某个未知的值。

`abort`、`panic`、`xs[i]` 也可能不返回，因此使用它们的地方，类型也必须有值。对元素类型未知的数组，用
`xs.get(i)`，它返回 `Option`。

检查的是写出来的调用。通过可变字段或数组调用自己的函数（`r.f = x => (r.f)(x)`）可以通过，运行时可能不终止。
类型检查器从不计算这样的调用，所以不能用它证明假命题。

## 纯粹性

`let mut` 变量、数组的元素、可变字段、有效应的调用，每次得到的值可能不同。类型检查器却按等式计算，
如果允许类型谈论它们，就会出错：

```text
fn bad() -> Pair {
  let mut x = 0
  let f = () => x
  let a = f()
  x = 1
  let b = f()
  { a, b, p: Refl }     // p : a === b，但 a 是 0，b 是 1
}
```

在安全模式中，这样的值在类型里是一个未知数，每读一次就是一个新的未知数。用 `let` 给它一个名字，
类型就可以谈论这个名字：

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

- 带循环和 `let mut` 的函数仍然可以在类型里计算，例如 `sum_to(5) === 10` 可以用 `Refl` 证明。
- 函数里如果有 lambda 使用了外层的 `let mut` 变量，类型检查器就不计算这个函数：从 lambda 的类型看不出
  它会改变变量。效应处理器的分支不受此限制。
- 这样的 lambda，以及读取数组或可变字段的 lambda，每次调用的结果都是一个新的未知数。把 lambda 放进结构体、
  `Option` 或数组，或者作为实参传给别的函数，也是如此。
- 函数带有 trait 约束的类型参数（`fn[T : Show] f(x : T)`）或 trait 对象时，它的方法可能读取可变的内容，所以
  `let a = x.to_string()` 每次得到新的未知数。类型已知时，方法仍然可以计算。
- 由这样的计算得到的常量（`let c = counter()`）在类型中也是未知数，`c` 只等于它自己。
- 匹配这样的值时，值只读取一次，所以 `match (x, f(), x) { .. }` 中的两个 `x` 不一定相同，需要写出所有情形。
- 类型中不计算 `hash`：解释器与编译后的程序给出的哈希不同。
- 同样的原因，把这样的 lambda 传给一个假定参数是纯函数的函数时，不会报错：`f(()) === f(())` 的证明在运行时
  可能对应两个不同的值。类型检查器不计算这样的调用，所以这不能证明假命题；但在运行的程序中，由此得到的等式
  不一定成立。
- 可变数组的长度也会变，所以“`data` 的长度是 `len`”这样的字段不能直接用 `Refl` 证明。

## 导入

安全的包只能导入安全的包。打开了某几项检查的包，它导入的包也必须打开这几项；`moonpp` 会把它们一起检查。
普通的 MoonBit 包没有这些检查，所以安全的包不能导入它们，包括 `moonbitlang/core` 中的包：

```text
error: a package with #extension(safe) can only import packages with #extension(safe), but
moonbitlang/core/math is a MoonBit package, which has no such checks
```

导入的包的每一项，从接口（`.mbti`）读出的含义都要与源码中的比较，包括宇宙层级、标签参数的默认值和 `impl` 用到的
其他实例。不同的项不能使用，错误会说明原因：

```text
error: bad uses @lib.W, which cannot be imported: the interface (.mbti) of its package does not say what it is
(it mentions @lib.not, which is not in the interface)
```

常见的原因有三种：接口是旧的，重新生成即可；它提到包的私有类型、函数或 `impl`，把它们改成公开的；它少了一个是证明的
参数，因为编译器生成的接口里证明已经擦除，带有这种参数的函数目前不能被其他安全的包使用。提到另一个包的类型时，要
一起导入那个包，除非那个类型在 `Type` 中，这时它是抽象类型。两个导入的包给 Prelude 的同一个类型定义了同名的方法时，名字
不能说明是哪一个，所以也不能使用。

打开了 `cubical` 的包与没有打开的包不能互相导入，因为泛等公理与 K 规则矛盾。一起检查的包，用到同一个包时必须是
同一个版本（目录）。

需要用到 MoonBit 包时，把证明和算法放在安全的包里，由另一个不安全的包导入它。

## 与其他特性的关系

| 特性 | 在安全模式中 |
| --- | --- |
| [命题](proofs.md) | `Prop` 仍是非直谓的。证明不能消去到数据，包括作为数据一部分的证明 |
| [错误](errors.md) | 允许。返回证明的函数不能抛出错误，也不能有未捕获的错误。`Nat raise E` 只能是函数的结果，不能代入类型变量 |
| [代数效应](effects.md) | 允许，处理器在类型里照常计算；操作的结果是未知数。类型中不能直接写处理 `ctl` 操作的 `try`，要放进函数 |
| [async](async.md) | 允许；类型检查器从不运行 async 函数 |
| [分阶段元编程](staging.md) | 允许；生成器也要通过这些检查。未知的代码运行的结果是未知数 |
| [受控展开](unfolding.md) | 不影响可靠性。这些检查会看不透明函数的定义 |
| [trait](traits.md) | 允许；`impl` 之间的递归也要终止。trait 对象在 `Type(1)` 中 |
| `derive` | 允许；生成的方法若不是结构递归，就当作 `#partial` |
| [立方类型论](cubical.md) | 泛等公理、高阶归纳类型都可用；数据类型必须在它的索引类型的宇宙中，命题的索引类型必须在 `Type` 中，`Prop` 在 `Type(1)` 中，[`PreType`](cubical.md) 中的类型不能传输，也不能作数据类型的索引 |
| [集合层面](set-level.md) | 允许；K 规则与没有 `Glue` 是一致的 |

## 可信的部分

这些检查没有经过机器验证。结论依赖于类型检查器本身的正确性，其中覆盖检查、效应行和路径构造子的边界只检查
一次；此外还依赖 Prelude 中关于基本类型的公理（如 `==` 与 `===` 一致）和几个人工审查过的数值递归函数。
对于导入的包，接口（`.mbti`）
与源码比较，不必相信它。

设计理由见仓库中的 `doc/mbtpp/safe.md`。

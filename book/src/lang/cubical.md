# 立方类型论

默认情况下，等式 `a === b` 是命题：它的所有证明都相等，除此之外没有更多信息。**立方类型论**（cubical
type theory）把它换成**路径**：`a` 与 `b` 的相等是一个从区间出发的函数，在一端是 `a`，在另一端是
`b`。于是函数外延性只是一个定义，等价的类型相等（泛等公理，而且可以计算），还可以连同等式一起定义
类型（商类型、圆）。它是一个需要在包中打开的扩展。

```moonbit
#extension(cubical)

fn[A : Type, B : Type, f : (A) -> B, g : (A) -> B] funext(h : (x : A) -> Path(f(x), g(x))) -> Path(f, g) {
  (i) => (x) => h(x)(i)
}

fn[A : Type, x : A, y : A] reverse(p : Path(x, y)) -> Path(y, x) {
  (i) => p(!i)
}
```

## 打开扩展

在文件开头、所有声明之前写 `#extension(cubical)`，就为整个包打开这个扩展。也可以写在包的 `moon.pkg`
中（`moon.pkg.json` 中是 `"mbtpp-extensions"` 字段）：

```text
options(
  "mbtpp-extensions": [ "cubical" ],
)
```

在这样的包中：

- 证明不再无关：`Prop` 的两个元素不再按定义相等；
- 模式匹配不使用 K 规则（见[不用 K 的匹配](cubical-match.md)）；
- 以函数为参数的函数没有隐式的效应变量：如果 `f` 可以有效应，要写出
  `fn[e] each(f : (Int) -> Unit!e) -> Unit!e`（见[代数效应](effects.md)），因为传给 `f` 的 lambda
  可能是路径，而路径没有效应；
- 用到传输或复合的程序要对类型计算。`moonpp run`、`test` 用类型检查器运行它们，比较慢；`moonpp build`、
  `run --compiled` 把类型作为值来编译（见[编译到 MoonBit](../interop/compile.md#立方类型论)），快得多。
  其他程序照常运行和编译。

`#extension(set-level-cubical)` 是等式证明重新唯一的变体，见[集合层面的立方类型论](set-level.md)。

## 区间与路径

区间 `I` 有两个端点 `i0`、`i1` 和运算 `i && j`（最小值）、`i || j`（最大值）、`!i`（反向），它们按定义满足
de Morgan 代数的定律（`i && !i` 不是 `i0`）。变量 `i : I` 称为一个**维度**，不能对它做匹配。

| 类型 | 元素 |
| --- | --- |
| `Path(x, y)` | `(i) => e`，其中 `e` 在 `i0` 处是 `x`，在 `i1` 处是 `y` |
| `PathP((i) => A, x, y)` | 同上，但类型也沿路径变化：`x` 属于 `i0` 处的 `A`，`y` 属于 `i1` 处的 `A` |

路径像函数一样应用：`p(i)`。按定义 `p(i0)` 就是 `x`，`p(i1)` 就是 `y`。`h(x, i)` 即 `h(x)(i)`。

Prelude 提供常用的引理：

| 引理 | 类型 |
| --- | --- |
| `Path::refl` | `Path(x, x)` |
| `p.sym()`, `p.trans(q)` | 对称、传递 |
| `p.cong(f)`, `p.congd(f)` | `Path(f(x), f(y))`；`f` 是依赖函数时是 `PathP` |
| `Path::funext(h)` | `Path(f, g)` |
| `p.subst(motive, px)` | 由 `px : motive(x)` 得到 `motive(y)` |
| `p.j(motive, d)` | 路径归纳 |
| `transport(p, x)` | 由 `p : Path(A, B)` 和 `x : A` 得到 `B` |
| `Path::from_id(p)`, `Path::to_id(p)` | `x === y` 与 `Path(x, y)` 互相转换 |

`IsProp(A)`、`IsSet(A)`、`Contr(A)` 分别表示：在路径意义下，`A` 至多有一个元素、`A` 的相等证明唯一、
`A` 恰好有一个元素。

## 传输与复合

`transp((i) => A, phi, x)` 把 `x` 从 `i0` 处的 `A` 移到 `i1` 处的 `A`。在 `phi` 为 `i1` 的地方它是恒等，
那里 `A` 必须是常值的；通常 `phi` 是 `i0`。它按 `A` 的形状计算：

```moonbit
#extension(cubical)

fn[A : Type, B : Type] through(p : Path(A, B), f : (A) -> A, x : A) -> (B, (B) -> B, Int) {
  transp((i) => (p(i), (p(i)) -> p(i), Int), i0, (x, f, 3))
}

fn[A : Type, B : Type] third(p : Path(A, B), f : (A) -> A, x : A) -> Path(through(p, f, x).2, 3) {
  (_) => 3
}
```

**系统** `[面 => e, ..]` 是只在某些面上有定义的元素；面是关于维度的条件，如 `i = i0`、
`i = i0 && j = i1`、`i = i0 || i = i1`。子句在重叠处必须一致。它的类型是 `Partial(phi, A)`，`phi`
表示有定义的面：两个子句 `i = i0`、`i = i1` 对应 `i || !i`。

`hcomp((j) => [面 => 侧边, ..], base)` 给一个敞口的盒子加盖：`base` 是底面，侧边是沿 `j` 的线，从
`base` 出发，结果是盒盖。

```moonbit
#extension(cubical)

fn[A : Type, x : A, y : A, z : A] trans(p : Path(x, y), q : Path(y, z)) -> Path(x, z) {
  (i) => hcomp((j) => [i = i0 => x, i = i1 => q(j)], p(i))
}

fn[A : Type, x : A, y : A] trans_refl(p : Path(x, y)) -> Path(p, trans(p, Path::refl)) {
  (j) => (i) => hfill((_) => [i = i0 => x, i = i1 => y], p(i), j)
}
```

| 运算 | 含义 |
| --- | --- |
| `hcomp((j) => [..], base)` | 复合 |
| `hfill((j) => [..], base, j)` | 盒子的内部：`j = i0` 处是 `base`，`j = i1` 处是盒盖 |
| `comp((j) => A, (j) => [..], base)` | 沿一族类型的复合 |
| `fill((j) => A, (j) => [..], base, j)` | 它的填充 |
| `Extension(A, phi, u)` | `A` 中在 `phi` 上等于 `u : Partial(phi, A)` 的元素；用 `inS(x)` 构造，用 `outS(x)` 取出 |

区间 `I`、`IsOne(phi)`、`Partial(phi, A)`、`Extension(..)` 和由它们构成的函数类型没有传输和复合，它们在
`PreType` 中，而不是 `Type` 中。返回这种类型的函数写作 `fn P(i : I) -> PreType { .. }`。在
[安全模式](safe.md)中，它们不能用在需要传输的地方：路径、`transp`、`hcomp`、数据类型的字段和索引，以及对高阶归纳类型
或带索引的类型的匹配的结果。`PreType` 本身只能是函数的结果，不能是参数或字段的类型，也不在 `PreType` 中。

没有类型标注时，复合的类型就是 `base` 的类型；也可以写 `hcomp[A](..)` 给出。

## Glue 与泛等公理

如果一个函数的所有纤维都可缩，它就是等价。`Equiv(A, B)` 有字段 `f` 和 `is_equiv`；通常用
`Equiv::from_iso` 从一对互逆的函数构造。

`Glue(A, [面 => (T, e), ..])`（`e : Equiv(T, A)`）是一个类型：在面上是 `T`，其余地方是 `A`，沿 `e` 粘合。
它的元素用 `glue([面 => t, ..], a)` 构造，其中 `a` 在面上是 `e.f(t)`；`unglue(g)` 取出 `a`。用它可以把
等价变成类型之间的路径：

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

泛等在这里不是公理：`Equiv::univalence` 在 Prelude 中由 `Glue` 证明，沿 `Equiv::ua(e)` 传输就是应用 `e`。

| Prelude | 类型 |
| --- | --- |
| `Equiv::id(A)` | `Equiv(A, A)` |
| `Equiv::from_iso(s)` | 由 `s : Iso(A, B)` 得到 `Equiv(A, B)` |
| `Equiv::from_path(p)` | 由 `p : Path(A, B)` 得到 `Equiv(A, B)` |
| `Equiv::ua(e)` | 由 `e : Equiv(A, B)` 得到 `Path(A, B)` |
| `Equiv::ua_beta(e, x)` | `Path(transport(Equiv::ua(e), x), e.f(x))` |
| `Equiv::ext(d, e, h)` | 由 `h : Path(d.f, e.f)` 得到 `Path(d, e)` |
| `Equiv::univalence(A, B)` | `Equiv(Path(A, B), Equiv(A, B))` |

## 更多例子

这些完整的程序可以在 Playground 中打开：

| 例子 | 内容 |
| --- | --- |
| [cubical_circle](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_circle) | 圆的回路就是整数：基本群的完整证明（encode-decode） |
| [cubical_torus](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_torus) | 环面等于两个圆的乘积，每个分支都是 `refl` |
| [cubical_multiset](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_multiset) | 有限多重集合：不考虑顺序的列表，函数必须保持这一点 |
| [cubical_binary](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_binary) | 二进制数与一元数相等，把加法和它的定律搬过去 |
| [cubical_sets](https://greckf.github.io/moonbit-plus-plus/playground.html#example=cubical_sets) | 集合层面：作为商类型的整数，唯一的等式证明 |

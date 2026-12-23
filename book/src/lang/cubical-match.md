# 不用 K 的匹配

[依赖匹配](dependent-match.md)通常允许用 `Refl` 匹配 `x === x` 的证明，这等于说 `Refl` 是唯一的证明（**K
规则**）。立方类型论中可以有别的证明：`Equiv::ua` 给出了从 `Bool` 到 `Bool` 的两条不同的路径。所以打开
[`#extension(cubical)`](cubical.md) 后，对[索引类型](enum.md)的匹配有限制，并且不只在构造子上计算。

## 什么可以匹配

被匹配值的类型中，索引必须是互不相同的变量，或者作用在这样的变量上的构造子，而且这些变量不能出现在类型
的参数中。`Vector[T](n)`、`Vector[T](S(n))`、`x === y` 上的常见函数都没有问题：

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

其他的会被拒绝：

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

要匹配两个等式时，匹配第一个之后，第二个等式的两端可能变得相同。先做不需要第二个匹配的事，最后再匹配
这些等式。`derive(DecEq)` 就是这样做的，因此字段的类型不能依赖别的字段。

Prelude 中需要 K 的定义在这些包中不存在，使用它们时报错会说明原因。（目前 Prelude 的所有定义都能通过。）

## transpX

向量可以沿长度之间的路径传输。结果的长度不一定是 `Nil`、`Cons` 给出的形式，所以它是一种新的元素，做法与
Cubical Agda 相同：每个索引类型都多一个构造子 `transpX(line, phi, x)`，它把 `x` 沿一族只有索引变化的类型
移动。它没有语法，只会出现在错误信息中。`transp` 先把参数的变化推进构造子内部，再在最外层放一个
`transpX`；在 `phi = i1` 处（那里这族类型必须是常值的），`transpX` 就是 `x`。

匹配不需要为它写分支：编译器会补上，它把匹配 `x` 的结果沿同一条路径传输。所以索引类型上的函数在传输过
的值上也能计算：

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

## 单射性

在 `tail(w)` 中，路径上的长度都是 `S(..)`，而 `transpX` 的分支需要尾部的长度，也就是 `S` 里面的部分。构造子
是单射，沿路径也是：如果一条 `Nat` 中的路径两端都是后继，那么它的每个点都是，每个点的前驱都有定义。
检查器对 `S(a)` 与 `S(b)` 之间的任何路径都使用这一点，包括作为变量的路径：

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

[高阶归纳类型](hits.md)的构造子不是单射；这种类型的索引只有是变量时才能匹配。

带有效应、错误或可变变量的匹配照常运行，但在类型中不会对 `transpX` 计算。

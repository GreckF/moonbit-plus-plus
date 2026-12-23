# 高阶归纳类型

打开 [`#extension(cubical)`](cubical.md) 后，`enum` 的构造子可以不返回该类型的元素，而返回元素之间的
**路径**：类型自带这些等式。

```moonbit
#extension(cubical)

enum Circle {
  Base
  Loop : Path(Circle::Base, Circle::Base)
}

enum Quotient(A : Type, R : (A, A) -> Type) {
  Class(a : A)
  Equal(a : A, b : A, r : R(a, b)) : Path(Quotient::Class(a), Quotient::Class(b))
}

enum Trunc(A : Type) {
  In(a : A)
  Squash(x : Trunc(A), y : Trunc(A)) : Path(x, y)
}

enum Torus {
  Point
  LineA : Path(Torus::Point, Torus::Point)
  LineB : Path(Torus::Point, Torus::Point)
  Surface : PathP((i) => Path(Torus::LineA(i), Torus::LineA(i)), Torus::LineB, Torus::LineB)
}
```

路径可以是路径之间的路径（`Surface`），端点可以用到前面的构造子和这个构造子自己的参数。作为表达式，
`Circle::Loop` 是一条路径，所以 `Loop(i)` 是 `Circle` 的元素，而 `Loop(i0)` 按定义就是 `Base`。与其他类型
一样，只在打开 `positivity` 时检查严格正性（见[安全模式](safe.md)）。

## 匹配

在模式中，路径构造子把维度作为额外的参数。它的分支在构造子的边界上必须与整个匹配一致：`Circle` 上的
函数就是一个点和这个点上的一条回路。

```moonbit
#extension(cubical)

enum Quotient(A : Type, R : (A, A) -> Type) {
  Class(a : A)
  Equal(a : A, b : A, r : R(a, b)) : Path(Quotient::Class(a), Quotient::Class(b))
}

fn[A : Type, R : (A, A) -> Type, B : Type] lift(f : (A) -> B, h : (a : A, b : A, R(a, b)) -> Path(f(a), f(b)), q : Quotient(A, R)) -> B {
  match q {
    Class(a) => f(a)
    Equal(a, b, r, i) => h(a, b, r)(i)
  }
}
```

如果不一致，就会报错：

```text
fn f(c : Circle) -> Bool {
  match c {
    Base => true
    Loop(i) => false
  }
}

error: the case of Loop(i) does not agree with its boundary when i = i0:
  expected: true
  actual:   false
```

所以 `c is Base`（它在 `Loop(i)` 上是 `false`）也会被拒绝。对这种类型的匹配必须是纯的：没有效应、错误、
`return` 和可变变量。它的构造子既不是单射也不互斥（`Trunc::In(1)` 与 `Trunc::In(2)` 相等），所以不能匹配
它们之间的等式。`derive` 不支持路径构造子。

## 例子：环绕数

圆的回路就是整数：后继函数是等价，所以圆上有一族类型，在 `Base` 处是 `Z2`，沿 `Loop` 走一圈就加一。
在这族类型中传输，就数出了一条回路绕了几圈。

```moonbit
#extension(cubical)

enum Circle {
  Base
  Loop : Path(Circle::Base, Circle::Base)
}

enum Z2 {
  Pos(Nat)
  NegSuc(Nat)
}

fn suc(x : Z2) -> Z2 {
  match x {
    Pos(n) => Pos(S(n))
    NegSuc(Z) => Pos(Z)
    NegSuc(S(n)) => NegSuc(n)
  }
}

fn pred(x : Z2) -> Z2 {
  match x {
    Pos(Z) => NegSuc(Z)
    Pos(S(n)) => Pos(n)
    NegSuc(n) => NegSuc(S(n))
  }
}

let suc_iso : Iso(Z2, Z2) = {
  f: suc,
  g: pred,
  right: (x) => match x {
    Pos(Z) => Path::refl
    Pos(S(_)) => Path::refl
    NegSuc(_) => Path::refl
  },
  left: (x) => match x {
    Pos(_) => Path::refl
    NegSuc(Z) => Path::refl
    NegSuc(S(_)) => Path::refl
  },
}

fn cover(c : Circle) -> Type {
  match c {
    Base => Z2
    Loop(i) => Equiv::ua(Equiv::from_iso(suc_iso))(i)
  }
}

fn winding(p : Path(Circle::Base, Circle::Base)) -> Z2 {
  transp((i) => cover(p(i)), i0, Pos(Z))
}

fn show(x : Z2) -> String {
  match x {
    Pos(n) => n.to_string()
    NegSuc(n) => "-" + S(n).to_string()
  }
}

let loop_ : Path(Circle::Base, Circle::Base) = Circle::Loop

fn main {
  println(show(winding(loop_.trans(loop_).trans(loop_))))
  println(show(winding(loop_.sym().trans(loop_.sym()))))
}
```

```text
3
-2
```

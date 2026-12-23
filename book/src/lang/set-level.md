# 集合层面的立方类型论

`#extension(set-level-cubical)` 适合想要函数外延性和商类型、但不需要泛等公理的人。它基于 XTT（Sterling、
Angiuli、Gratzer 的“Bishop 集合的立方语言”）：[立方类型论](cubical.md)的路径，加上**边界分离**（boundary
separation）。两个元素如果在一个维度的两端都一致，就**按定义**相等，所以端点相同的任意两条路径都相等：

```moonbit
#extension(set-level-cubical)

fn[A : Type, x : A, y : A] unique(p : Path(x, y), q : Path(x, y)) -> p === q {
  Refl
}

fn[A : Type, x : A, y : A, z : A, w : A] assoc(p : Path(x, y), q : Path(y, z), r : Path(z, w)) -> p.trans(q).trans(r) === p.trans(q.trans(r)) {
  Refl
}

fn[A : Type, B : Type, f : (A) -> B, g : (A) -> B] funext(h : (x : A) -> Path(f(x), g(x))) -> Path(f, g) {
  (i) => (x) => h(x)(i)
}
```

## 与 cubical 的区别

| | `cubical` | `set-level-cubical` |
| --- | --- | --- |
| 端点相同的两条路径 | 可以不同 | 按定义相等 |
| 沿两端相等的类型族的 `transp` | 与恒等相差一条路径 | 按定义是恒等 |
| 使用 K 的匹配 | 拒绝 | 允许 |
| `Glue`、泛等公理 | 有 | 没有：它与路径的唯一性矛盾 |
| 高阶归纳类型 | 有 | 有，但所有类型都是集合 |

两者中 `Prop` 的证明都不按定义无关。一个包不能同时使用两个扩展。不用 `Glue` 和 K 的代码在两者中含义
相同。

```moonbit
#extension(set-level-cubical)

fn[A : Type, x : A] k(p : x === x) -> p === Refl {
  match p {
    Refl => Refl
  }
}

fn[A : Type] regular(x : A) -> transp((_) => A, i0, x) === x {
  Refl
}

enum Quotient(A : Type, R : (A, A) -> Type) {
  Class(a : A)
  Equal(a : A, b : A, r : R(a, b)) : Path(Quotient::Class(a), Quotient::Class(b))
}

fn[A : Type, R : (A, A) -> Type] effective_set(x : Quotient(A, R), y : Quotient(A, R), p : Path(x, y), q : Path(x, y)) -> Path(p, q) {
  Path::uip(p, q)
}
```

商类型的路径不需要额外的构造子就是唯一的，所以它上面的函数只需要保持关系。

区间仍是立方类型论的区间，有 `&&`、`||` 和 `!`。（论文中的 XTT 没有这些运算，也没有高阶归纳类型，
没有把 K 规则作为匹配的规则。）

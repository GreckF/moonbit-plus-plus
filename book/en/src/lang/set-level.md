# Set-Level Cubical Type Theory

`#extension(set-level-cubical)` is for those who want function extensionality and quotients but no
univalence. It is based on XTT, "a cubical language for Bishop sets" by Sterling, Angiuli and Gratzer:
the paths of [cubical type theory](cubical.md) with **boundary separation**. Two elements that agree at
both ends of a dimension are equal *by definition*, so any two paths with the same ends are:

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

## Differences from cubical

| | `cubical` | `set-level-cubical` |
| --- | --- | --- |
| two paths with the same ends | may differ | equal by definition |
| `transp` along a line with equal ends | equal to the identity up to a path | the identity by definition |
| matching with K | refused | allowed |
| `Glue`, univalence | yes | no: it contradicts the uniqueness of paths |
| higher inductive types | yes | yes, but all types are sets |

Proofs of a `Prop` are not irrelevant by definition in either. Both extensions cannot be used in one
package. What does not use `Glue` or K means the same in both.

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

Since the paths of a quotient are unique without adding a constructor for it, functions on it only need to
respect the relation.

The interval is still that of cubical type theory, with `&&`, `||` and `!`. (The XTT of the paper has none
of these operations, and has neither higher inductive types nor the K rule as a principle of matching.)

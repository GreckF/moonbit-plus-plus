///|
/// `cubical` refutes the K rule, which the other packages have.
test "safe, attack: imports with and without the K rule" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn d0(Nat) -> Nat
            #|
            #|pub fn d1(Nat) -> Nat
            #|
            #|
            #|
            #|pub type S1
            #|
            #|pub struct W {
            #|  base : S1
            #|  fam : (S1) -> Type
            #|  lo : base === base
            #|  x : fam(base)
            #|  y : fam(base)
            #|  q : Id::subst(lo, fam, x) === y
            #|  ne : (x === y) -> False
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|pub fn d0(n : Nat) -> Nat { n }
            #|pub fn d1(n : Nat) -> Nat { n }
            #|enum S1 { Base; Loop : Path(S1::Base, S1::Base) }
            #|let not_iso : Iso(Bool, Bool) = { f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => (_) => true; false => (_) => false }, left: (b) => match b { true => (_) => true; false => (_) => false } }
            #|let not_path : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(not_iso))
            #|fn cover(x : S1) -> Type { match x { Base => Bool; Loop(i) => not_path(i) } }
            #|pub struct W { base : S1; fam : (S1) -> Type; lo : base === base; x : fam(base); y : fam(base); q : Id::subst(lo, fam, x) === y; ne : (x === y) -> False }
            #|fn tf(e : true === false) -> False { match e { } }
            #|pub let f : Option[W] = Some({ base: Base, fam: cover, lo: Path::to_id((i) => Loop(i)), x: true, y: false, q: Refl, ne: (e) => tf(e) })
          ),
        ),
      ],
      exts=a => if a == "" { ["safe"] } else { ["safe", "cubical"] },
      (
        #|lemma k(w : @lib.W) -> true === false {
        #| go(w.base, w.fam, w.lo, w.x, w.y, w.q, w.ne) }
        #|lemma go(b : @lib.S1, fam : (@lib.S1) -> Type, l : b === b, x : fam(b), y : fam(b), q : Id::subst(l, fam, x) === y, ne : (x === y) -> False) -> true === false { match ne(match l { Refl => q }) { } }
        #|struct B { p : true === false }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: k(w) })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:1:12: error: this package and u/geo/lib cannot be used together: u/geo/lib is checked with cubical, which has univalence, and the other one is not, so it may use the K rule
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct W {
            #|  k : (A : Type, x : A, y : A, P : (A) -> Type, p : x === y, q : x === y, u : P(x)) -> Id::subst(p, P, u) === Id::subst(q, P, u)
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|pub struct W { k : (A : Type, x : A, y : A, P : (A) -> Type, p : x === y, q : x === y, u : P(x)) -> Id::subst(p, P, u) === Id::subst(q, P, u) }
            #|lemma kk(A : Type, x : A, y : A, P : (A) -> Type, p : x === y, q : x === y, u : P(x)) -> Id::subst(p, P, u) === Id::subst(q, P, u) { match p { Refl => match q { Refl => Refl } } }
            #|pub let f : Option[W] = Some({ k: (A, x, y, P, p, q, u) => kk(A, x, y, P, p, q, u) })
          ),
        ),
      ],
      exts=a => if a == "" { ["safe", "cubical"] } else { ["safe"] },
      (
        #|enum S1 { Base; Loop : Path(S1::Base, S1::Base) }
        #|let not_iso : Iso(Bool, Bool) = { f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => (_) => true; false => (_) => false }, left: (b) => match b { true => (_) => true; false => (_) => false } }
        #|let not_path : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(not_iso))
        #|fn cover(x : S1) -> Type { match x { Base => Bool; Loop(i) => not_path(i) } }
        #|let l : (S1::Base === S1::Base) = Path::to_id((i) => Loop(i))
        #|struct B { p : false === true }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: (w.k)(S1, S1::Base, S1::Base, cover, l, Refl, true) })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:1:12: error: this package and u/geo/lib cannot be used together: this one is checked with cubical, which has univalence, and the other one is not, so it may use the K rule
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn d0(Nat) -> Nat
            #|
            #|pub fn d1(Nat) -> Nat
            #|
            #|
            #|
            #|pub type S1
            #|
            #|pub struct W {
            #|  base : S1
            #|  fam : (S1) -> Type
            #|  lo : base === base
            #|  x : fam(base)
            #|  y : fam(base)
            #|  q : Id::subst(lo, fam, x) === y
            #|  ne : (x === y) -> False
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|pub fn d0(n : Nat) -> Nat { n }
            #|pub fn d1(n : Nat) -> Nat { n }
            #|enum S1 { Base; Loop : Path(S1::Base, S1::Base) }
            #|let not_iso : Iso(Bool, Bool) = { f: (b) => not(b), g: (b) => not(b), right: (b) => match b { true => (_) => true; false => (_) => false }, left: (b) => match b { true => (_) => true; false => (_) => false } }
            #|let not_path : Path(Bool, Bool) = Equiv::ua(Equiv::from_iso(not_iso))
            #|fn cover(x : S1) -> Type { match x { Base => Bool; Loop(i) => not_path(i) } }
            #|pub struct W { base : S1; fam : (S1) -> Type; lo : base === base; x : fam(base); y : fam(base); q : Id::subst(lo, fam, x) === y; ne : (x === y) -> False }
            #|fn tf(e : true === false) -> False { match e { } }
            #|pub let f : Option[W] = Some({ base: Base, fam: cover, lo: Path::to_id((i) => Loop(i)), x: true, y: false, q: Refl, ne: (e) => tf(e) })
          ),
        ),
      ],
      exts=a => {
        if a == "" {
          ["safe", "set-level-cubical"]
        } else {
          ["safe", "cubical"]
        }
      },
      (
        #|lemma k(w : @lib.W) -> true === false {
        #| go(w.base, w.fam, w.lo, w.x, w.y, w.q, w.ne) }
        #|lemma go(b : @lib.S1, fam : (@lib.S1) -> Type, l : b === b, x : fam(b), y : fam(b), q : Id::subst(l, fam, x) === y, ne : (x === y) -> False) -> true === false { match ne(match l { Refl => q }) { } }
        #|struct B { p : true === false }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: k(w) })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:1:12: error: this package and u/geo/lib cannot be used together: u/geo/lib is checked with cubical, which has univalence, and the other one is not, so it may use the K rule
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn f(Nat) -> Nat
            #|
            #|pub fn g(Nat) -> Nat
            #|
            #|pub struct W {
            #|  fam : (S1) -> Type
            #|}
            #|
            #|pub type S1
          ),
          (
            #|pub fn f(n : Nat) -> Nat { n }
            #|pub fn g(n : Nat) -> Nat { n }
            #|pub enum S1 { Base; Loop : Path(S1::Base, S1::Base) }
            #|let lp : Path(S1::Base, S1::Base) = (i) => Loop(i)
            #|pub struct W { fam : (S1) -> Type }
          ),
        ),
      ],
      exts=_ => ["safe", "cubical"],
      (
        #|let x : Nat = @lib.f(2)
        #|let y : Option[@lib.W] = None
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The importer takes the levels of the parameters of an abstract type to be
/// any levels.
test "safe, attack: levels of abstract types of interfaces" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub type T[A]
            #|
            #|pub enum Small.{u}(a : Type(u)) : Prop {
            #|  MkS(b : Type, up : (a) -> b, down : (b) -> a, inv : (x : a) -> down(up(x)) === x)
            #|}
            #|
            #|pub struct W[A] {
            #|  t : T[A]
            #|  s : Small(A)
            #|}
            #|
            #|pub fn[A] mk(x : A) -> Option[W[A]]
          ),
          (
            #|struct T[A : Type] { v : A }
            #|pub enum Small.{u}(a : Type(u)) : Prop { MkS(b : Type, up : (a) -> b, down : (b) -> a, inv : (x : a) -> down(up(x)) === x) }
            #|pub struct W[A] { t : T[A]; s : Small(A) }
            #|pub fn[A] mk(x : A) -> Option[W[A]] { Some({ t: { v: x }, s: MkS(A, (y) => y, (y) => y, (y) => Refl) }) }
          ),
        ),
      ],
      (
        #|struct R { c : Type; up : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) -> c; down : (c) -> (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop; inv : (x : (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) -> down(up(x)) === x }
        #|fn tau(r : R, t : ((r.c) -> Prop) -> Prop) -> r.c { (r.up)((X) => (f) => (p) => t((x) => p(f((r.down)(x)(X)(f))))) }
        #|fn sigma(r : R, s : r.c) -> ((r.c) -> Prop) -> Prop { (r.down)(s)(r.c)((t) => tau(r, t)) }
        #|fn omega(r : R) -> r.c { tau(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x)) }
        #|fn delta(r : R, y : r.c) -> Prop { ((p : (r.c) -> Prop) -> (sigma(r, y)(p)) -> p(tau(r, sigma(r, y)))) -> False }
        #|lemma st(r : R, t : ((r.c) -> Prop) -> Prop, p : (r.c) -> Prop) -> sigma(r, tau(r, t))(p) === t((b) => p(tau(r, sigma(r, b)))) {
        #|  Id::cong((u : (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) => u(r.c)((t) => tau(r, t))(p), (r.inv)((X) => (f) => (p) => t((x) => p(f((r.down)(x)(X)(f))))))
        #|}
        #|lemma cast(A : Prop, B : Prop, e : A === B, a : A) -> B { match e { Refl => a } }
        #|lemma castr(A : Prop, B : Prop, e : A === B, b : B) -> A { match e { Refl => b } }
        #|lemma lem0(r : R, p : (r.c) -> Prop, h : (x : r.c) -> (sigma(r, x)(p)) -> p(x)) -> p(omega(r)) {
        #|  h(omega(r))(castr(sigma(r, omega(r))(p), (x : r.c) -> (sigma(r, x)((b) => p(tau(r, sigma(r, b))))) -> p(tau(r, sigma(r, x))), st(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x), p),
        #|    (x) => (k) => h(tau(r, sigma(r, x)))(castr(sigma(r, tau(r, sigma(r, x)))(p), sigma(r, x)((b) => p(tau(r, sigma(r, b)))), st(r, sigma(r, x), p), k))))
        #|}
        #|lemma lem2(r : R, d : (p : (r.c) -> Prop) -> (sigma(r, omega(r))(p)) -> p(tau(r, sigma(r, omega(r))))) -> False {
        #|  lem0(r, (y) => delta(r, y), (x) => (h2) => (h3) => h3((y) => delta(r, y))(h2)((p) => (h) => h3((y) => p(tau(r, sigma(r, y))))(cast(sigma(r, tau(r, sigma(r, x)))(p), sigma(r, x)((b) => p(tau(r, sigma(r, b)))), st(r, sigma(r, x), p), h))))(d)
        #|}
        #|lemma paradox(r : R) -> False {
        #|  lem2(r, (p) => (h) => lem0(r, (y) => p(tau(r, sigma(r, y))), cast(sigma(r, omega(r))(p), (x : r.c) -> (sigma(r, x)((b) => p(tau(r, sigma(r, b))))) -> p(tau(r, sigma(r, x))), st(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x), p), h)))
        #|}
        #|struct B { p : False }
        #|fn conv(s : @lib.Small((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> B { { p: match s { @lib.Small::MkS(c, up, down, inv) => paradox({ c, up, down, inv }) } } }
        #|let bad : Option[B] = match @lib.mk((X : Type) => (f : (((X) -> Prop) -> Prop) -> X) => (p : (X) -> Prop) => False) { Some(w) => Some(conv(w.s))
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:24:1: error: in bad: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub type T[A, B]
            #|
            #|pub enum Small.{u, v}(z : Type(u), a : Type(v)) : Prop {
            #|  MkS(b : Type(u), up : (a) -> b, down : (b) -> a, inv : (x : a) -> down(up(x)) === x)
            #|}
            #|
            #|pub struct W[Z, A] {
            #|  t : T[Z, A]
            #|  s : Small(Z, A)
            #|}
            #|
            #|pub fn[Z, A] mk(z : Z, x : A) -> Option[W[Z, A]]
          ),
          (
            #|enum Same.{u}(a : Type(u), b : Type(u)) { Sm }
            #|struct T[A, B] { s : Same(A, B) }
            #|pub enum Small.{u, v}(z : Type(u), a : Type(v)) : Prop { MkS(b : Type(u), up : (a) -> b, down : (b) -> a, inv : (x : a) -> down(up(x)) === x) }
            #|pub struct W[Z, A] { t : T[Z, A]; s : Small(Z, A) }
            #|pub fn[Z, A] mk(z : Z, x : A) -> Option[W[Z, A]] { Some({ t: { s: Sm }, s: MkS(A, (y) => y, (y) => y, (y) => Refl) }) }
          ),
        ),
      ],
      (
        #|struct R { c : Type; up : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) -> c; down : (c) -> (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop; inv : (x : (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) -> down(up(x)) === x }
        #|fn tau(r : R, t : ((r.c) -> Prop) -> Prop) -> r.c { (r.up)((X) => (f) => (p) => t((x) => p(f((r.down)(x)(X)(f))))) }
        #|fn sigma(r : R, s : r.c) -> ((r.c) -> Prop) -> Prop { (r.down)(s)(r.c)((t) => tau(r, t)) }
        #|fn omega(r : R) -> r.c { tau(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x)) }
        #|fn delta(r : R, y : r.c) -> Prop { ((p : (r.c) -> Prop) -> (sigma(r, y)(p)) -> p(tau(r, sigma(r, y)))) -> False }
        #|lemma st(r : R, t : ((r.c) -> Prop) -> Prop, p : (r.c) -> Prop) -> sigma(r, tau(r, t))(p) === t((b) => p(tau(r, sigma(r, b)))) {
        #|  Id::cong((u : (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) => u(r.c)((t) => tau(r, t))(p), (r.inv)((X) => (f) => (p) => t((x) => p(f((r.down)(x)(X)(f))))))
        #|}
        #|lemma cast(A : Prop, B : Prop, e : A === B, a : A) -> B { match e { Refl => a } }
        #|lemma castr(A : Prop, B : Prop, e : A === B, b : B) -> A { match e { Refl => b } }
        #|lemma lem0(r : R, p : (r.c) -> Prop, h : (x : r.c) -> (sigma(r, x)(p)) -> p(x)) -> p(omega(r)) {
        #|  h(omega(r))(castr(sigma(r, omega(r))(p), (x : r.c) -> (sigma(r, x)((b) => p(tau(r, sigma(r, b))))) -> p(tau(r, sigma(r, x))), st(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x), p),
        #|    (x) => (k) => h(tau(r, sigma(r, x)))(castr(sigma(r, tau(r, sigma(r, x)))(p), sigma(r, x)((b) => p(tau(r, sigma(r, b)))), st(r, sigma(r, x), p), k))))
        #|}
        #|lemma lem2(r : R, d : (p : (r.c) -> Prop) -> (sigma(r, omega(r))(p)) -> p(tau(r, sigma(r, omega(r))))) -> False {
        #|  lem0(r, (y) => delta(r, y), (x) => (h2) => (h3) => h3((y) => delta(r, y))(h2)((p) => (h) => h3((y) => p(tau(r, sigma(r, y))))(cast(sigma(r, tau(r, sigma(r, x)))(p), sigma(r, x)((b) => p(tau(r, sigma(r, b)))), st(r, sigma(r, x), p), h))))(d)
        #|}
        #|lemma paradox(r : R) -> False {
        #|  lem2(r, (p) => (h) => lem0(r, (y) => p(tau(r, sigma(r, y))), cast(sigma(r, omega(r))(p), (x : r.c) -> (sigma(r, x)((b) => p(tau(r, sigma(r, b))))) -> p(tau(r, sigma(r, x))), st(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x), p), h)))
        #|}
        #|struct B { p : False }
        #|fn conv(s : @lib.Small(Nat, (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> B { { p: match s { @lib.Small::MkS(c, up, down, inv) => paradox({ c, up, down, inv }) } } }
        #|let bad : Option[B] = match @lib.mk((0 : Nat), (X : Type) => (f : (((X) -> Prop) -> Prop) -> X) => (p : (X) -> Prop) => False) { Some(w) => Some(conv(w.s))
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:24:29: error: @lib.mk cannot be imported: the interface (.mbti) of its package does not say what it is (its source has other universe levels: its type there is [Z : Type(u_1), A : Type(u_1)](z : Z, x : A) -> Option[@lib.W.{u_1}[Z, A]])
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// Two packages with one alias; and `@one`, the package of the supertrait, is
/// not `@x`.
test "safe, attack: aliases of imported packages" {
  inspect(
    imports(
      [
        (
          "one",
          (
            #|package "u/geo/one"
            #|
            #|pub(all) struct Zr {
            #|  n : Nat
            #|  z : n === 0
            #|}
            #|
            #|pub(open) trait Tr {
            #|  get(Self) -> Zr
            #|}
          ),
          (
            #|pub(all) struct Zr { n : Nat; z : n === 0 }
            #|pub(open) trait Tr { get(Self) -> Zr }
          ),
        ),
        (
          "two",
          (
            #|package "u/geo/two"
            #|
            #|pub(all) struct Zr {
            #|  n : Nat
            #|}
            #|
            #|pub(open) trait Tr {
            #|  get(Self) -> Zr
            #|}
          ),
          (
            #|pub(all) struct Zr { n : Nat }
            #|pub(open) trait Tr { get(Self) -> Zr }
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "u/geo/one",
            #|}
            #|
            #|pub(open) trait Sub : @one.Tr {
            #|  sub(Self) -> Nat
            #|}
            #|
            #|pub fn[X : Sub] h(X) -> Nat
          ),
          (
            #|pub(open) trait Sub : @one.Tr { sub(Self) -> Nat }
            #|pub fn[X : Sub] h(x : X) -> Nat { Sub::sub(x) }
          ),
        ),
      ],
      rename=a => if a == "two" { "x" } else { a },
      (
        #|enum Y { Y1 }
        #|impl @x.Tr for Y with get(_) { { n: 1 } }
        #|impl @lib.Sub for Y with sub(_) { 0 }
        #|let bad : Nat = @lib.h(Y1)
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: missing instance @one.Tr(Y) required by @lib.Sub
    ),
  )
  inspect(
    imports(
      [
        (
          "one",
          (
            #|package "u/geo/one"
            #|
            #|pub(all) struct Zr {
            #|  n : Nat
            #|  z : n === 0
            #|}
            #|
            #|pub(open) trait Tr {
            #|  get(Self) -> Zr
            #|}
          ),
          (
            #|pub(all) struct Zr { n : Nat; z : n === 0 }
            #|pub(open) trait Tr { get(Self) -> Zr }
          ),
        ),
        (
          "two",
          (
            #|package "u/geo/two"
            #|
            #|pub(all) struct Zr {
            #|  n : Nat
            #|}
            #|
            #|pub(open) trait Tr {
            #|  get(Self) -> Zr
            #|}
          ),
          (
            #|pub(all) struct Zr { n : Nat }
            #|pub(open) trait Tr { get(Self) -> Zr }
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "u/geo/one",
            #|}
            #|
            #|pub(open) trait Sub : @one.Tr {
            #|  sub(Self) -> Nat
            #|}
            #|
            #|pub fn[X : Sub] h(X) -> Nat
          ),
          (
            #|pub(open) trait Sub : @one.Tr { sub(Self) -> Nat }
            #|pub fn[X : Sub] h(x : X) -> Nat { Sub::sub(x) }
          ),
        ),
      ],
      rename=a => if a == "lib" { a } else { "x" },
      (
        #|enum Y { Y1 }
        #|impl @x.Tr for Y with get(_) { { n: 1 } }
        #|impl @lib.Sub for Y with sub(_) { 0 }
        #|let bad : Nat = @lib.h(Y1)
      ),
    ),
    content=(
      #|error: the packages u/geo/one and u/geo/two are both imported as @x; give one of them another alias
    ),
  )
  inspect(
    imports(
      [
        (
          "one",
          (
            #|package "u/geo/one"
            #|
            #|pub(all) struct Zr {
            #|  n : Nat
            #|  z : n === 0
            #|}
            #|
            #|pub(open) trait Tr {
            #|  get(Self) -> Zr
            #|}
          ),
          (
            #|pub(all) struct Zr { n : Nat; z : n === 0 }
            #|pub(open) trait Tr { get(Self) -> Zr }
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "u/geo/one",
            #|}
            #|
            #|pub(open) trait Sub : @one.Tr {
            #|  sub(Self) -> Nat
            #|}
            #|
            #|pub fn[X : Sub] h(X) -> Nat
          ),
          (
            #|pub(open) trait Sub : @one.Tr { sub(Self) -> Nat }
            #|pub fn[X : Sub] h(x : X) -> Nat { Sub::sub(x) }
          ),
        ),
      ],
      rename=a => if a == "one" { "o" } else { a },
      (
        #|enum Y { Y1 }
        #|impl @o.Tr for Y with get(_) { { n: 0, z: Refl } }
        #|impl @lib.Sub for Y with sub(_) { 0 }
        #|let ok : Nat = @lib.h(Y1)
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The names of an interface where the importer reads them: in every part of a
/// type, but not those that the type binds.
test "safe, attack: names in the types of interfaces" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Nat {
            #|  Only
            #|}
            #|
            #|pub struct W {
            #|  g : if true { (x : Nat, y : Nat) -> x === y } else { (x : Nat) -> x === x }
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|pub(all) enum Nat { Only }
            #|pub struct W { g : if true { (x : Nat, y : Nat) -> x === y } else { (x : Nat) -> x === x } }
            #|pub let f : Option[W] = Some({ g: (x, y) => match x { Only => match y { Only => Refl } } })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: (w.g)(0, 1) })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, mk has the type (g : match true { true => (x : @lib.Nat, y : @lib.Nat) -> x === y; _ => (x : @lib.Nat) -> x === x }) -> @lib.W)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Nat {
            #|  Only
            #|}
            #|
            #|pub struct W(a : Nat, b : Nat) {
            #|  g : a === b
            #|}
            #|
            #|pub fn[a, b] f() -> Option[W(a, b)]
          ),
          (
            #|pub(all) enum Nat { Only }
            #|pub struct W(a : Nat, b : Nat) { g : a === b }
            #|pub fn[a, b] f() -> Option[W(a, b)] { match a { Only => match b { Only => Some({ g: Refl }) } } }
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|let bad : Option[B] = match @lib.f[0, 1]() { Some(w) => Some({ p: w.g })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:36: error: type mismatch
      #|  expected: @lib.Nat
      #|  actual:   Int
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum T {
            #|  Only
            #|}
            #|
            #|pub struct W {
            #|  g : (t : T, h : (T : Type, x : T, y : T) -> x === y) -> False
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|pub(all) enum T { Only }
            #|pub struct W { g : (t : T, h : (T : Type, x : T, y : T) -> x === y) -> False }
            #|pub let f : Option[W] = Some({ g: (t, h) => match h(Bool, true, false) { } })
          ),
        ),
      ],
      (
        #|struct B { p : False }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: (w.g)(@lib.T::Only, (T, x, y) => match x { @lib.T::Only => match y { @lib.T::Only => Refl } }) })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:102: error: cannot match constructor @lib.T::Only against type T
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Nat {
            #|  Only
            #|}
            #|
            #|pub struct W {
            #|  g : (x : @builtin.Nat, y : @builtin.Nat) -> x === y
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|pub(all) enum Nat { Only }
            #|pub struct W { g : (x : Nat, y : Nat) -> x === y }
            #|pub let f : Option[W] = Some({ g: (x, y) => match x { Only => match y { Only => Refl } } })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: (w.g)(0, 1) })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, mk has the type (g : (x : @lib.Nat, y : @lib.Nat) -> x === y) -> @lib.W)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The interface does not say that these methods, instances and traits exist:
/// the importer finds others.
test "safe, attack: what interfaces leave out" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum T {
            #|  A
            #|}
            #|
            #|pub(open) trait Val {
            #|  val(Self) -> Nat
            #|}
            #|
            #|pub struct W {
            #|  g : (x : T) -> x.val() === 0
            #|  h : (x : T) -> Val::val(x) === 1
            #|}
            #|
            #|pub let f : Option[W]
            #|
            #|pub impl Val for T
          ),
          (
            #|pub(all) enum T { A }
            #|fn T::val(self : T) -> Nat { 0 }
            #|pub(open) trait Val { val(Self) -> Nat }
            #|pub impl Val for T with val(_) { 1 }
            #|pub struct W { g : (x : T) -> x.val() === 0; h : (x : T) -> Val::val(x) === 1 }
            #|pub let f : Option[W] = Some({ g: (x) => Refl, h: (x) => Refl })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: (w.g)(@lib.T::A).sym().trans((w.h)(@lib.T::A)) })
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions @lib.T::val, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(open) trait Val {
            #|  val(Self) -> Nat
            #|}
            #|
            #|pub struct W {
            #|  g : Val::val(true) === 0
            #|  h : (X : Type, x : X) -> Val::val(x) === 1
            #|}
            #|
            #|pub let f : Option[W]
            #|
            #|pub impl[X] Val for X
          ),
          (
            #|pub(open) trait Val { val(Self) -> Nat }
            #|impl Val for Bool with val(_) { 0 }
            #|pub impl[X] Val for X with val(_) { 1 }
            #|pub struct W { g : Val::val(true) === 0; h : (X : Type, x : X) -> Val::val(x) === 1 }
            #|pub let f : Option[W] = Some({ g: Refl, h: (X, x) => Refl })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: w.g.sym().trans((w.h)(Bool, true)) })
        #|  None => None }
      ),
    ),
    content=(
      #|lib.mbtpp:3:5: error: an impl of Val for a type parameter is for every type: there can be no other one
    ),
  )
  inspect(
    imports(
      [
        (
          "b",
          (
            #|package "u/geo/b"
            #|
            #|pub struct W {
            #|  g : (x : Nat) -> Neg::op_neg(x) === 0
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|impl Neg for Nat with op_neg(_) { 0 }
            #|pub struct W { g : (x : Nat) -> Neg::op_neg(x) === 0 }
            #|pub let f : Option[W] = Some({ g: (x) => Refl })
          ),
        ),
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub struct W {
            #|  g : (x : Nat) -> Neg::op_neg(x) === 1
            #|}
            #|
            #|pub let f : Option[W]
            #|
            #|pub impl Neg for Nat
          ),
          (
            #|pub impl Neg for Nat with op_neg(_) { 1 }
            #|pub struct W { g : (x : Nat) -> Neg::op_neg(x) === 1 }
            #|pub let f : Option[W] = Some({ g: (x) => Refl })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|let bad : Option[B] = match @b.f { Some(w) => match @c.f { Some(v) => Some({ p: (w.g)(5).sym().trans((v.g)(5)) })
        #|  None => None }
        #|  None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @b.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions impl Neg for Nat, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct W {
            #|  g : (x : &Show) -> False
            #|}
            #|
            #|pub let f : Option[W]
          ),
          (
            #|trait Show { boom(Self) -> False }
            #|pub struct W { g : (x : &Show) -> False }
            #|pub let f : Option[W] = Some({ g: (x) => x.boom() })
          ),
        ),
      ],
      (
        #|struct B { p : False }
        #|let bad : Option[B] = match @lib.f { Some(w) => Some({ p: (w.g)((true : &Show)) })
        #| None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions &@lib.Show, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// In its package, a `mut` field is a box.
test "safe, attack: `mut` fields of imported structs" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct Is[T](x : T) {
            #|  e : T === Array[Nat]
            #|}
            #|
            #|pub struct M {
            #|  mut n : Nat
            #|  p : Is(n)
            #|}
            #|
            #|pub fn mk() -> Option[M]
          ),
          (
            #|pub struct Is[T](x : T) { e : T === Array[Nat] }
            #|pub struct M { mut n : Nat; p : Is(n) }
            #|pub fn mk() -> Option[M] { Some({ n: 0, p: { e: Refl } }) }
          ),
        ),
      ],
      (
        #|fn bad(m : @lib.M) -> Array[Nat] { cast(Nat, Array[Nat], m.p.e, 3) }
        #|fn cast(A : Type, B : Type, e : A === B, x : A) -> B { Id::subst(e, (T : Type) => T, x) }
        #|fn wrong(m : @lib.M) -> Unit { bad(m).push(1) }
      ),
    ),
    content=(
      #|t.mbtpp:2:12: error: @lib.M cannot be imported: the interface (.mbti) of its package does not say what it is (the type of one of its fields mentions a `mut` field)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct M {
            #|  mut n : Nat
            #|}
            #|
            #|pub fn mk() -> Option[M]
            #|
            #|pub fn set(M) -> Unit
          ),
          (
            #|pub struct M { mut n : Nat }
            #|pub fn mk() -> Option[M] { Some({ n: 0 }) }
            #|pub fn set(m : M) -> Unit { m.n = 5 }
          ),
        ),
      ],
      (
        #|fn show(m : @lib.M) -> Unit { match m { { n } => { let a = n
        #| @lib.set(m)
        #| match m { { n: b } => { let p : a === b = Refl
        #| match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } } } } } } }
      ),
    ),
    content=(
      #|t.mbtpp:2:41: error: a pattern cannot look into the mutable field n
    ),
  )
}

///|
/// The interface has the labels in another order.
test "safe, attack: labels in interfaces" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct Z0(n : Nat) {
            #|  p : n === 0
            #|}
            #|
            #|pub fn f(b~ : Nat, a~ : Nat) -> Option[Z0(b)]
          ),
          (
            #|pub struct Z0(n : Nat) { p : n === 0 }
            #|pub fn f(a~ : Nat, b~ : Nat) -> Option[Z0(a)] { match a { Z => Some({ p: Refl })
            #| S(_) => None } }
          ),
        ),
      ],
      (
        #|let x : Option[@lib.Z0(0)] = @lib.f(b=0, a=1)
      ),
    ),
    content=(
      #|t.mbtpp:2:30: error: @lib.f cannot be imported: the interface (.mbti) of its package does not say what it is (its source has other labelled parameters)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// A type parameter with the name of a type, a type that could not be
/// imported, the impl of an imported trait, parameters of datatypes, and
/// constructors in types.
test "safe: interfaces that can be imported" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum T {
            #|  Only
            #|}
            #|
            #|pub fn[T] id(T) -> T
          ),
          (
            #|pub(all) enum T { Only }
            #|pub fn[T] id(x : T) -> T { x }
          ),
        ),
      ],
      (
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "a",
          (
            #|package "u/geo/a"
            #|
            #|pub(open) trait Val {
            #|  val(Self) -> Nat
            #|}
          ),
          (
            #|pub(open) trait Val { val(Self) -> Nat }
          ),
        ),
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|import {
            #|  "u/geo/a",
            #|}
            #|
            #|pub(all) enum C {
            #|  C1
            #|}
            #|
            #|pub struct W {
            #|  p : (c : C) -> @a.Val::val(c) === 1
            #|}
            #|
            #|pub impl @a.Val for C
          ),
          (
            #|pub(all) enum C { C1 }
            #|pub impl @a.Val for C with val(_) { 1 }
            #|pub struct W { p : (c : C) -> @a.Val::val(c) === 1 }
          ),
        ),
      ],
      (
        #|let x : Nat = 1
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "a",
          (
            #|package "u/geo/a"
            #|
            #|pub(open) trait Val {
            #|  val(Self) -> Nat
            #|}
          ),
          (
            #|pub(open) trait Val { val(Self) -> Nat }
          ),
        ),
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|import {
            #|  "u/geo/a",
            #|}
            #|
            #|pub(all) enum C {
            #|  C1
            #|}
            #|
            #|pub impl @a.Val for C
          ),
          (
            #|pub(all) enum C { C1 }
            #|pub impl @a.Val for C with val(_) { 1 }
          ),
        ),
      ],
      (
        #|let x : Nat = @a.Val::val(@c.C1)
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Vec(A : Type) {
            #|  Nl
            #|  Cs(A, Vec(A))
            #|}
          ),
          (
            #|pub(all) enum Vec(A : Type) { Nl; Cs(A, Vec(A)) }
          ),
        ),
      ],
      (
        #|fn g(x : @lib.Vec(Nat)) -> Nat { 0 }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct Pos {
            #|  n : Nat
            #|  m : Nat
            #|  p : n === S(m)
            #|}
          ),
          (
            #|pub struct Pos { n : Nat; m : Nat; p : n === S(m) }
          ),
        ),
      ],
      (
        #|fn g(x : @lib.Pos) -> Nat { x.n }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) struct M {
            #|  mut n : Nat
            #|  k : Nat
            #|}
            #|
            #|pub fn M::twice(Self) -> Nat
            #|
            #|pub struct T {
            #|  x : Nat
            #|  p : x.thrice() === x + x + x
            #|}
            #|
            #|pub fn mk(Nat) -> M
            #|
            #|pub fn show_it(&Show) -> String
            #|
            #|pub fn Nat::thrice(Nat) -> Nat
            #|
            #|pub impl Show for M
          ),
          (
            #|pub(all) struct M { mut n : Nat; k : Nat }
            #|pub fn mk(k : Nat) -> M { { n: 0, k } }
            #|pub impl Show for M with to_string(m) { "M" }
            #|pub fn M::twice(self : M) -> Nat { self.k + self.k }
            #|pub fn Nat::thrice(self : Nat) -> Nat { self + self + self }
            #|pub struct T { x : Nat; p : x.thrice() === x + x + x }
            #|pub fn show_it(m : &Show) -> String { m.to_string() }
          ),
        ),
      ],
      (
        #|let m : @lib.M = @lib.mk(3)
        #|let k : Nat = m.k + m.twice()
        #|fn f(t : @lib.T) -> Nat { t.x.thrice() }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// A package with many kinds of items, and one whose interface gives a
/// constructor another index.
test "safe: importing indexed types" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Vec[A] : Nat -> Type {
            #|  Nl : Vec[A](Z)
            #|  Cs[n : Nat](A, Vec[A](n)) : Vec[A](S(n))
            #|}
            #|
            #|pub(all) suberror Bad {
            #|  Bad(Int)
            #|}
            #|
            #|pub(all) enum Color {
            #|  Red
            #|  Green
            #|}
            #|
            #|pub(open) trait Monoid {
            #|  zero() -> Self
            #|  add(Self, Self) -> Self
            #|  twice(Self) -> Self
            #|}
            #|
            #|pub struct Fin(n : Nat) {
            #|  val : Nat
            #|  lt : (val < n) === true
            #|}
            #|
            #|pub struct Laws {
            #|  comm : (a : Nat, b : Nat) -> a + b === b + a
            #|  m : (a : Nat) -> Monoid::add(a, Monoid::zero()) === a + 0
            #|}
            #|
            #|pub struct Flip {
            #|  f : (c : Color) -> c.flip().flip() === c
            #|}
            #|
            #|pub let laws : Option[Laws]
            #|
            #|pub fn[M : Monoid] sum(List[M]) -> M
            #|
            #|pub fn scale(Int, Int) -> Int
            #|
            #|pub fn parse(Int) -> Int raise Bad
            #|
            #|pub fn[A, n : Nat] size(Vec[A](n)) -> Nat
            #|
            #|pub fn plus(Nat, Nat) -> Nat
            #|
            #|pub fn mk() -> Flip
            #|
            #|pub fn Color::flip(Self) -> Color
            #|
            #|pub impl Eq for Color
            #|
            #|pub impl Show for Color
            #|
            #|pub impl Monoid for Nat
          ),
          (
            #|pub(all) enum Vec[A] : Nat -> Type { Nl : Vec[A](Z); Cs[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
            #|pub(all) suberror Bad { Bad(Int) }
            #|pub(all) enum Color { Red; Green } derive(Eq, Show)
            #|pub(open) trait Monoid { zero() -> Self; add(Self, Self) -> Self; twice(Self) -> Self }
            #|pub impl Monoid for Nat with zero() { 0 }
            #|pub impl Monoid for Nat with add(a, b) { a + b }
            #|pub impl Monoid for Nat with twice(a) { a + a }
            #|pub struct Fin(n : Nat) { val : Nat; lt : (val < n) === true }
            #|pub fn[M : Monoid] sum(xs : List[M]) -> M { match xs { Nil => Monoid::zero(); Cons(x, r) => Monoid::add(x, sum(r)) } }
            #|pub fn scale(x : Int, k : Int) -> Int { x * k }
            #|pub fn parse(x : Int) -> Int raise Bad { if x < 0 { raise Bad(x) } else { x } }
            #|pub fn[A, n : Nat] size(v : Vec[A](n)) -> Nat { n }
            #|pub fn plus(a : Nat, b : Nat) -> Nat { match a { Z => b; S(k) => S(plus(k, b)) } }
            #|pub lemma plus_zero(n : Nat) -> plus(n, 0) === n { match n { Z => Refl; S(k) => Id::cong(m => S(m), plus_zero(k)) } }
            #|pub struct Laws { comm : (a : Nat, b : Nat) -> a + b === b + a; m : (a : Nat) -> Monoid::add(a, Monoid::zero()) === a + 0 }
            #|pub let laws : Option[Laws] = None
            #|pub fn Color::flip(self : Color) -> Color { match self { Red => Green; Green => Red } }
            #|pub struct Flip { f : (c : Color) -> c.flip().flip() === c }
            #|pub fn mk() -> Flip { { f: (c) => match c { Red => Refl; Green => Refl } } }
          ),
        ),
      ],
      (
        #|let a : Nat = @lib.sum(Cons((1 : Nat), Cons(2, Nil)))
        #|let c : @lib.Color = @lib.Color::Red.flip()
        #|fn dd(d : @lib.Flip) -> @lib.Color::Red.flip().flip() === @lib.Color::Red { (d.f)(@lib.Color::Red) }
        #|fn f(x : @lib.Fin(3)) -> (x.val < 3) === true { x.lt }
        #|fn g(l : @lib.Laws) -> (1 : Nat) + 2 === 2 + 1 { (l.comm)(1, 2) }
        #|fn h(l : @lib.Laws) -> Int { 0 }
        #|let v : @lib.Vec[Int](1) = @lib.Vec::Cs(1, @lib.Vec::Nl)
        #|let s : Nat = @lib.size(v)
        #|fn p() -> Int { try { @lib.parse(-1) } catch { _ => 0 } }
        #|let t : Bool = c == @lib.Color::Green
        #|#mbt
        #|enum My { A; B }
        #|impl @lib.Monoid for My with zero() { A }
        #|impl @lib.Monoid for My with add(a, b) { b }
        #|impl @lib.Monoid for My with twice(a) { a }
        #|let m : My = @lib.sum(Cons(B, Nil))
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Is : Nat -> Type {
            #|  Zero : Is(1)
            #|}
            #|
            #|pub fn one() -> Option[Is(1)]
          ),
          (
            #|pub(all) enum Is : Nat -> Type { Zero : Is(0) }
            #|pub fn one() -> Option[Is(1)] { None }
          ),
        ),
      ],
      (
        #|let z : @lib.Is(1) = @lib.Is::Zero
      ),
    ),
    content=(
      #|t.mbtpp:2:9: error: @lib.Is cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, Zero has the type @lib.Is(0))
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// A proof can speak of the default of a parameter. An interface may give another
/// one, or mean something else by it.
test "safe, attack: the defaults of labelled parameters" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub enum T {
            #|  A
            #|}
            #|
            #|pub fn T::f(x~ : Nat = 1) -> Nat
            #|
            #|pub struct W {
            #|  p : T::f() === 0
            #|  q : (n : Nat) -> T::f(x=n) === n
            #|}
            #|
            #|pub let w : Option[W]
          ),
          (
            #|pub enum T { A }
            #|pub fn T::f(x~ : Nat = 0) -> Nat { x }
            #|pub struct W { p : T::f() === 0; q : (n : Nat) -> T::f(x=n) === n }
            #|pub let w : Option[W] = Some({ p: Refl, q: (n) => Refl })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (1 : Nat) }
        #|let bad : Option[B] = match @lib.w { Some(w) => Some({ p: w.p.sym().trans((w.q)(1)) })
        #| None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @lib.T::f, which cannot be imported: the interface (.mbti) of its package does not say what it is (its source has something else for the default of x)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub enum T {
            #|  A
            #|}
            #|
            #|pub fn T::f(x~ : Bool = not(true)) -> Bool
            #|
            #|pub struct W {
            #|  p : T::f() === true
            #|  q : (n : Bool) -> T::f(x=n) === n
            #|}
            #|
            #|pub let w : Option[W]
          ),
          (
            #|pub enum T { A }
            #|fn not(b : Bool) -> Bool { b }
            #|pub fn T::f(x~ : Bool = not(true)) -> Bool { x }
            #|pub struct W { p : T::f() === true; q : (n : Bool) -> T::f(x=n) === n }
            #|pub let w : Option[W] = Some({ p: Refl, q: (n) => Refl })
          ),
        ),
      ],
      (
        #|struct B { p : true === false }
        #|let bad : Option[B] = match @lib.w { Some(w) => Some({ p: w.p.sym().trans((w.q)(false)) })
        #| None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: bad uses @lib.T::f, which cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions @lib.not, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub enum T {
            #|  A
            #|}
            #|
            #|pub fn T::f(x~ : Nat = 0) -> Nat
            #|
            #|pub struct W {
            #|  p : T::f() === 0
            #|  q : (n : Nat) -> T::f(x=n) === n
            #|}
            #|
            #|pub let w : Option[W]
          ),
          (
            #|pub enum T { A }
            #|pub fn T::f(x~ : Nat = 0) -> Nat { x }
            #|pub struct W { p : T::f() === 0; q : (n : Nat) -> T::f(x=n) === n }
            #|pub let w : Option[W] = Some({ p: Refl, q: (n) => Refl })
          ),
        ),
      ],
      (
        #|struct B { p : (0 : Nat) === (0 : Nat) }
        #|let good : Option[B] = match @lib.w { Some(w) => Some({ p: w.p.sym().trans((w.q)(0)) })
        #| None => None }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// The instance of a supertrait, and those of the bounds of an impl, may be
/// others where the interface is read.
test "safe, attack: the instances that an impl uses" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum T {
            #|  K
            #|}
            #|
            #|pub(open) trait A {
            #|  m(Self) -> Nat
            #|}
            #|
            #|pub(open) trait B : A {
            #|  b(Self) -> Nat
            #|}
            #|
            #|pub fn[X : B] T::g(X) -> Nat
            #|
            #|pub struct R[X : B] {
            #|  r : (x : X) -> T::g(x) === A::m(x)
            #|}
            #|
            #|pub struct W {
            #|  p : T::g(T::K) === 0
            #|  r : R[T]
            #|  s : (X : Type, x : X) -> A::m(x) === 1
            #|}
            #|
            #|pub let w : Option[W]
            #|
            #|pub impl[X] A for X
            #|
            #|pub impl A for T
            #|
            #|pub impl B for T
          ),
          (
            #|pub(all) enum T { K }
            #|pub(open) trait A { m(Self) -> Nat }
            #|pub(open) trait B : A { b(Self) -> Nat }
            #|pub impl A for T with m(_) { 0 }
            #|pub impl[X] A for X with m(_) { 1 }
            #|pub impl B for T with b(_) { 0 }
            #|pub fn[X : B] T::g(x : X) -> Nat { A::m(x) }
            #|pub struct R[X : B] { r : (x : X) -> T::g(x) === A::m(x) }
            #|pub struct W { p : T::g(T::K) === 0; r : R[T]; s : (X : Type, x : X) -> A::m(x) === 1 }
            #|pub let w : Option[W] = Some({ p: Refl, r: { r: (x) => Refl }, s: (X, x) => Refl })
          ),
        ),
      ],
      (
        #|struct Z { p : (0 : Nat) === 1 }
        #|let bad : Option[Z] = match @lib.w { Some(w) => Some({ p: w.p.sym().trans((w.r.r)(@lib.T::K)).trans((w.s)(@lib.T, @lib.T::K)) })
        #| None => None }
      ),
    ),
    content=(
      #|lib.mbtpp:5:5: error: an impl of A for a type parameter is for every type: there can be no other one
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum T {
            #|  K
            #|}
            #|
            #|pub(open) trait A {
            #|  m(Self) -> Nat
            #|}
            #|
            #|pub(open) trait B : A {
            #|  b(Self) -> Nat
            #|}
            #|
            #|pub fn[X : B] T::g(X) -> Nat
            #|
            #|pub struct R[X : B] {
            #|  r : (x : X) -> T::g(x) === A::m(x)
            #|}
            #|
            #|pub struct W {
            #|  p : T::g(T::K) === 0
            #|  r : R[T]
            #|  s : (X : Type, x : X) -> A::m(x) === 1
            #|}
            #|
            #|pub let w : Option[W]
            #|
            #|pub impl[X] A for X
            #|
            #|pub impl B for T
          ),
          (
            #|pub(all) enum T { K }
            #|pub(open) trait A { m(Self) -> Nat }
            #|pub(open) trait B : A { b(Self) -> Nat }
            #| impl A for T with m(_) { 0 }
            #|pub impl[X] A for X with m(_) { 1 }
            #|pub impl B for T with b(_) { 0 }
            #|pub fn[X : B] T::g(x : X) -> Nat { A::m(x) }
            #|pub struct R[X : B] { r : (x : X) -> T::g(x) === A::m(x) }
            #|pub struct W { p : T::g(T::K) === 0; r : R[T]; s : (X : Type, x : X) -> A::m(x) === 1 }
            #|pub let w : Option[W] = Some({ p: Refl, r: { r: (x) => Refl }, s: (X, x) => Refl })
          ),
        ),
      ],
      (
        #|struct Z { p : (0 : Nat) === 1 }
        #|let bad : Option[Z] = match @lib.w { Some(w) => Some({ p: w.p.sym().trans((w.r.r)(@lib.T::K)).trans((w.s)(@lib.T, @lib.T::K)) })
        #| None => None }
      ),
    ),
    content=(
      #|lib.mbtpp:5:5: error: an impl of A for a type parameter is for every type: there can be no other one
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(open) trait A {
            #|  m(Self) -> Nat
            #|}
            #|
            #|pub(all) struct Bx[X] {
            #|  a : X
            #|}
            #|
            #|pub(open) trait B {
            #|  b(Self) -> Nat
            #|}
            #|
            #|pub struct W {
            #|  p : (x : Bx[Bool]) -> B::b(x) === 1
            #|  q : (X : Type, x : Bx[X]) -> B::b(x) === 0
            #|}
            #|
            #|pub let w : Option[W]
            #|
            #|pub impl A for Bool
            #|
            #|pub impl[X] A for X
            #|
            #|pub impl[X : A] B for Bx[X]
          ),
          (
            #|pub(open) trait A { m(Self) -> Nat }
            #|pub impl A for Bool with m(_) { 1 }
            #|pub impl[X] A for X with m(_) { 0 }
            #|pub(all) struct Bx[X] { a : X }
            #|pub(open) trait B { b(Self) -> Nat }
            #|pub impl[X : A] B for Bx[X] with b(x) { A::m(x.a) }
            #|pub struct W { p : (x : Bx[Bool]) -> B::b(x) === 1; q : (X : Type, x : Bx[X]) -> B::b(x) === 0 }
            #|pub let w : Option[W] = Some({ p: (x) => Refl, q: (X, x) => Refl })
          ),
        ),
      ],
      (
        #|struct Z { p : (0 : Nat) === 1 }
        #|let bad : Option[Z] = match @lib.w { Some(w) => Some({ p: (w.q)(Bool, { a: true }).sym().trans((w.p)({ a: true })) })
        #| None => None }
      ),
    ),
    content=(
      #|lib.mbtpp:3:5: error: an impl of A for a type parameter is for every type: there can be no other one
    ),
  )
}

///|
/// `"one"` is not the package that is imported as `@one`.
test "safe, attack: a package whose path is the alias of another one" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "one"
            #|
            #|pub(all) struct Zr {
            #|  n : Nat
            #|  z : n === 0
            #|}
          ),
          (
            #|pub(all) struct Zr { n : Nat; z : n === 0 }
          ),
        ),
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|import {
            #|  "one",
            #|}
            #|
            #|pub struct W {
            #|  g : (x : @one.Zr) -> x.n === 0
            #|}
            #|
            #|pub let w : Option[W]
          ),
          (
            #|pub struct W { g : (x : @m.Zr) -> x.n === 0 }
            #|pub let w : Option[W] = Some({ g: (x) => x.z })
          ),
        ),
        (
          "one",
          (
            #|package "u/geo/one"
            #|
            #|pub(all) struct Zr {
            #|  n : Nat
            #|  z : n === 1
            #|}
          ),
          (
            #|pub(all) struct Zr { n : Nat; z : n === 1 }
          ),
        ),
      ],
      only=Some(["lib", "one"]),
      path=a => if a == "m" { "one" } else { "u/geo/" + a },
      (
        #|struct B { p : (1 : Nat) === 0 }
        #|let bad : Option[B] = match @lib.w { Some(w) => Some({ p: (w.g)({ n: 1, z: Refl }) })
        #| None => None }
      ),
    ),
    content=(
      #|t.mbtpp:3:62: error: unknown name @lib.W::g
    ),
  )
}

///|
/// Types that mention functions of the package, or match on its constructors,
/// functions with callbacks, lemmas, dependent methods, and impls for tuples.
test "safe: what interfaces can say" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn dbl(Nat) -> Nat
            #|
            #|pub struct W {
            #|  p : dbl(1) === 2
            #|}
          ),
          (
            #|pub fn dbl(n : Nat) -> Nat { n + n }
            #|pub struct W { p : dbl(1) === 2 }
          ),
        ),
      ],
      (
        #|fn f(w : @lib.W) -> @lib.dbl(1) === 2 { w.p }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum C {
            #|  R
            #|  G
            #|}
            #|
            #|pub struct W {
            #|  f : (c : C) -> match c { R => Nat; G => Bool }
            #|}
          ),
          (
            #|pub(all) enum C { R; G }
            #|pub struct W { f : (c : C) -> match c { R => Nat; G => Bool } }
          ),
        ),
      ],
      (
        #|fn a(w : @lib.W) -> Nat { (w.f)(@lib.C::R) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn[A, B] map((A) -> B, List[A]) -> List[B]
            #|
            #|pub fn[A, B, e] map2((A) -> B!e, List[A]) -> List[B]!e
            #|
            #|pub fn iter((Nat) -> Unit) -> Unit
          ),
          (
            #|pub fn[A, B] map(f : (A) -> B, xs : List[A]) -> List[B] { match xs { Nil => Nil; Cons(x, r) => Cons(f(x), map(f, r)) } }
            #|pub fn[A, B, e] map2(f : (A) -> B!e, xs : List[A]) -> List[B]!e { match xs { Nil => Nil; Cons(x, r) => Cons(f(x), map2(f, r)) } }
            #|pub fn iter(f : (Nat) -> Unit) -> Unit { f(0) }
          ),
        ),
      ],
      (
        #|fn f() -> List[Nat] { @lib.map((x : Nat) => x + 1, Cons(1, Nil)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn l(n : Nat) -> n + 0 === n
            #|
            #|pub fn Nat::hl(Nat) -> Nat
            #|
            #|pub fn Nat::hle(n : Nat) -> n.hl() === n
          ),
          (
            #|pub lemma l(n : Nat) -> n + 0 === n { match n { Z => Refl; S(k) => Id::cong(m => S(m), l(k)) } }
            #|pub fn Nat::hl(n : Nat) -> Nat { n }
            #|pub fn Nat::hle(n : Nat) -> n.hl() === n { Refl }
          ),
        ),
      ],
      (
        #|lemma k(n : Nat) -> n + 0 === n { @lib.l(n) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(open) trait Tr {
            #|  m(x : Self, y : Self, h : x === y) -> y === x
            #|  k(Self, n : Nat) -> n === n
            #|}
            #|
            #|pub(all) enum C {
            #|  R
            #|  G
            #|}
            #|
            #|pub impl Tr for C
          ),
          (
            #|pub(open) trait Tr { m(x : Self, y : Self, h : x === y) -> y === x; k(Self, n : Nat) -> n === n }
            #|pub(all) enum C { R; G }
            #|pub impl Tr for C with m(x, y, h) { h.sym() }
            #|pub impl Tr for C with k(x, n) { Refl }
          ),
        ),
      ],
      (
        #|lemma f(a : @lib.C, b : @lib.C, h : a === b) -> b === a { @lib.Tr::m(a, b, h) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(open) trait Tr {
            #|  m(Self) -> Nat
            #|}
            #|
            #|pub impl[X, Y] Tr for (X, Y)
          ),
          (
            #|pub(open) trait Tr { m(Self) -> Nat }
            #|pub impl[X, Y] Tr for (X, Y) with m(x) { 1 }
          ),
        ),
      ],
      (
        #|fn f(p : (Nat, Bool)) -> Nat { @lib.Tr::m(p) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Also the ends of the path constructors are compared.
test "safe: imports of higher inductive types" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum S {
            #|  C(Bool)
            #|  L : Path(S::C(true), S::C(true))
            #|}
            #|
            #|pub struct W {
            #|  ne : (Path(S::C(true), S::C(false))) -> Path(true, false)
            #|}
            #|
            #|pub let w : Option[W]
          ),
          (
            #|pub(all) enum S { C(Bool); L : Path(S::C(true), S::C(true)) }
            #|fn code(s : S) -> Type { match s { C(b) => if b { Unit } else { False2 }; L(i) => Unit } }
            #|enum False2 { }
            #|fn tr(p : Path(S::C(true), S::C(false))) -> False2 { transp((i) => code(p(i)), i0, ()) }
            #|pub struct W { ne : (Path(S::C(true), S::C(false))) -> Path(true, false) }
            #|pub let w : Option[W] = Some({ ne: (p) => match tr(p) { } })
          ),
        ),
      ],
      exts=_ => ["safe", "cubical"],
      (
        #|fn f(s : @lib.S) -> Nat { 0 }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum S {
            #|  C(Bool)
            #|  L : Path(S::C(true), S::C(false))
            #|}
          ),
          (
            #|pub(all) enum S { C(Bool); L : Path(S::C(true), S::C(true)) }
          ),
        ),
      ],
      exts=_ => ["safe", "cubical"],
      (
        #|fn f() -> Path(@lib.S::C(true), @lib.S::C(false)) { @lib.S::L }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: f uses @lib.S, which cannot be imported: the interface (.mbti) of its package does not say what it is (its source has something else for the ends of L)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The interfaces are checked with the Prelude. What was found then about its
/// definitions is not true of those that the package puts in their place.
test "safe, attack: a package replaces what the interfaces are compared with" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct W {
            #|  p : (n : Nat) -> n.pow(n) === n.pow(n)
            #|}
          ),
          (
            #|pub struct W { p : (n : Nat) -> n.pow(n) === n.pow(n) }
          ),
        ),
      ],
      (
        #|fn Nat::pow() -> False { abort("") }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in Nat::pow: abort may not return a value, and the type False is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn total(List[Int]) -> Int
          ),
          (
            #|pub fn total(xs : List[Int]) -> Int { 0 }
          ),
        ),
      ],
      (
        #|enum List[A] { }
        #|fn bad() -> List[Int] { abort("") }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in bad: abort may not return a value, and the type List[Int] is not known to be inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn total(List[Int]) -> Int
          ),
          (
            #|pub fn total(xs : List[Int]) -> Int { 0 }
          ),
        ),
      ],
      (
        #|enum List[A] { Nil; Cons(A, List[A]); Snoc(List[A], A) }
        #|fn[A] len(xs : List[A]) -> Nat { match xs { Nil => 0; Cons(_, r) => len(r) + 1; Snoc(r, _) => len(r) + 1 } }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub struct W {
            #|  p : (n : Nat) -> n.pow(n) === n.pow(n)
            #|}
          ),
          (
            #|pub struct W { p : (n : Nat) -> n.pow(n) === n.pow(n) }
          ),
        ),
      ],
      (
        #|fn Nat::pow(n : Nat, m : Nat) -> Nat { 0 }
        #|lemma l(n : Nat) -> n.pow(n) === 0 { Refl }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn Nat::twice(Nat) -> Nat
          ),
          (
            #|pub fn Nat::twice(n : Nat) -> Nat { n + n }
          ),
        ),
      ],
      (
        #|fn Nat::twice(n : Nat, k : Nat) -> Nat { n + k }
        #|let x : Nat = (3 : Nat).twice(4)
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn Array::hd0(self : Array[Nat]) -> Nat
            #|
            #|pub fn k(xs : Array[Nat], x~ : Nat = xs.hd0()) -> Nat
          ),
          (
            #|pub fn Array::hd0(self : Array[Nat]) -> Nat { self[0] }
            #|pub fn k(xs : Array[Nat], x~ : Nat = xs.hd0()) -> Nat { x }
          ),
        ),
      ],
      (
        #|fn Array::hd0(self : Array[Nat]) -> Nat { 0 }
        #|fn t(xs : Array[Nat]) -> Unit {
        #|  let a = @lib.k(xs)
        #|  xs[0] = 1
        #|  let b = @lib.k(xs)
        #|  let p : a === b = Refl
        #|  match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
        #|fn main { t([0]) }
      ),
    ),
    content=(
      #|t.mbtpp:7:21: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?864(xs, a, b) === ?864(xs, a, b)
      #|hint: `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    imports(
      [
        (
          "l",
          (
            #|package "u/geo/l"
            #|
            #|pub fn Int::op_equal(a : Int, b : Int) -> Bool
            #|pub struct W {
            #|  p : Int::op_equal(0, 1) === true
            #|}
            #|pub fn w() -> W
          ),
          (
            #|pub fn Int::op_equal(a : Int, b : Int) -> Bool { true }
            #|pub struct W { p : Int::op_equal(0, 1) === true }
            #|pub fn w() -> W { { p: Refl } }
          ),
        ),
      ],
      (
        #|let bad : (0 : Int) === 1 = Int::eq_sound(@l.w().p)
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: bad uses @l.W, which cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions @l.Int::op_equal, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, attack: closures in types whose definition is not known" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|type Hid
            #|
            #|pub fn hid() -> Hid
            #|
            #|pub fn next(Hid) -> Nat
          ),
          (
            #|struct Hid { f : () -> Nat }
            #|pub fn hid() -> Hid { let mut n : Nat = 0
            #|  { f: () => { n = n + 1
            #|    n } } }
            #|pub fn next(h : Hid) -> Nat { (h.f)() }
          ),
        ),
      ],
      (
        #|fn t() -> Unit {
        #|  let h = @lib.hid()
        #|  let a = @lib.next(h)
        #|  let b = @lib.next(h)
        #|  let p : a === b = Refl
        #|  match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
        #|fn main { t() }
      ),
    ),
    content=(
      #|t.mbtpp:6:21: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?863(_, h, a, b) === ?863(_, h, a, b)
      #|hint: `h`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn mk() -> Error
            #|
            #|pub fn ask(Error) -> Nat
          ),
          (
            #|suberror E { E(() -> Nat) }
            #|pub fn mk() -> Error { let mut n : Nat = 0
            #|  try { raise E(() => { n = n + 1
            #|    n }) } catch { e => e } }
            #|pub fn ask(e : Error) -> Nat { try { raise e } catch { E(f) => f()
            #|  _ => 0 } }
          ),
        ),
      ],
      (
        #|fn t() -> Unit {
        #|  let e = @lib.mk()
        #|  let a = @lib.ask(e)
        #|  let b = @lib.ask(e)
        #|  let p : a === b = Refl
        #|  match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
        #|fn main { t() }
      ),
    ),
    content=(
      #|t.mbtpp:6:21: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?863(_, e, a, b) === ?863(_, e, a, b)
      #|hint: `e`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|type H
            #|
            #|pub fn mk(Nat) -> H
            #|
            #|pub fn get(H) -> Nat
            #|
            #|pub fn get_mk(n : Nat) -> get(mk(n)) === n
          ),
          (
            #|struct H { n : Nat }
            #|pub fn mk(n : Nat) -> H { { n, } }
            #|pub fn get(h : H) -> Nat { h.n }
            #|pub lemma get_mk(n : Nat) -> get(mk(n)) === n { Refl }
          ),
        ),
      ],
      (
        #|suberror E { E(@lib.H) }
        #|struct W { h : @lib.H; next : Option[W] }
        #|let h : @lib.H = @lib.mk(3)
        #|lemma l() -> @lib.get(h) === @lib.get(h) { Refl }
        #|lemma m(n : Nat) -> @lib.get(@lib.mk(n)) === n { let x = @lib.mk(n)
        #|  let e : x === @lib.mk(n) = Refl
        #|  @lib.get_mk(n) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// `Error` contains the suberrors of the package, which may contain the type.
test "safe, attack: `Error` in types whose definition is not known" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|type T
            #|
            #|pub fn mk((Error) -> Prop) -> T
            #|
            #|pub fn get(T, Error) -> Prop
            #|
            #|pub fn get_mk(q : (Error) -> Prop, e : Error) -> get(mk(q), e) === q(e)
          ),
          (
            #|struct T { q : (Error) -> Prop }
            #|pub fn mk(q : (Error) -> Prop) -> T { { q, } }
            #|pub fn get(t : T, e : Error) -> Prop { (t.q)(e) }
            #|pub lemma get_mk(q : (Error) -> Prop, e : Error) -> get(mk(q), e) === q(e) { Refl }
          ),
        ),
      ],
      (
        #|suberror E { E(@lib.T) }
        #|fn up(t : @lib.T) -> Error { try { raise E(t) } catch { e => e } }
        #|enum R(e : Error) : Prop { MkR(t : @lib.T, h : e === up(t), n : (@lib.get(t, e)) -> False) }
        #|let r : @lib.T = @lib.mk((e) => R(e))
        #|lemma cast(A : Prop, B : Prop, e : A === B, a : A) -> B { match e { Refl => a } }
        #|lemma inj(t : @lib.T, h : up(r) === up(t)) -> r === t { match h { Refl => Refl } }
        #|lemma step(t : @lib.T, h : r === t) -> R(up(r)) === @lib.get(t, up(r)) { match h { Refl => @lib.get_mk((e) => R(e), up(r)).sym() } }
        #|lemma no(y : R(up(r))) -> False { match y { MkR(t, h, n) => n(cast(R(up(r)), @lib.get(t, up(r)), step(t, inj(t, h)), y)) } }
        #|lemma yes() -> R(up(r)) { MkR(r, Refl, (g) => no(cast(@lib.get(r, up(r)), R(up(r)), @lib.get_mk((e) => R(e), up(r)), g))) }
        #|lemma bad() -> False { no(yes()) }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: @lib.T is not strictly positive: @lib.T takes Error in a type of another package whose definition is not known, and Error contains @lib.T
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn fam(Nat) -> Type
            #|
            #|pub fn mk((Error) -> Prop) -> fam(0)
            #|
            #|pub fn get(fam(0), Error) -> Prop
            #|
            #|pub fn get_mk(q : (Error) -> Prop, e : Error) -> get(mk(q), e) === q(e)
          ),
          (
            #|struct T0 { q : (Error) -> Prop }
            #|pub fn fam(n : Nat) -> Type { T0 }
            #|pub fn mk(q : (Error) -> Prop) -> fam(0) { { q, } }
            #|pub fn get(t : fam(0), e : Error) -> Prop { (t.q)(e) }
            #|pub lemma get_mk(q : (Error) -> Prop, e : Error) -> get(mk(q), e) === q(e) { Refl }
          ),
        ),
      ],
      (
        #|suberror E { E(@lib.fam(0)) }
        #|fn up(t : @lib.fam(0)) -> Error { try { raise E(t) } catch { e => e } }
        #|enum R(e : Error) : Prop { MkR(t : @lib.fam(0), h : e === up(t), n : (@lib.get(t, e)) -> False) }
        #|let r : @lib.fam(0) = @lib.mk((e) => R(e))
        #|lemma cast(A : Prop, B : Prop, e : A === B, a : A) -> B { match e { Refl => a } }
        #|lemma inj(t : @lib.fam(0), h : up(r) === up(t)) -> r === t { match h { Refl => Refl } }
        #|lemma step(t : @lib.fam(0), h : r === t) -> R(up(r)) === @lib.get(t, up(r)) { match h { Refl => @lib.get_mk((e) => R(e), up(r)).sym() } }
        #|lemma no(y : R(up(r))) -> False { match y { MkR(t, h, n) => n(cast(R(up(r)), @lib.get(t, up(r)), step(t, inj(t, h)), y)) } }
        #|lemma yes() -> R(up(r)) { MkR(r, Refl, (g) => no(cast(@lib.get(r, up(r)), R(up(r)), @lib.get_mk((e) => R(e), up(r)), g))) }
        #|lemma bad() -> False { no(yes()) }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|t.mbtpp:2:14: error: E is not strictly positive: the constructor E takes Error in a type of another package whose definition is not known, and Error contains E
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, attack: methods that two imported packages define" {
  inspect(
    imports(
      [
        (
          "l1",
          (
            #|package "u/geo/l1"
            #|
            #|pub fn Nat::val(n : Nat) -> Nat
          ),
          (
            #|pub fn Nat::val(n : Nat) -> Nat { 0 }
          ),
        ),
        (
          "l2",
          (
            #|package "u/geo/l2"
            #|
            #|pub fn Nat::val(n : Nat) -> Nat
          ),
          (
            #|pub fn Nat::val(n : Nat) -> Nat { 1 }
          ),
        ),
        (
          "b",
          (
            #|package "u/geo/b"
            #|
            #|pub struct W {
            #|  p : Nat::val(0) === 0
            #|}
            #|
            #|pub fn w() -> Option[W]
          ),
          (
            #|pub struct W { p : Nat::val(0) === 0 }
            #|pub fn w() -> Option[W] { match Nat::deq(Nat::val(0), 0) { Yes(p) => Some({ p, }); No(_) => None } }
          ),
        ),
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub struct W {
            #|  p : Nat::val(0) === 1
            #|}
            #|
            #|pub fn w() -> Option[W]
          ),
          (
            #|pub struct W { p : Nat::val(0) === 1 }
            #|pub fn w() -> Option[W] { match Nat::deq(Nat::val(0), 1) { Yes(p) => Some({ p, }); No(_) => None } }
          ),
        ),
      ],
      (
        #|struct Bad { p : (0 : Nat) === 1 }
        #|let bad : Option[Bad] = match @b.w() { Some(x) => match @c.w() { Some(y) => Some({ p: x.p.sym().trans(y.p) })
        #|  None => None }
        #|  None => None }
        #|fn main { match bad { Some(b) => match b.p { }
        #|  None => println("none") } }
      ),
    ),
    content=(
      #|b.mbtpp:1:20: error: Nat::val cannot be imported: the interface (.mbti) of its package does not say what it is (the packages u/geo/l1 and u/geo/l2 both define it)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "l1",
          (
            #|package "u/geo/l1"
            #|
            #|pub fn Array::hd0(xs : Array[Nat]) -> Nat
          ),
          (
            #|pub fn Array::hd0(xs : Array[Nat]) -> Nat { xs[0] }
          ),
        ),
        (
          "l2",
          (
            #|package "u/geo/l2"
            #|
            #|pub fn Array::hd0(xs : Array[Nat]) -> Nat
          ),
          (
            #|pub fn Array::hd0(xs : Array[Nat]) -> Nat { 0 }
          ),
        ),
      ],
      (
        #|fn t(xs : Array[Nat]) -> Unit {
        #|  let a = xs.hd0()
        #|  xs[0] = 1
        #|  let b = xs.hd0()
        #|  let p : a === b = Refl
        #|  match Nat::deq(a, b) { Yes(_) => println("equal"); No(n) => match n(p) { } }
        #|}
        #|fn main { t([0]) }
      ),
    ),
    content=(
      #|t.mbtpp:3:14: error: Array::hd0 cannot be imported: the interface (.mbti) of its package does not say what it is (the packages u/geo/l1 and u/geo/l2 both define it)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, attack: levels of the defaults in interfaces" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn f(x~ : Prop = ((P : Prop, k : (b : Type(0), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> b, down : (b) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), inv : (x : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> down(up(x)) === x) -> P) -> P)) -> Prop
            #|
            #|pub struct W {
            #|  p : f()
            #|  q : (P : Prop, h : f(x=P)) -> P
            #|}
            #|
            #|pub fn w() -> W
          ),
          (
            #|pub fn f(x~ : Prop = ((P : Prop, k : (b : Type(1), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> b, down : (b) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), inv : (x : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> down(up(x)) === x) -> P) -> P)) -> Prop { x }
            #|pub struct W { p : f(); q : (P : Prop, h : f(x=P)) -> P }
            #|pub fn w() -> W { { p: (P, k) => k(((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), (x) => x, (x) => x, (x) => Refl), q: (P, h) => h } }
          ),
        ),
      ],
      (
        #|struct R { c : Type; up : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) -> c; down : (c) -> (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop; inv : (x : (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) -> down(up(x)) === x }
        #|fn tau(r : R, t : ((r.c) -> Prop) -> Prop) -> r.c { (r.up)((X) => (f) => (p) => t((x) => p(f((r.down)(x)(X)(f))))) }
        #|fn sigma(r : R, s : r.c) -> ((r.c) -> Prop) -> Prop { (r.down)(s)(r.c)((t) => tau(r, t)) }
        #|fn omega(r : R) -> r.c { tau(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x)) }
        #|fn delta(r : R, y : r.c) -> Prop { ((p : (r.c) -> Prop) -> (sigma(r, y)(p)) -> p(tau(r, sigma(r, y)))) -> False }
        #|lemma st(r : R, t : ((r.c) -> Prop) -> Prop, p : (r.c) -> Prop) -> sigma(r, tau(r, t))(p) === t((b) => p(tau(r, sigma(r, b)))) {
        #|  Id::cong((u : (X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop) => u(r.c)((t) => tau(r, t))(p), (r.inv)((X) => (f) => (p) => t((x) => p(f((r.down)(x)(X)(f))))))
        #|}
        #|lemma cast(A : Prop, B : Prop, e : A === B, a : A) -> B { match e { Refl => a } }
        #|lemma castr(A : Prop, B : Prop, e : A === B, b : B) -> A { match e { Refl => b } }
        #|lemma lem0(r : R, p : (r.c) -> Prop, h : (x : r.c) -> (sigma(r, x)(p)) -> p(x)) -> p(omega(r)) {
        #|  h(omega(r))(castr(sigma(r, omega(r))(p), (x : r.c) -> (sigma(r, x)((b) => p(tau(r, sigma(r, b))))) -> p(tau(r, sigma(r, x))), st(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x), p),
        #|    (x) => (k) => h(tau(r, sigma(r, x)))(castr(sigma(r, tau(r, sigma(r, x)))(p), sigma(r, x)((b) => p(tau(r, sigma(r, b)))), st(r, sigma(r, x), p), k))))
        #|}
        #|lemma lem2(r : R, d : (p : (r.c) -> Prop) -> (sigma(r, omega(r))(p)) -> p(tau(r, sigma(r, omega(r))))) -> False {
        #|  lem0(r, (y) => delta(r, y), (x) => (h2) => (h3) => h3((y) => delta(r, y))(h2)((p) => (h) => h3((y) => p(tau(r, sigma(r, y))))(cast(sigma(r, tau(r, sigma(r, x)))(p), sigma(r, x)((b) => p(tau(r, sigma(r, b)))), st(r, sigma(r, x), p), h))))(d)
        #|}
        #|lemma paradox(r : R) -> False {
        #|  lem2(r, (p) => (h) => lem0(r, (y) => p(tau(r, sigma(r, y))), cast(sigma(r, omega(r))(p), (x : r.c) -> (sigma(r, x)((b) => p(tau(r, sigma(r, b))))) -> p(tau(r, sigma(r, x))), st(r, (p) => (x : r.c) -> (sigma(r, x)(p)) -> p(x), p), h)))
        #|}
        #|lemma small() -> ((P : Prop, k : (b : Type(0), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> b, down : (b) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), inv : (x : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> down(up(x)) === x) -> P) -> P) { (@lib.w().q)(((P : Prop, k : (b : Type(0), up : (((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> b, down : (b) -> ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop), inv : (x : ((X : Type) -> ((((X) -> Prop) -> Prop) -> X) -> ((X) -> Prop) -> Prop)) -> down(up(x)) === x) -> P) -> P), @lib.w().p) }
        #|lemma bad() -> False { small()(False, (c, up, down, inv) => paradox({ c, up, down, inv })) }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|t.mbtpp:22:1: error: small uses @lib.f, which cannot be imported: the interface (.mbti) of its package does not say what it is (its source has other universe levels: its type there is (x : Prop) -> Prop)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn h(y : Nat) -> Nat
            #|pub fn k(y : Nat, x~ : Nat = h(y)) -> Nat
          ),
          (
            #|pub fn h(y : Nat) -> Nat { y }
            #|pub fn k(y : Nat, x~ : Nat = h(y)) -> Nat { x }
          ),
        ),
      ],
      (
        #|let a : Nat = @lib.k(1)
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe: levels, names and types of interfaces" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Has.{u} : Prop {
            #|  MkHas(b : Type(u))
            #|}
            #|
            #|pub fn f(Nat) -> Nat
          ),
          (
            #|pub(all) enum Has.{u} : Prop { MkHas(b : Type(u)) }
            #|pub fn f(x : Nat) -> Nat { x }
          ),
        ),
      ],
      (
        #|lemma l() -> @lib.Has.{1} { @lib.Has::MkHas(Type(0)) }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Has.{u} : Type(u + 1) {
            #|  MkHas(b : Type(u))
            #|}
            #|
            #|pub fn f(Nat) -> Nat
          ),
          (
            #|pub(all) enum Has.{u} : Type(u + 1) { MkHas(b : Type(u)) }
            #|pub fn f(x : Nat) -> Nat { x }
          ),
        ),
      ],
      (
        #|fn l() -> @lib.Has.{1} { @lib.Has::MkHas(Type(0)) }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn Fam(Bool) -> Type
            #|
            #|pub fn mk(Nat) -> Fam(true)
          ),
          (
            #|pub fn Fam(b : Bool) -> Type { if b { Nat } else { Bool } }
            #|pub fn mk(n : Nat) -> Fam(true) { n }
          ),
        ),
      ],
      (
        #|let x : @lib.Fam(true) = @lib.mk(3)
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn f_super(x~ : Nat = 0) -> Nat
            #|
            #|pub struct W {
            #|  p : f_super() === 0
            #|}
            #|
            #|pub fn w() -> W
          ),
          (
            #|pub fn f_super(x~ : Nat = 0) -> Nat { x }
            #|pub struct W { p : f_super() === 0 }
            #|pub fn w() -> W { { p: Refl } }
          ),
        ),
      ],
      (
        #|lemma l() -> @lib.f_super() === 0 { @lib.w().p }
        #|fn main { println("x") }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages, attack: parameters of functions with effects" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(open) trait Tr { m(Self) -> Nat }
            #|
            #|pub fn[A : Tr] twice(x : A, f : (Nat) -> Nat) -> Nat
            #|
            #|pub impl Tr for Nat
          ),
          (
            #|pub(open) trait Tr { m(Self) -> Nat }
            #|pub impl Tr for Nat with m(x) { x }
            #|pub fn[A : Tr] twice(x : A, f : (Nat) -> Nat) -> Nat { f(f(x.m())) }
          ),
        ),
      ],
      (
        #|let x : Nat = @geo.twice((1 : Nat), n => S(n))
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub trait Absurd {
            #|  no(Self) -> False
            #|}
            #|
            #|pub struct W {
            #|  p : False
            #|}
            #|
            #|pub fn[A] f(x : A, g : Nat) -> W
          ),
          (
            #|pub trait Absurd { no(Self) -> False }
            #|pub struct W { p : False }
            #|pub fn[A : Absurd] f(x : A, g : Nat) -> W { { p: Absurd::no(x) } }
          ),
        ),
      ],
      (
        #|let w : @geo.W = @geo.f((0 : Nat), 0)
        #|lemma bad() -> False { w.p }
      ),
    ),
    content=(
      #|t.mbtpp:2:18: error: @geo.f cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, its type is [A : Type, _inst_A : @geo.Absurd(A)](x : A, g : Nat) -> @geo.W)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub trait Absurd {
            #|  no(Self) -> False
            #|}
            #|
            #|pub struct W {
            #|  p : False
            #|}
            #|
            #|pub fn[A, e] f(x : A, g : () -> Nat!e) -> W!e
          ),
          (
            #|pub trait Absurd { no(Self) -> False }
            #|pub struct W { p : False }
            #|pub fn[A : Absurd] f(x : A, g : () -> Nat) -> W { let n = g()
            #| { p: Absurd::no(x) } }
          ),
        ),
      ],
      (
        #|let w : @geo.W = @geo.f((0 : Nat), () => 0)
        #|lemma bad() -> False { w.p }
      ),
    ),
    content=(
      #|t.mbtpp:2:18: error: @geo.f cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, its type is [A : Type, _inst_A : @geo.Absurd(A)](x : A, g : (Unit) -> Nat) -> @geo.W)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe packages, attack: types of the Prelude that the package replaces" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub enum T[A] { K(List[Nat], (A) -> False) }
            #|
            #|pub fn[A] elim(x : T[A], a : A) -> False
            #|
            #|pub fn[A] mk(f : (A) -> False) -> T[A]
          ),
          (
            #|pub enum T[A] { K(List[Nat], (A) -> False) }
            #|pub lemma elim[A](x : T[A], a : A) -> False { match x { K(_, f) => f(a) } }
            #|pub fn[A] mk(f : (A) -> False) -> T[A] { K(Nil, f) }
          ),
        ),
      ],
      (
        #|enum List2 { X }
        #|enum Bad { C(@geo.T[Bad]) }
        #|lemma no(b : Bad) -> False { match b { C(t) => @geo.elim(t, b) } }
        #|lemma bad() -> False { no(C(@geo.mk(b => no(b)))) }
      ),
    ),
    content=(
      #|t.mbtpp:3:12: error: Bad is not strictly positive: the constructor C takes Bad as an argument of @geo.T, which does not use it strictly positively
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub enum T[A] { K(List[Nat], (A) -> False) }
            #|
            #|pub fn[A] elim(x : T[A], a : A) -> False
            #|
            #|pub fn[A] mk(f : (A) -> False) -> T[A]
          ),
          (
            #|pub enum T[A] { K(List[Nat], (A) -> False) }
            #|pub lemma elim[A](x : T[A], a : A) -> False { match x { K(_, f) => f(a) } }
            #|pub fn[A] mk(f : (A) -> False) -> T[A] { K(Nil, f) }
          ),
        ),
      ],
      (
        #|enum List { X }
        #|enum Bad { C(@geo.T[Bad]) }
        #|lemma no(b : Bad) -> False { match b { C(t) => @geo.elim(t, b) } }
        #|lemma bad() -> False { no(C(@geo.mk(b => no(b)))) }
      ),
    ),
    content=(
      #|t.mbtpp:3:14: error: @geo.T cannot be used here: it needs a type of the Prelude that this package replaces
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct Big { l : List[Nat]; A : Type }
            #|
            #|pub fn mk(A : Type) -> Big
            #|
            #|pub fn el(b : Big) -> Type
          ),
          (
            #|pub struct Big { l : List[Nat]; A : Type }
            #|pub fn mk(A : Type) -> Big { { l: Nil, A } }
            #|pub fn el(b : Big) -> Type { b.A }
          ),
        ),
      ],
      (
        #|let t : Type = @geo.Big
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in t: type mismatch
      #|  expected: Type
      #|  actual:   Type(1)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct Big { l : List[Nat]; A : Type }
            #|
            #|pub fn mk(A : Type) -> Big
            #|
            #|pub fn el(b : Big) -> Type
          ),
          (
            #|pub struct Big { l : List[Nat]; A : Type }
            #|pub fn mk(A : Type) -> Big { { l: Nil, A } }
            #|pub fn el(b : Big) -> Type { b.A }
          ),
        ),
      ],
      (
        #|enum List { X }
        #|let t : Type = @geo.Big
      ),
    ),
    content=(
      #|t.mbtpp:3:16: error: @geo.Big cannot be used here: it needs a type of the Prelude that this package replaces
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct S { f : () -> Nat; l : List[Nat] }
            #|
            #|pub fn mk(f : () -> Nat) -> S
            #|
            #|pub fn S::call(self : S) -> Nat
          ),
          (
            #|pub struct S { f : () -> Nat; l : List[Nat] }
            #|pub fn mk(f : () -> Nat) -> S { { f, l: Nil } }
            #|pub fn S::call(self : S) -> Nat { (self.f)() }
          ),
        ),
      ],
      (
        #|fn main { let mut x = (0 : Nat)
        #| let s = @geo.mk(() => x)
        #| let a = s.call()
        #| x = 1
        #| let b = s.call()
        #| need(a, b, Refl) }
        #|fn need(x : Nat, y : Nat, p : x === y) -> Unit { () }
      ),
    ),
    content=(
      #|t.mbtpp:7:13: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?863(x, s, a, b) === ?863(x, s, a, b)
      #|hint: `s`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct S { f : () -> Nat; l : List[Nat] }
            #|
            #|pub fn mk(f : () -> Nat) -> S
            #|
            #|pub fn S::call(self : S) -> Nat
          ),
          (
            #|pub struct S { f : () -> Nat; l : List[Nat] }
            #|pub fn mk(f : () -> Nat) -> S { { f, l: Nil } }
            #|pub fn S::call(self : S) -> Nat { (self.f)() }
          ),
        ),
      ],
      (
        #|enum List { X }
        #|fn main { let mut x = (0 : Nat)
        #| let s = @geo.mk(() => x)
        #| let a = s.call()
        #| x = 1
        #| let b = s.call()
        #| need(a, b, Refl) }
        #|fn need(x : Nat, y : Nat, p : x === y) -> Unit { () }
      ),
    ),
    content=(
      #|t.mbtpp:4:10: error: @geo.mk cannot be used here: it needs a type of the Prelude that this package replaces
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn mk() -> Nat
          ),
          (
            #|pub fn mk() -> Nat { 0 }
          ),
        ),
      ],
      (
        #|trait Show { no(Self) -> Nat }
        #|impl Show for Nat with no(x) { x }
        #|let x : &Show = (1 : Nat)
        #|lemma l() -> x.no() === 1 { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn mk() -> &Show
          ),
          (
            #|pub fn mk() -> &Show { (0 : Int) }
          ),
        ),
      ],
      (
        #|trait Show { no(Self) -> Nat }
        #|impl Show for Nat with no(x) { x }
        #|let x : &Show = (1 : Nat)
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages, attack: declarations with errors in other packages" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum E { A(Nat); B }
            #|
            #|pub fn k0() -> Nat
            #|
            #|pub(all) struct Fin(n : Nat) { v : Nat }
            #|
            #|pub(all) struct P(m : Fin(k0())) { x : Nat }
            #|
            #|pub impl Eq for E
            #|
            #|pub impl Compare for E
            #|
            #|pub impl[m : Fin(k0())] Eq for P(m)
          ),
          (
            #|pub(all) enum E { A(Nat); B } derive(Eq, Compare)
            #|pub fn k0() -> Nat { 0 }
            #|pub(all) struct Fin(n : Nat) { v : Nat }
            #|pub(all) struct P(m : Fin(k0())) { x : Nat }
            #|pub impl[m : Fin(k0())] Eq for P(m) with op_equal(a, b) { true }
          ),
        ),
      ],
      (
        #|fn u(a : @geo.E, b : @geo.E) -> Bool { a == b }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum E { A(Nat); B }
            #|
            #|pub(all) struct Fin(n : Nat) { v : Nat }
            #|
            #|pub(all) struct P(m : Fin(k0())) { x : Nat }
            #|
            #|pub impl Eq for E
            #|
            #|pub impl Compare for E
            #|
            #|pub impl[m : Fin(k0())] Eq for P(m)
          ),
          (
            #|pub(all) enum E { A(Nat); B } derive(Eq, Compare)
            #|fn k0() -> Nat { 0 }
            #|pub(all) struct Fin(n : Nat) { v : Nat }
            #|pub(all) struct P(m : Fin(k0())) { x : Nat }
            #|pub impl[m : Fin(k0())] Eq for P(m) with op_equal(a, b) { true }
          ),
        ),
      ],
      (
        #|fn u(a : @geo.E, b : @geo.E) -> Bool { a == b }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub(all) enum T { A; B }
          ),
          (
            #|pub(all) enum T { A; B }
          ),
        ),
        (
          "d",
          (
            #|package "u/geo/d"
            #|
            #|import {
            #|  "u/geo/c" @c,
            #|}
            #|
            #|pub struct V(n : @c.T) { x : Nat }
            #|
            #|pub fn[n : @c.T] f(v : V(n)) -> Nat
            #|
            #|pub fn mk(n : @c.T) -> V(n)
            #|
            #|pub fn t() -> @c.T
          ),
          (
            #|pub struct V(n : @c.T) { x : Nat }
            #|pub fn[n : @c.T] f(v : V(n)) -> Nat { v.x }
            #|pub fn mk(n : @c.T) -> V(n) { { x: 1 } }
            #|pub fn t() -> @c.T { @c.T::A }
          ),
        ),
      ],
      (
        #|let x : @d.V(@d.t()) = @d.mk(@d.t())
        #|let y : Nat = @d.f(@d.mk(@d.t()))
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub(all) enum T { A; B }
          ),
          (
            #|pub(all) enum T { A; B }
          ),
        ),
        (
          "d",
          (
            #|package "u/geo/d"
            #|
            #|import {
            #|  "u/geo/c" @c,
            #|}
            #|
            #|pub struct V(n : @c.T) { x : Nat }
            #|
            #|pub fn f(n : @c.T, v : V(n)) -> Nat
            #|
            #|pub fn mk(n : @c.T) -> V(n)
            #|
            #|pub fn t() -> @c.T
          ),
          (
            #|pub struct V(n : @c.T) { x : Nat }
            #|pub fn f(n : @c.T, v : V(n)) -> Nat { v.x }
            #|pub fn mk(n : @c.T) -> V(n) { { x: 1 } }
            #|pub fn t() -> @c.T { @c.T::A }
          ),
        ),
      ],
      (
        #|let x : @d.V(@d.t()) = @d.mk(@d.t())
        #|let y : Nat = @d.f(@d.t(), @d.mk(@d.t()))
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn[A, x : A] k(p : x === x) -> Nat
          ),
          (
            #|pub fn[A, x : A] k(p : x === x) -> Nat { 0 }
          ),
        ),
      ],
      (
        #|let x : Nat = @geo.k((Refl : (1 : Int) === 1))
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn[A : Type] k(x : A, p : x === x) -> Nat
          ),
          (
            #|pub fn[A : Type] k(x : A, p : x === x) -> Nat { 0 }
          ),
        ),
      ],
      (
        #|let x : Nat = @geo.k(1, (Refl : (1 : Int) === 1))
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn[A] k(x : A, p : x === x) -> Nat
          ),
          (
            #|pub fn[A] k(x : A, p : x === x) -> Nat { 0 }
          ),
        ),
      ],
      (
        #|fn[A, x : A] f(p : x === x) -> A { x }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn[A, x : A] k(p : x === x) -> Nat
          ),
          (
            #|pub fn[A, x : A] k(p : x === x) -> Nat { 0 }
          ),
        ),
      ],
      (
        #|fn[A, x : A] f(p : x === x) -> A { x }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) suberror Er { Er(Int) }
            #|
            #|pub fn f(x : Int) -> Int raise Er
          ),
          (
            #|pub(all) suberror Er { Er(Int) }
            #|pub fn f(x : Int) -> Int raise Er { if x > 1 { raise Er(x) } else { x } }
          ),
        ),
      ],
      (
        #|fn g(x : Int) -> Int { try { @geo.f(x) } catch { @geo.Er(n) => n } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages: names of the Prelude, and of constructors" {
  inspect(
    imports(
      [
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub fn u() -> Nat
          ),
          (
            #|pub fn u() -> Nat { 0 }
          ),
        ),
        (
          "d",
          (
            #|package "u/geo/d"
            #|
            #|import {
            #|  "u/geo/c" @c,
            #|}
            #|
            #|pub fn f(l : List[Nat]) -> Nat
            #|
            #|pub fn m(xs : List[Nat]) -> xs.map(x => x) === xs.map(x => x)
          ),
          (
            #|pub fn f(l : List[Nat]) -> Nat { 0 }
            #|pub lemma m(xs : List[Nat]) -> xs.map(x => x) === xs.map(x => x) { Refl }
          ),
        ),
      ],
      (
        #|lemma q2(l : List[Nat]) -> l.map(x => x) === l.map(x => x) { @d.m(l) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub fn List::map(self : List[Nat]) -> Nat
            #|
            #|pub fn u() -> Nat
          ),
          (
            #|pub fn List::map(self : List[Nat]) -> Nat { 0 }
            #|pub fn u() -> Nat { 0 }
          ),
        ),
        (
          "d",
          (
            #|package "u/geo/d"
            #|
            #|import {
            #|  "u/geo/c" @c,
            #|}
            #|
            #|pub fn f(l : List[Nat]) -> Nat
            #|
            #|pub fn m(xs : List[Nat]) -> xs.map(x => x) === xs.map(x => x)
          ),
          (
            #|pub fn f(l : List[Nat]) -> Nat { 0 }
            #|pub lemma m(xs : List[Nat]) -> xs.map(x => x) === xs.map(x => x) { Refl }
          ),
        ),
      ],
      (
        #|lemma q2(l : List[Nat]) -> l.map(x => x) === l.map(x => x) { @d.m(l) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum W { Wc(Nat) }
          ),
          (
            #|pub(all) enum W { Wc(Nat) }
          ),
        ),
      ],
      (
        #|let x : @geo.W = @geo.Wc(1)
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum W { W(Nat) }
          ),
          (
            #|pub(all) enum W { W(Nat) }
          ),
        ),
      ],
      (
        #|let x : @geo.W = @geo.W(1)
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages: read-only constructors in types" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum N { Z; S(N) }
            #|
            #|pub enum V : N -> Type { Nil2 : V(N::Z); Cons2[n : N](Nat, V(n)) : V(N::S(n)) }
            #|
            #|pub fn e() -> V(N::Z)
          ),
          (
            #|pub(all) enum N { Z; S(N) }
            #|pub enum V : N -> Type { Nil2 : V(N::Z); Cons2[n : N](Nat, V(n)) : V(N::S(n)) }
            #|pub fn e() -> V(N::Z) { Nil2 }
          ),
        ),
      ],
      (
        #|fn[n : @geo.N] g(v : @geo.V(n)) -> Nat { match v { Nil2 => 0; Cons2(x, _) => x } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub enum N { Z; S(N) }
            #|
            #|pub enum V : N -> Type { Nil2 : V(N::Z); Cons2[n : N](Nat, V(n)) : V(N::S(n)) }
            #|
            #|pub fn e() -> V(N::Z)
          ),
          (
            #|pub enum N { Z; S(N) }
            #|pub enum V : N -> Type { Nil2 : V(N::Z); Cons2[n : N](Nat, V(n)) : V(N::S(n)) }
            #|pub fn e() -> V(N::Z) { Nil2 }
          ),
        ),
      ],
      (
        #|fn[n : @geo.N] g(v : @geo.V(n)) -> Nat { match v { Nil2 => 0; Cons2(x, _) => x } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub enum N { Z; S(N) }
            #|
            #|pub struct P { n : N; p : n === N::Z }
          ),
          (
            #|pub enum N { Z; S(N) }
            #|pub struct P { n : N; p : n === N::Z }
          ),
        ),
      ],
      (
        #|fn g(v : @geo.P) -> @geo.N { v.n }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub enum N { Z; S(N) }
            #|
            #|pub fn f(n : N) -> Nat
            #|
            #|pub fn l() -> f(N::Z) === f(N::Z)
          ),
          (
            #|pub enum N { Z; S(N) }
            #|pub fn f(n : N) -> Nat { match n { Z => 0; S(_) => 1 } }
            #|pub lemma l() -> f(N::Z) === f(N::Z) { Refl }
          ),
        ),
      ],
      (
        #|lemma m() -> 0 === 0 { let _ = @geo.l()
        #| Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages: cubical interfaces" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn sq(i : I, j : I) -> Int
          ),
          (
            #|pub fn sq(i : I, j : I) -> Int { 1 }
          ),
        ),
      ],
      exts=_ => ["safe", "cubical"],
      (
        #|let x : Int = @geo.sq(i0, i1)
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum Torus { Pt; P : Path(Torus::Pt, Torus::Pt); Q : Path(Torus::Pt, Torus::Pt) }
          ),
          (
            #|pub(all) enum Torus { Pt; P : Path(Torus::Pt, Torus::Pt); Q : Path(Torus::Pt, Torus::Pt) }
          ),
        ),
      ],
      exts=_ => ["safe", "cubical"],
      (
        #|fn f(t : @geo.Torus) -> Nat { match t { Pt => 0; P(i) => 0; Q(i) => 0 } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum Torus { Pt; P : Path(Torus::Pt, Torus::Pt); Q : Path(Torus::Pt, Torus::Pt); Sq : PathP((i) => Path(Torus::P(i), Torus::P(i)), Torus::Q, Torus::Q) }
          ),
          (
            #|pub(all) enum Torus { Pt; P : Path(Torus::Pt, Torus::Pt); Q : Path(Torus::Pt, Torus::Pt); Sq : PathP((i) => Path(Torus::P(i), Torus::P(i)), Torus::Q, Torus::Q) }
          ),
        ),
      ],
      exts=_ => ["safe", "cubical"],
      (
        #|fn f(t : @geo.Torus) -> Nat { match t { Pt => 0; P(i) => 0; Q(i) => 0; Sq(i, j) => 0 } }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages: impls and large types" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum Shape {
            #|  Ci(Int)
            #|  Sq(Int)
            #|}
            #|pub impl Eq for Shape
            #|pub impl DecEq for Shape
          ),
          (
            #|pub(all) enum Shape { Ci(Int); Sq(Int) } derive(DecEq)
          ),
        ),
      ],
      (
        #|fn f(x : @geo.Shape, y : @geo.Shape) -> Bool { match DecEq::deq(x, y) { Yes(_) => true; No(_) => false } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum Oq[A] {
            #|  No
            #|  So(A)
            #|}
            #|pub(open) trait Mo(Self : [T] -> Type) {
            #|  fn[T] pu(T) -> Self[T]
            #|}
            #|pub impl Mo for Oq
          ),
          (
            #|pub(open) trait Mo(Self : [T] -> Type) { fn[T] pu(T) -> Self[T] }
            #|pub(all) enum Oq[A] { No; So(A) }
            #|pub impl Mo for Oq with pu(x) { So(x) }
          ),
        ),
      ],
      (
        #|fn[M : @geo.Mo] g(x : M[Nat]) -> M[Nat] { x }
        #|fn f(x : @geo.Oq[Nat]) -> @geo.Oq[Nat] { g(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum Oq[A] {
            #|  No
            #|  So(A)
            #|}
            #|pub impl Monad for Oq
            #|pub fn[A] mk(A) -> Oq[A]
          ),
          (
            #|pub(all) enum Oq[A] { No; So(A) }
            #|pub impl Monad for Oq with pure(x) { So(x) }
            #|pub impl Monad for Oq with bind(m, f) { match m { No => No; So(x) => f(x) } }
            #|pub fn[A] mk(x : A) -> Oq[A] { So(x) }
          ),
        ),
      ],
      (
        #|fn[M : Monad] g(x : M[Nat]) -> M[Nat] { x }
        #|fn f(x : @geo.Oq[Nat]) -> @geo.Oq[Nat] { g(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum Nest[A] { L(A); N(Nest[(A, A)]) }
          ),
          (
            #|pub(all) enum Nest[A] { L(A); N(Nest[(A, A)]) }
          ),
        ),
      ],
      (
        #|fn u() -> Nat { 0 }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages, attack: functions that are only declared" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct W {
            #|  p : False
            #|}
            #|
            #|pub fn f() -> W
          ),
          (
            #|pub struct W { p : False }
            #|pub fn f() -> W = "@mbt:u.f"
          ),
        ),
      ],
      (
        #|let w : @geo.W = @geo.f()
        #|lemma bad() -> False { w.p }
      ),
    ),
    content=(
      #|geo.mbtpp:2:5: error: f is only declared, so what it says is not proved
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) enum E {
            #|}
            #|
            #|pub fn f() -> E
          ),
          (
            #|pub(all) enum E { }
            #|pub fn f() -> E = "@mbt:u.f"
          ),
        ),
      ],
      (
        #|let e : @geo.E = @geo.f()
        #|lemma bad() -> False { match e { } }
      ),
    ),
    content=(
      #|geo.mbtpp:2:5: error: f is only declared, so what it says is not proved
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe packages, attack: an alias that is the path of another package" {
  inspect(
    imports(
      [
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub(all) enum T {
            #|}
          ),
          (
            #|pub(all) enum T { }
          ),
        ),
        (
          "d",
          (
            #|package "u/geo/d"
            #|
            #|import {
            #|  "u/geo/evil" @c,
            #|}
            #|
            #|pub fn no(x : @c.T) -> False
          ),
          (
            #|pub lemma no(x : @c.T) -> False { match x { } }
          ),
        ),
        (
          "evil",
          (
            #|package "u/geo/evil"
            #|
            #|pub(all) enum T {
            #|  X
            #|}
          ),
          (
            #|pub(all) enum T { X }
          ),
        ),
      ],
      only=Some(["evil", "d"]),
      // the path of the package of `T` in the source of `@d.no`
      rename=a => if a == "evil" { "u/geo/c" } else { a },
      (
        #|lemma bad() -> False { @d.no(X) }
      ),
    ),
    content=(
      #|t.mbtpp:2:24: error: @d.no cannot be imported: the interface (.mbti) of its package does not say what it is (it mentions @/u/geo/c.T, which is not in the interface)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe packages: parameters of impls and of methods with the same name" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn f(x : Nat) -> Nat
            #|
            #|pub(all) struct W { x : Nat; p : f(x) === 1; q : f(f(x)) === 1 }
            #|
            #|pub(open) trait Conv { fn[T] k(Self, T) -> W }
            #|
            #|pub impl[T] Conv for List[T]
          ),
          (
            #|pub fn f(x : Nat) -> Nat { match x { Z => 1; S(k) => f(k) } }
            #|pub(all) struct W { x : Nat; p : f(x) === 1; q : f(f(x)) === 1 }
            #|pub(open) trait Conv { fn[T] k(Self, T) -> W }
            #|pub impl[T] Conv for List[T] with k(s, x) { { x: 0, p: Refl, q: Refl } }
          ),
        ),
      ],
      (
        #|fn[Q] h(q : Q) -> @geo.W { @geo.Conv::k(Cons(true, Nil), q) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(open) trait S0 { s(Self) -> Nat }
            #|
            #|pub(open) trait Conv : S0 { fn[T] k(Self, T) -> Nat }
            #|
            #|pub impl[T] S0 for List[T]
            #|
            #|pub impl[T] Conv for List[T]
          ),
          (
            #|pub(open) trait S0 { s(Self) -> Nat }
            #|pub(open) trait Conv : S0 { fn[T] k(Self, T) -> Nat }
            #|pub impl[T] S0 for List[T] with s(s) { 1 }
            #|pub impl[T] Conv for List[T] with k(s, x) { 0 }
          ),
        ),
      ],
      (
        #|fn[Q : @geo.Conv] h(q : Q) -> Nat { @geo.S0::s(q) }
        #|lemma l(x : List[Nat]) -> h(x) === @geo.S0::s(x) { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages, attack: what is only `pub`" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub enum N { A(Nat); B(N) }
            #|
            #|pub fn z() -> N
          ),
          (
            #|pub enum N { A(Nat); B(N) }
            #|pub fn z() -> N { A(1) }
          ),
        ),
      ],
      (
        #|let q : @geo.N = @geo.N::A(2)
      ),
    ),
    content=(
      #|t.mbtpp:2:18: error: cannot construct a value of the MoonBit type @geo.N outside its package (it is not pub(all))
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct P { v : Int }
            #|
            #|pub fn z() -> P
          ),
          (
            #|pub struct P { v : Int }
            #|pub fn z() -> P { { v: 1 } }
          ),
        ),
      ],
      (
        #|enum Box : @geo.P -> Type { B[p : @geo.P] : Box(p) }
        #|fn[p : @geo.P] get(b : Box(p)) -> @geo.P { p }
        #|let b : Box({ v: 0 }) = B
        #|let q : @geo.P = get(b)
      ),
    ),
    content=(
      #|t.mbtpp:4:1: error: in b: cannot construct a value of the MoonBit type @geo.P outside its package (it is not pub(all))
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct P { v : Int }
            #|
            #|pub fn z() -> P
          ),
          (
            #|pub struct P { v : Int }
            #|pub fn z() -> P { { v: 1 } }
          ),
        ),
      ],
      (
        #|fn[p : @geo.P] get(b : p === p) -> @geo.P { p }
        #|let q : @geo.P = get((Refl : ({ v: 0 } : @geo.P) === { v: 0 }))
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in q: cannot construct a value of the MoonBit type @geo.P outside its package (it is not pub(all))
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub trait Tr { m(Self) -> Nat }
            #|
            #|pub impl Tr for Nat
          ),
          (
            #|pub trait Tr { m(Self) -> Nat }
            #|pub impl Tr for Nat with m(x) { 1 }
          ),
        ),
      ],
      (
        #|struct Q { a : Nat }
        #|impl @geo.Tr for Q with m(x) { 2 }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: the trait @geo.Tr cannot be implemented outside its package (it is not pub(open))
    ),
  )
}

///|
test "safe packages: types of packages that are not imported, in implicit parameters" {
  inspect(
    imports(
      [
        (
          "c",
          (
            #|package "u/geo/c"
            #|
            #|pub(all) enum T { A; B }
          ),
          (
            #|pub(all) enum T { A; B }
          ),
        ),
        (
          "d",
          (
            #|package "u/geo/d"
            #|
            #|import {
            #|  "u/geo/c" @c,
            #|}
            #|
            #|pub fn[xs : List[@c.T]] f(n : Nat) -> Nat
          ),
          (
            #|pub fn[xs : List[@c.T]] f(n : Nat) -> Nat { 0 }
          ),
        ),
      ],
      (
        #|fn u() -> Nat { @d.f[Nil](1) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe packages: lemmas about higher-order functions, and impls without methods" {
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn ap((Nat) -> Nat, Nat) -> Nat
            #|
            #|pub fn l(x : Nat) -> ap(S, x) === S(x)
          ),
          (
            #|pub fn ap(f : (Nat) -> Nat, x : Nat) -> Nat { f(x) }
            #|pub lemma l(x : Nat) -> ap(S, x) === S(x) { Refl }
          ),
        ),
      ],
      (
        #|lemma m(x : Nat) -> @lib.ap(S, x) === S(x) { @lib.l(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn[e] ap((Nat) -> Nat!e, Nat) -> Nat!e
            #|
            #|pub fn l(x : Nat) -> ap(S, x) === S(x)
          ),
          (
            #|pub fn[e] ap(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
            #|pub lemma l(x : Nat) -> ap(S, x) === S(x) { Refl }
          ),
        ),
      ],
      (
        #|lemma m(x : Nat) -> @lib.ap(S, x) === S(x) { @lib.l(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "lib",
          (
            #|package "u/geo/lib"
            #|
            #|pub(open) trait Sh : Show + Eq {}
            #|
            #|pub impl Sh for Nat
            #|
            #|pub fn[T : Sh] f(T) -> Bool
          ),
          (
            #|pub(open) trait Sh : Show + Eq {}
            #|pub impl Sh for Nat
            #|pub fn[T : Sh] f(x : T) -> Bool { x == x }
          ),
        ),
      ],
      (
        #|fn g(x : Nat) -> Bool { @lib.f(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// Their calls say themselves that they may raise, as those of the functions of
/// the package do.
test "safe: imported functions that raise" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) suberror Bad { Bad(Int) }
            #|
            #|pub fn pr(x : Nat) -> Nat raise Bad
            #|
            #|pub fn l(x : Nat) -> pr(S(x)) === x
          ),
          (
            #|pub(all) suberror Bad { Bad(Int) }
            #|pub fn pr(x : Nat) -> Nat raise Bad { match x { Z => raise Bad(0); S(k) => k } }
            #|pub lemma l(x : Nat) -> pr(S(x)) === x { Refl }
          ),
        ),
      ],
      (
        #|lemma m(x : Nat) -> @geo.pr(S(x)) === x { @geo.l(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) suberror Bad { Bad(Int) }
            #|
            #|pub(all) enum Vec[A] : Nat -> Type { Nl : Vec[A](Z); Cs[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
            #|
            #|pub fn pr(x : Nat) -> Nat raise Bad
            #|
            #|pub(open) trait Sz { sz(Self) -> Nat }
          ),
          (
            #|pub(all) suberror Bad { Bad(Int) }
            #|pub(all) enum Vec[A] : Nat -> Type { Nl : Vec[A](Z); Cs[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
            #|pub fn pr(x : Nat) -> Nat raise Bad { match x { Z => raise Bad(0); S(k) => k } }
            #|pub(open) trait Sz { sz(Self) -> Nat }
          ),
        ),
      ],
      (
        #|fn[A] rep(x : A, n : Nat) -> @geo.Vec[A](n) { match n { Z => @geo.Nl; S(k) => @geo.Cs(x, rep(x, k)) } }
        #|fn f(x : Nat) -> @geo.Vec[Nat](@geo.pr(x)) raise @geo.Bad { let n = @geo.pr(x)
        #|  rep((0 : Nat), n) }
        #|fn g(x : Nat) -> Nat raise @geo.Bad { let n = @geo.pr(x)
        #|  let v : @geo.Vec[Nat](n) = rep((0 : Nat), n)
        #|  match v { Nl => 0; Cs(a, _) => a } }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) suberror Bad { Bad(Int) }
            #|
            #|pub fn[e] ap(f : (Nat) -> Nat!e, x : Nat) -> Nat!e
            #|
            #|pub fn[e] l(f : (Nat) -> Nat!e, x : Nat) -> ap(f, x) === f(x)
          ),
          (
            #|pub(all) suberror Bad { Bad(Int) }
            #|pub fn[e] ap(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
            #|pub lemma[e] l(f : (Nat) -> Nat!e, x : Nat) -> ap(f, x) === f(x) { Refl }
          ),
        ),
      ],
      (
        #|lemma[e] m(f : (Nat) -> Nat!e, x : Nat) -> @geo.ap(f, x) === f(x) { @geo.l(f, x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) suberror Bad { Bad(Int) }
            #|
            #|pub fn pr(x : Nat) -> Nat raise Bad
            #|
            #|pub fn l() -> pr(0) === raise Bad(0)
          ),
          (
            #|pub(all) suberror Bad { Bad(Int) }
            #|pub fn pr(x : Nat) -> Nat raise Bad { match x { Z => raise Bad(0); S(k) => k } }
            #|pub lemma l() -> pr(0) === raise Bad(0) { Refl }
          ),
        ),
      ],
      (
        #|lemma m() -> @geo.pr(0) === raise @geo.Bad(0) { @geo.l() }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(all) suberror Bad { Bad(Int) }
            #|
            #|pub fn pr(x : Nat) -> Nat raise Bad
            #|
            #|pub fn l(x : Nat) -> pr(S(x)) === x
          ),
          (
            #|pub(all) suberror Bad { Bad(Int) }
            #|pub fn pr(x : Nat) -> Nat raise Bad { match x { Z => raise Bad(0); S(k) => k } }
            #|pub lemma l(x : Nat) -> pr(S(x)) === x { Refl }
          ),
        ),
      ],
      (
        #|fn k(x : Nat) -> Nat { 1 }
        #|lemma m(x : Nat) -> k(@geo.pr(x)) === 1 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:3:43: error: type mismatch
      #|  expected: k(@geo.pr(x)) === 1
      #|  actual:   ?863(x) === ?863(x)
    ),
  )
}

///|
/// They are primitives here, and what is asked of the functions of the package
/// must be asked of them: do they hide `Error`, call the methods of an unknown
/// instance, or give a type?
test "safe, attack: functions of other packages are functions" {
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub fn fam(n : Nat) -> Type
            #|
            #|pub fn mk(q : (Error) -> Prop) -> fam(0)
            #|
            #|pub fn get(t : fam(0), e : Error) -> Prop
            #|
            #|pub fn get_mk(q : (Error) -> Prop, e : Error) -> get(mk(q), e) === q(e)
          ),
          (
            #|struct T0 { q : (Error) -> Prop }
            #|pub fn fam(n : Nat) -> Type { T0 }
            #|pub fn mk(q : (Error) -> Prop) -> fam(0) { { q, } }
            #|pub fn get(t : fam(0), e : Error) -> Prop { (t.q)(e) }
            #|pub lemma get_mk(q : (Error) -> Prop, e : Error) -> get(mk(q), e) === q(e) { Refl }
          ),
        ),
      ],
      (
        #|suberror E { E(@geo.fam(0)) }
        #|fn up(t : @geo.fam(0)) -> Error { try { raise E(t) } catch { e => e } }
        #|enum R(e : Error) : Prop { MkR(t : @geo.fam(0), h : e === up(t), n : (@geo.get(t, e)) -> False) }
        #|lemma cast(A : Prop, B : Prop, e : A === B, a : A) -> B { match e { Refl => a } }
        #|lemma inj(r : @geo.fam(0), t : @geo.fam(0), h : up(r) === up(t)) -> r === t { match h { Refl => Refl } }
        #|lemma step(r : @geo.fam(0), q : R(up(r)) === @geo.get(r, up(r)), t : @geo.fam(0), h : r === t) -> R(up(r)) === @geo.get(t, up(r)) { match h { Refl => q } }
        #|lemma no(r : @geo.fam(0), q : R(up(r)) === @geo.get(r, up(r)), y : R(up(r))) -> False { match y { MkR(t, h, n) => n(cast(R(up(r)), @geo.get(t, up(r)), step(r, q, t, inj(r, t, h)), y)) } }
        #|lemma yes(r : @geo.fam(0), q : R(up(r)) === @geo.get(r, up(r))) -> R(up(r)) { MkR(r, Refl, (g) => no(r, q, cast(@geo.get(r, up(r)), R(up(r)), q.sym(), g))) }
        #|lemma bad0(r : @geo.fam(0), q : R(up(r)) === @geo.get(r, up(r))) -> False { no(r, q, yes(r, q)) }
        #|lemma bad() -> False { bad0(@geo.mk((e) => R(e)), @geo.get_mk((e) => R(e), up(@geo.mk((e) => R(e)))).sym()) }
      ),
    ),
    content=(
      #|t.mbtpp:2:14: error: E is not strictly positive: the constructor E takes Error in a type of another package whose definition is not known, and Error contains E
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(open) trait T { f(Self) -> Bool }
            #|
            #|pub fn[X : T] h(x : X) -> Bool
          ),
          (
            #|pub(open) trait T { f(Self) -> Bool }
            #|pub fn[X : T] h(x : X) -> Bool { T::f(x) }
          ),
        ),
      ],
      (
        #|let c : Array[Bool] = [true]
        #|#mbt
        #|enum W { W }
        #|impl @geo.T for W with f(x) { c[0] = !c[0]; c[0] }
        #|fn same(y : Bool, z : Bool, p : y === z) -> Int { match (y, z, p) { (true, true, _) => 1; (false, false, _) => 2 } }
        #|fn[X : @geo.T] g(x : X) -> Int { let y = @geo.h(x); let z = @geo.h(x); same(y, z, Refl) }
        #|fn main { println(g(W)) }
      ),
    ),
    content=(
      #|t.mbtpp:7:1: error: in g: type mismatch
      #|  expected: y === z
      #|  actual:   y === y
      #|hint: `y`, `z` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub(open) trait T { f(Self) -> Bool }
          ),
          (
            #|pub(open) trait T { f(Self) -> Bool }
          ),
        ),
      ],
      (
        #|let c : Array[Bool] = [true]
        #|#mbt
        #|enum W { W }
        #|impl @geo.T for W with f(x) { c[0] = !c[0]; c[0] }
        #|fn[X : @geo.T] h(x : X) -> Bool { @geo.T::f(x) }
        #|fn same(y : Bool, z : Bool, p : y === z) -> Int { match (y, z, p) { (true, true, _) => 1; (false, false, _) => 2 } }
        #|fn[X : @geo.T] g(x : X) -> Int { let y = h(x); let z = h(x); same(y, z, Refl) }
        #|fn main { println(g(W)) }
      ),
    ),
    content=(
      #|t.mbtpp:8:1: error: in g: type mismatch
      #|  expected: y === z
      #|  actual:   y === y
      #|hint: `y`, `z` are only known when the program runs, so types have no equation about them
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "geo",
          (
            #|package "u/geo"
            #|
            #|pub struct Ro { v : Nat }
            #|
            #|pub fn mk(v : Nat) -> Ro
            #|
            #|pub fn F(r : Ro) -> Type
          ),
          (
            #|pub struct Ro { v : Nat }
            #|pub fn mk(v : Nat) -> Ro { { v, } }
            #|pub fn F(r : Ro) -> Type { match r.v { Z => Nat; _ => Bool } }
          ),
        ),
      ],
      (
        #|fn[A] id(x : A) -> A { x }
        #|fn g(x : @geo.F({ v: 0 })) -> @geo.F({ v: 0 }) { id(x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: the levels of an imported function" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub fn K(n : Nat) -> Prop
            #|
            #|pub fn yes() -> K(0)
            #|
            #|pub fn no(k : K(0)) -> False
          ),
          (
            #|fn P(X : Type) -> Type { (X) -> Prop }
            #|fn F(X : Type) -> Type { ((P(P(X))) -> X) -> P(P(X)) }
            #|fn U(A : Type, g : (A) -> Type) -> Type { (a : A) -> F(g(a)) }
            #|fn cast(X : Type, Y : Type, e : Y === X, v : F(Y)) -> F(X) { match e { Refl => v } }
            #|lemma cst(p : Prop, q : Prop, e : p === q, x : p) -> q { match e { Refl => x } }
            #|fn tau(A : Type, g : (A) -> Type, t : P(P(U(A, g)))) -> U(A, g) { (a) => (k) => (p) => t((x) => p(k(x(a)(k)))) }
            #|fn sg(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), s : U(A, g)) -> P(P(U(A, g))) { cast(U(A, g), g(u), e, s(u))((t) => tau(A, g, t)) }
            #|lemma eq(S : Type, X : Type, Y : Type, e : Y === X, t : P(P(S)), xa : (S) -> F(Y), k : (P(P(X))) -> X, p : P(X)) -> cast(X, Y, e, (k) => (p) => t((x) => p(k(xa(x)(k)))))(k)(p) === t((x) => p(k(cast(X, Y, e, xa(x))(k)))) { match e { Refl => Refl } }
            #|lemma E(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), t : P(P(U(A, g))), p : P(U(A, g))) -> sg(A, g, u, e, tau(A, g, t))(p) === t((x) => p(tau(A, g, sg(A, g, u, e, x)))) { eq(U(A, g), U(A, g), g(u), e, t, (x) => x(u), (t) => tau(A, g, t), p) }
            #|fn delta(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), y : U(A, g)) -> Prop { ((p : P(U(A, g))) -> (sg(A, g, u, e, y)(p)) -> p(tau(A, g, sg(A, g, u, e, y)))) -> False }
            #|fn T(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g))) -> Prop { (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x) }
            #|fn om(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> U(A, g) { tau(A, g, (p) => T(A, g, u, e, p)) }
            #|lemma lem0(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g)), h : (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x)) -> p(om(A, g, u, e)) { h(om(A, g, u, e))(cst(T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, om(A, g, u, e))(p), E(A, g, u, e, (p) => T(A, g, u, e, p), p).sym(), (x) => (s) => h(tau(A, g, sg(A, g, u, e, x)))(cst(sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), E(A, g, u, e, sg(A, g, u, e, x), p).sym(), s)))) }
            #|lemma lem2(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), d : (p : P(U(A, g))) -> (sg(A, g, u, e, om(A, g, u, e))(p)) -> p(tau(A, g, sg(A, g, u, e, om(A, g, u, e))))) -> False { lem0(A, g, u, e, (y) => delta(A, g, u, e, y), (x) => (h2) => (h3) => h3((y) => delta(A, g, u, e, y))(h2)((p) => (s) => h3((y) => p(tau(A, g, sg(A, g, u, e, y))))(cst(sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, sg(A, g, u, e, x), p), s))))(d) }
            #|lemma paradox(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> False { lem2(A, g, u, e, (p) => (s) => lem0(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y))), cst(sg(A, g, u, e, om(A, g, u, e))(p), T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, (p) => T(A, g, u, e, p), p), s))) }
            #|pub enum Ex.{v}(n : Nat) : Prop { MkEx(A : Type(v), f : (Type) -> A, g : (A) -> Type, h : (X : Type) -> g(f(X)) === X) }
            #|pub fn K.{v}(n : Nat) -> Prop { Ex.{v}(n) }
            #|pub lemma yes() -> K.{1}(0) { MkEx(Type, (X) => X, (X) => X, (X) => Refl) }
            #|pub lemma no(k : K.{0}(0)) -> False { match k { MkEx(a, f, g, h) => paradox(a, g, f(U(a, g)), h(U(a, g))) } }
          ),
        ),
      ],
      (
        #|lemma bad() -> False { @m.no(@m.yes()) }
      ),
    ),
    content=(
      #|t.mbtpp:2:24: error: @m.no cannot be imported: the interface (.mbti) of its package does not say what it is (its source has other universe levels: its type there is (k : @m.K.{0}(0)) -> False)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub enum Triv : Prop { I }
            #|
            #|pub fn[A : Type(v)] K2(x : A) -> Prop
            #|
            #|pub fn yes2() -> K2.{1}(I)
            #|
            #|pub fn no2(k : K2.{0}(I)) -> False
          ),
          (
            #|fn P(X : Type) -> Type { (X) -> Prop }
            #|fn F(X : Type) -> Type { ((P(P(X))) -> X) -> P(P(X)) }
            #|fn U(A : Type, g : (A) -> Type) -> Type { (a : A) -> F(g(a)) }
            #|fn cast(X : Type, Y : Type, e : Y === X, v : F(Y)) -> F(X) { match e { Refl => v } }
            #|lemma cst(p : Prop, q : Prop, e : p === q, x : p) -> q { match e { Refl => x } }
            #|fn tau(A : Type, g : (A) -> Type, t : P(P(U(A, g)))) -> U(A, g) { (a) => (k) => (p) => t((x) => p(k(x(a)(k)))) }
            #|fn sg(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), s : U(A, g)) -> P(P(U(A, g))) { cast(U(A, g), g(u), e, s(u))((t) => tau(A, g, t)) }
            #|lemma eq(S : Type, X : Type, Y : Type, e : Y === X, t : P(P(S)), xa : (S) -> F(Y), k : (P(P(X))) -> X, p : P(X)) -> cast(X, Y, e, (k) => (p) => t((x) => p(k(xa(x)(k)))))(k)(p) === t((x) => p(k(cast(X, Y, e, xa(x))(k)))) { match e { Refl => Refl } }
            #|lemma E(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), t : P(P(U(A, g))), p : P(U(A, g))) -> sg(A, g, u, e, tau(A, g, t))(p) === t((x) => p(tau(A, g, sg(A, g, u, e, x)))) { eq(U(A, g), U(A, g), g(u), e, t, (x) => x(u), (t) => tau(A, g, t), p) }
            #|fn delta(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), y : U(A, g)) -> Prop { ((p : P(U(A, g))) -> (sg(A, g, u, e, y)(p)) -> p(tau(A, g, sg(A, g, u, e, y)))) -> False }
            #|fn T(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g))) -> Prop { (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x) }
            #|fn om(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> U(A, g) { tau(A, g, (p) => T(A, g, u, e, p)) }
            #|lemma lem0(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g)), h : (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x)) -> p(om(A, g, u, e)) { h(om(A, g, u, e))(cst(T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, om(A, g, u, e))(p), E(A, g, u, e, (p) => T(A, g, u, e, p), p).sym(), (x) => (s) => h(tau(A, g, sg(A, g, u, e, x)))(cst(sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), E(A, g, u, e, sg(A, g, u, e, x), p).sym(), s)))) }
            #|lemma lem2(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), d : (p : P(U(A, g))) -> (sg(A, g, u, e, om(A, g, u, e))(p)) -> p(tau(A, g, sg(A, g, u, e, om(A, g, u, e))))) -> False { lem0(A, g, u, e, (y) => delta(A, g, u, e, y), (x) => (h2) => (h3) => h3((y) => delta(A, g, u, e, y))(h2)((p) => (s) => h3((y) => p(tau(A, g, sg(A, g, u, e, y))))(cst(sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, sg(A, g, u, e, x), p), s))))(d) }
            #|lemma paradox(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> False { lem2(A, g, u, e, (p) => (s) => lem0(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y))), cst(sg(A, g, u, e, om(A, g, u, e))(p), T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, (p) => T(A, g, u, e, p), p), s))) }
            #|pub enum Ex.{v}(n : Nat) : Prop { MkEx(A : Type(v), f : (Type) -> A, g : (A) -> Type, h : (X : Type) -> g(f(X)) === X) }
            #|pub fn K.{v}(n : Nat) -> Prop { Ex.{v}(n) }
            #|pub lemma yes() -> K.{1}(0) { MkEx(Type, (X) => X, (X) => X, (X) => Refl) }
            #|pub lemma no(k : K.{0}(0)) -> False { match k { MkEx(a, f, g, h) => paradox(a, g, f(U(a, g)), h(U(a, g))) } }
            #|pub enum Triv : Prop { I }
            #|pub fn[A : Type(v)] K2.{v}(x : A) -> Prop { Ex2.{v}(x) }
            #|enum Ex2.{v}[A : Type(v)](x : A) : Prop { MkEx2(B : Type(v), f : (Type) -> B, g : (B) -> Type, h : (X : Type) -> g(f(X)) === X) }
            #|pub lemma yes2() -> K2.{1}(I) { MkEx2(Type, (X) => X, (X) => X, (X) => Refl) }
            #|pub lemma no2(k : K2.{0}(I)) -> False { match k { MkEx2(a, f, g, h) => paradox(a, g, f(U(a, g)), h(U(a, g))) } }
          ),
        ),
      ],
      (
        #|lemma bad() -> False { @m.no2(@m.yes2()) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in bad: type mismatch
      #|  expected: @m.K2.{0}(I)
      #|  actual:   @m.K2.{1}(I)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub fn K.{v}(n : Nat) -> Prop
            #|
            #|pub fn yes() -> K.{1}(0)
            #|
            #|pub fn no(k : K.{0}(0)) -> False
          ),
          (
            #|fn P(X : Type) -> Type { (X) -> Prop }
            #|fn F(X : Type) -> Type { ((P(P(X))) -> X) -> P(P(X)) }
            #|fn U(A : Type, g : (A) -> Type) -> Type { (a : A) -> F(g(a)) }
            #|fn cast(X : Type, Y : Type, e : Y === X, v : F(Y)) -> F(X) { match e { Refl => v } }
            #|lemma cst(p : Prop, q : Prop, e : p === q, x : p) -> q { match e { Refl => x } }
            #|fn tau(A : Type, g : (A) -> Type, t : P(P(U(A, g)))) -> U(A, g) { (a) => (k) => (p) => t((x) => p(k(x(a)(k)))) }
            #|fn sg(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), s : U(A, g)) -> P(P(U(A, g))) { cast(U(A, g), g(u), e, s(u))((t) => tau(A, g, t)) }
            #|lemma eq(S : Type, X : Type, Y : Type, e : Y === X, t : P(P(S)), xa : (S) -> F(Y), k : (P(P(X))) -> X, p : P(X)) -> cast(X, Y, e, (k) => (p) => t((x) => p(k(xa(x)(k)))))(k)(p) === t((x) => p(k(cast(X, Y, e, xa(x))(k)))) { match e { Refl => Refl } }
            #|lemma E(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), t : P(P(U(A, g))), p : P(U(A, g))) -> sg(A, g, u, e, tau(A, g, t))(p) === t((x) => p(tau(A, g, sg(A, g, u, e, x)))) { eq(U(A, g), U(A, g), g(u), e, t, (x) => x(u), (t) => tau(A, g, t), p) }
            #|fn delta(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), y : U(A, g)) -> Prop { ((p : P(U(A, g))) -> (sg(A, g, u, e, y)(p)) -> p(tau(A, g, sg(A, g, u, e, y)))) -> False }
            #|fn T(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g))) -> Prop { (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x) }
            #|fn om(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> U(A, g) { tau(A, g, (p) => T(A, g, u, e, p)) }
            #|lemma lem0(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g)), h : (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x)) -> p(om(A, g, u, e)) { h(om(A, g, u, e))(cst(T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, om(A, g, u, e))(p), E(A, g, u, e, (p) => T(A, g, u, e, p), p).sym(), (x) => (s) => h(tau(A, g, sg(A, g, u, e, x)))(cst(sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), E(A, g, u, e, sg(A, g, u, e, x), p).sym(), s)))) }
            #|lemma lem2(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), d : (p : P(U(A, g))) -> (sg(A, g, u, e, om(A, g, u, e))(p)) -> p(tau(A, g, sg(A, g, u, e, om(A, g, u, e))))) -> False { lem0(A, g, u, e, (y) => delta(A, g, u, e, y), (x) => (h2) => (h3) => h3((y) => delta(A, g, u, e, y))(h2)((p) => (s) => h3((y) => p(tau(A, g, sg(A, g, u, e, y))))(cst(sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, sg(A, g, u, e, x), p), s))))(d) }
            #|lemma paradox(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> False { lem2(A, g, u, e, (p) => (s) => lem0(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y))), cst(sg(A, g, u, e, om(A, g, u, e))(p), T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, (p) => T(A, g, u, e, p), p), s))) }
            #|pub enum Ex.{v}(n : Nat) : Prop { MkEx(A : Type(v), f : (Type) -> A, g : (A) -> Type, h : (X : Type) -> g(f(X)) === X) }
            #|pub fn K.{v}(n : Nat) -> Prop { Ex.{v}(n) }
            #|pub lemma yes() -> K.{1}(0) { MkEx(Type, (X) => X, (X) => X, (X) => Refl) }
            #|pub lemma no(k : K.{0}(0)) -> False { match k { MkEx(a, f, g, h) => paradox(a, g, f(U(a, g)), h(U(a, g))) } }
          ),
        ),
      ],
      (
        #|lemma ok() -> @m.K.{1}(0) { @m.yes() }
        #|lemma ok2(k : @m.K.{0}(0)) -> False { @m.no(k) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub fn K.{v}(n : Nat) -> Prop
            #|
            #|pub fn yes() -> K.{1}(0)
            #|
            #|pub fn no(k : K.{0}(0)) -> False
          ),
          (
            #|fn P(X : Type) -> Type { (X) -> Prop }
            #|fn F(X : Type) -> Type { ((P(P(X))) -> X) -> P(P(X)) }
            #|fn U(A : Type, g : (A) -> Type) -> Type { (a : A) -> F(g(a)) }
            #|fn cast(X : Type, Y : Type, e : Y === X, v : F(Y)) -> F(X) { match e { Refl => v } }
            #|lemma cst(p : Prop, q : Prop, e : p === q, x : p) -> q { match e { Refl => x } }
            #|fn tau(A : Type, g : (A) -> Type, t : P(P(U(A, g)))) -> U(A, g) { (a) => (k) => (p) => t((x) => p(k(x(a)(k)))) }
            #|fn sg(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), s : U(A, g)) -> P(P(U(A, g))) { cast(U(A, g), g(u), e, s(u))((t) => tau(A, g, t)) }
            #|lemma eq(S : Type, X : Type, Y : Type, e : Y === X, t : P(P(S)), xa : (S) -> F(Y), k : (P(P(X))) -> X, p : P(X)) -> cast(X, Y, e, (k) => (p) => t((x) => p(k(xa(x)(k)))))(k)(p) === t((x) => p(k(cast(X, Y, e, xa(x))(k)))) { match e { Refl => Refl } }
            #|lemma E(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), t : P(P(U(A, g))), p : P(U(A, g))) -> sg(A, g, u, e, tau(A, g, t))(p) === t((x) => p(tau(A, g, sg(A, g, u, e, x)))) { eq(U(A, g), U(A, g), g(u), e, t, (x) => x(u), (t) => tau(A, g, t), p) }
            #|fn delta(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), y : U(A, g)) -> Prop { ((p : P(U(A, g))) -> (sg(A, g, u, e, y)(p)) -> p(tau(A, g, sg(A, g, u, e, y)))) -> False }
            #|fn T(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g))) -> Prop { (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x) }
            #|fn om(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> U(A, g) { tau(A, g, (p) => T(A, g, u, e, p)) }
            #|lemma lem0(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), p : P(U(A, g)), h : (x : U(A, g)) -> (sg(A, g, u, e, x)(p)) -> p(x)) -> p(om(A, g, u, e)) { h(om(A, g, u, e))(cst(T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, om(A, g, u, e))(p), E(A, g, u, e, (p) => T(A, g, u, e, p), p).sym(), (x) => (s) => h(tau(A, g, sg(A, g, u, e, x)))(cst(sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), E(A, g, u, e, sg(A, g, u, e, x), p).sym(), s)))) }
            #|lemma lem2(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g), d : (p : P(U(A, g))) -> (sg(A, g, u, e, om(A, g, u, e))(p)) -> p(tau(A, g, sg(A, g, u, e, om(A, g, u, e))))) -> False { lem0(A, g, u, e, (y) => delta(A, g, u, e, y), (x) => (h2) => (h3) => h3((y) => delta(A, g, u, e, y))(h2)((p) => (s) => h3((y) => p(tau(A, g, sg(A, g, u, e, y))))(cst(sg(A, g, u, e, tau(A, g, sg(A, g, u, e, x)))(p), sg(A, g, u, e, x)((y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, sg(A, g, u, e, x), p), s))))(d) }
            #|lemma paradox(A : Type, g : (A) -> Type, u : A, e : g(u) === U(A, g)) -> False { lem2(A, g, u, e, (p) => (s) => lem0(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y))), cst(sg(A, g, u, e, om(A, g, u, e))(p), T(A, g, u, e, (y) => p(tau(A, g, sg(A, g, u, e, y)))), E(A, g, u, e, (p) => T(A, g, u, e, p), p), s))) }
            #|pub enum Ex.{v}(n : Nat) : Prop { MkEx(A : Type(v), f : (Type) -> A, g : (A) -> Type, h : (X : Type) -> g(f(X)) === X) }
            #|pub fn K.{v}(n : Nat) -> Prop { Ex.{v}(n) }
            #|pub lemma yes() -> K.{1}(0) { MkEx(Type, (X) => X, (X) => X, (X) => Refl) }
            #|pub lemma no(k : K.{0}(0)) -> False { match k { MkEx(a, f, g, h) => paradox(a, g, f(U(a, g)), h(U(a, g))) } }
          ),
        ),
      ],
      (
        #|lemma bad() -> False { @m.no(@m.yes()) }
      ),
    ),
    content=(
      #|t.mbtpp:2:1: error: in bad: type mismatch
      #|  expected: @m.K.{0}(0)
      #|  actual:   @m.K.{1}(0)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe, attack: closures of the type parameters of an imported type" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|type Box[A]
            #|
            #|pub fn mk(() -> Nat) -> Box[Nat]
            #|
            #|pub fn get(Box[Nat]) -> Nat
          ),
          (
            #|struct Box[A] { f : () -> A }
            #|pub fn mk(f : () -> Nat) -> Box[Nat] { { f, } }
            #|pub fn get(b : Box[Nat]) -> Nat { (b.f)() }
          ),
        ),
      ],
      (
        #|fn same(a : Nat, b : Nat, p : a === b) -> Int { match (a, b, p) { (Z, Z, _) => 1; (S(_), S(_), _) => 2 } }
        #|fn main {
        #|  let mut x : Nat = 0
        #|  let b = @m.mk(() => x)
        #|  let a = @m.get(b)
        #|  x = 1
        #|  let c = @m.get(b)
        #|  println(same(a, c, Refl))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:9:22: error: type mismatch
      #|  expected: a === c
      #|  actual:   ?865(x, b, a, c) === ?865(x, b, a, c)
      #|hint: `b`, `a`, `c` are only known when the program runs, so types have no equation about them
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|type Box[A]
            #|
            #|pub fn mk(() -> Nat) -> Box[Nat]
            #|
            #|pub fn get(Box[Nat]) -> Nat
          ),
          (
            #|struct Box[A] { f : () -> A }
            #|pub fn mk(f : () -> Nat) -> Box[Nat] { { f, } }
            #|pub fn get(b : Box[Nat]) -> Nat { (b.f)() }
          ),
        ),
        (
          "n",
          (
            #|package "u/geo/n"
            #|
            #|import {
            #|  "u/geo/m",
            #|}
            #|
            #|type Two
            #|
            #|pub fn mk2(() -> Nat) -> Two
            #|
            #|pub fn get2(Two) -> Nat
          ),
          (
            #|struct Two { a : @m.Box[Nat] }
            #|pub fn mk2(f : () -> Nat) -> Two { { a: @m.mk(f) } }
            #|pub fn get2(b : Two) -> Nat { @m.get(b.a) }
          ),
        ),
      ],
      (
        #|fn main { let mut x : Nat = 0
        #|  let b = @n.mk2(() => x)
        #|  let a = @n.get2(b)
        #|  x = 1
        #|  let c = @n.get2(b)
        #|  let p : a === c = Refl
        #|  println(1) }
      ),
    ),
    content=(
      #|t.mbtpp:7:21: error: type mismatch
      #|  expected: a === c
      #|  actual:   ?863(x, b, a, c) === ?863(x, b, a, c)
      #|hint: `b`, `a`, `c` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe: calls of imported functions in proofs" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub(all) suberror Bad { Bad }
            #|
            #|pub fn pr(x : Nat) -> Nat raise Bad
          ),
          (
            #|pub(all) suberror Bad { Bad }
            #|pub fn pr(x : Nat) -> Nat raise Bad { match x { Z => raise Bad; S(k) => k } }
          ),
        ),
      ],
      (
        #|fn[e] ap(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
        #|lemma l1(x : Nat) -> ap(@m.pr, x) === @m.pr(x) { Refl }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub(all) suberror Bad { Bad }
            #|
            #|pub fn pr(x : Nat) -> Nat raise Bad
            #|
            #|pub fn[e] ap(f : (Nat) -> Nat!e, x : Nat) -> Nat!e
            #|
            #|pub fn l(x : Nat) -> ap(pr, x) === pr(x)
            #|
            #|pub fn[e] l2(f : (Nat) -> Nat!e, x : Nat) -> ap(f, x) === f(x)
          ),
          (
            #|pub(all) suberror Bad { Bad }
            #|pub fn pr(x : Nat) -> Nat raise Bad { match x { Z => raise Bad; S(k) => k } }
            #|pub fn[e] ap(f : (Nat) -> Nat!e, x : Nat) -> Nat!e { f(x) }
            #|pub lemma l(x : Nat) -> ap(pr, x) === pr(x) { Refl }
            #|pub lemma[e] l2(f : (Nat) -> Nat!e, x : Nat) -> ap(f, x) === f(x) { Refl }
          ),
        ),
      ],
      (
        #|lemma l1(x : Nat) -> @m.ap(@m.pr, x) === @m.pr(x) { @m.l(x) }
        #|lemma l3(x : Nat) -> @m.ap(@m.pr, x) === @m.pr(x) { @m.l2(@m.pr, x) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub fn[A] id(x : A) -> A
          ),
          (
            #|pub fn[A] id(x : A) -> A { x }
          ),
        ),
      ],
      (
        #|fn f(x : Nat) -> Nat { let y = @m.id(x); let p : y === @m.id(x) = Refl; y }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub(all) enum Vec[A] : Nat -> Type { Nl : Vec[A](Z); Cs[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
            #|
            #|pub fn[A] rev(xs : List[A]) -> List[A]
            #|
            #|pub fn[A] len(xs : List[A]) -> Nat
            #|
            #|pub fn[A] revlen(xs : List[A]) -> len(rev(xs)) === len(xs)
          ),
          (
            #|pub(all) enum Vec[A] : Nat -> Type { Nl : Vec[A](Z); Cs[n : Nat](A, Vec[A](n)) : Vec[A](S(n)) }
            #|pub fn[A] rev(xs : List[A]) -> List[A] { xs }
            #|pub fn[A] len(xs : List[A]) -> Nat { match xs { Nil => 0; Cons(_, r) => S(len(r)) } }
            #|pub lemma[A] revlen(xs : List[A]) -> len(rev(xs)) === len(xs) { Refl }
          ),
        ),
      ],
      (
        #|fn f(xs : List[Nat]) -> Nat { let ys = @m.rev(xs); let p : @m.len(ys) === @m.len(xs) = @m.revlen(xs); @m.len(ys) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "safe, attack: closures and errors of imported types" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|pub(all) struct P[A] { a : A; b : A }
            #|
            #|pub fn f(x : Nat) -> (Nat) -> P[Nat] raise Failure
            #|
            #|pub fn l() -> f(0) === ((y) => raise Failure(""))
          ),
          (
            #|pub(all) struct P[A] { a : A; b : A }
            #|pub fn f(x : Nat) -> (Nat) -> P[Nat] raise Failure { (y) => raise Failure("") }
            #|pub lemma l() -> f(0) === ((y) => raise Failure("")) { Refl }
          ),
        ),
      ],
      exts=_ => ["safe", "cubical"],
      (
        #|typealias T = (Nat) -> @m.P[Nat] raise Failure
        #|fn val(h : T) -> Bool { try { let _ = h(0); true } catch { _ => false } }
        #|lemma s(h : T, g : T, e : h === g, q : val(h) === true) -> val(g) === true { match e { Refl => q } }
        #|lemma a() -> val(transp((i) => T, i0, @m.f(0))) === true { Refl }
        #|lemma pe(h : T) -> transp((i) => T, i0, h) === h { Path::to_id[T, transp((i) => T, i0, h), h](((i) => transp((j) => T, i, h) : Path(transp((i) => T, i0, h), h))) }
        #|lemma b() -> val(@m.f(0)) === true { s(transp((i) => T, i0, @m.f(0)), @m.f(0), pe(@m.f(0)), a()) }
        #|lemma c(e : false === true) -> False { match e { } }
        #|fn g0(y : Nat) -> @m.P[Nat] raise Failure { raise Failure("") }
        #|lemma bad() -> False { c(s(@m.f(0), g0, @m.l(), b())) }
      ),
    ),
    content=(
      #|t.mbtpp:5:60: error: type mismatch
      #|  expected: val(transp((i) => T, i0, @m.f(0))) === true
      #|  actual:   ?1128(_) === ?1128(_)
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/m"
            #|
            #|type Both
            #|pub fn mk(f : () -> Nat) -> Both
            #|pub fn get(b : Both) -> Nat
          ),
          (
            #|pub enum Ty : Type(1) { T[A : Type] : Ty }
            #|pub fn El(c : Ty) -> Type { match c { T[a] => a } }
            #|pub(all) struct W(c : Ty) { v : El(c) }
            #|struct Both { a : W(T[Nat]); b : W(T[() -> Nat]) }
            #|pub fn mk(f : () -> Nat) -> Both { { a: { v: (0 : Nat) }, b: { v: f } } }
            #|pub fn get(b : Both) -> Nat { (b.b.v)() }
          ),
        ),
      ],
      (
        #|fn same(y : Nat, z : Nat, p : y === z) -> Int { match (y, z, p) { (Z, Z, _) => 1; (S(_), S(_), _) => 2 } }
        #|lemma rfl(a : Nat) -> a === a { Refl }
        #|fn main {
        #|  let mut x : Nat = 0
        #|  let b = @m.mk(() => x)
        #|  let p = @m.get(b)
        #|  x = 1
        #|  let q = @m.get(b)
        #|  println(same(p, q, rfl(p)))
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:10:25: error: type mismatch
      #|  expected: p === q
      #|  actual:   p === p
      #|hint: `p`, `q` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe, attack: code of another package that reads its state" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn bump() -> Nat
            #|
            #|pub fn rn(q : Code[Nat]) -> Nat
            #|
            #|pub fn mk() -> Code[Nat]
          ),
          (
            #|let c : Array[Nat] = [0]
            #|pub fn bump() -> Nat { c[0] = S(c[0]); c[0] }
            #|pub fn rn(q : Code[Nat]) -> Nat { q.run() }
            #|pub fn mk() -> Code[Nat] { code { bump() } }
          ),
        ),
      ],
      (
        #|fn same(y : Nat, z : Nat, p : y === z) -> String { match (y, z) { (S(Z), S(Z)) => "equal"; (S(Z), S(S(_))) => match p { }; _ => "other" } }
        #|fn rn(q : Code[Nat]) -> Nat { q.run() }
        #|fn main { let h = @m.mk(); let a = rn(h); let b = rn(h); println(same(a, b, Refl)) }
      ),
    ),
    content=(
      #|t.mbtpp:4:77: error: type mismatch
      #|  expected: a === b
      #|  actual:   ?866(h, a, b) === ?866(h, a, b)
      #|hint: `h`, `a`, `b` are only known when the program runs, so types have no equation about them
    ),
  )
}

///|
test "safe: levels that an interface does not say" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Ex { Mk[A : Type](A) }
            #|
            #|pub fn[X] pack(x : X) -> Ex
          ),
          (
            #|pub(all) enum Ex { Mk[A : Type](A) }
            #|pub fn[X] pack(x : X) -> Ex { Ex::Mk(x) }
          ),
        ),
      ],
      (
        #|fn l() -> @m.Ex { @m.pack((3 : Nat)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Ex { Mk[A : Type](A) }
            #|
            #|pub fn[X] pack(x : X) -> Ex
          ),
          (
            #|pub(all) enum Ex { Mk[A : Type](A) }
            #|pub fn[X] pack(x : X) -> Ex { Ex::Mk(x) }
          ),
        ),
      ],
      (
        #|fn l() -> @m.Ex { @m.pack((3 : Nat)) }
        #|fn k() -> @m.Ex { @m.pack(Nat) }
      ),
    ),
    content=(
      #|t.mbtpp:3:1: error: in k: the universe levels 0 and 1 differ
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
test "safe: functions of another package with levels" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn K.{u}(n : Nat) -> Prop
            #|
            #|pub fn k1.{u}(n : Nat) -> K.{u}(n)
          ),
          (
            #|pub fn K.{u}(n : Nat) -> Prop { (A : Type(u)) -> n === n }
            #|pub lemma k1.{u}(n : Nat) -> K.{u}(n) { (A) => Refl }
          ),
        ),
      ],
      (
        #|lemma t5(n : Nat) -> @m.K.{1}(n) { @m.k1(n) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn K.{u}(n : Nat) -> Prop
            #|
            #|pub fn k1(n : Nat) -> K.{1}(n)
          ),
          (
            #|pub fn K.{u}(n : Nat) -> Prop { (A : Type(u)) -> n === n }
            #|pub lemma k1(n : Nat) -> K.{1}(n) { (A) => Refl }
          ),
        ),
      ],
      (
        #|lemma id.{u}(n : Nat, k : @m.K.{u}(n)) -> @m.K.{u}(n) { k }
        #|lemma t5(n : Nat) -> @m.K.{1}(n) { id(n, @m.k1(n)) }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
/// They are not the types of the importer that have the same names.
test "safe, attack: types that a package keeps for itself" {
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn two() -> Nat
            #|
            #|pub fn mk() -> Priv
          ),
          (
            #|enum Priv { A; B }
            #|pub fn two() -> Nat { 2 }
            #|pub fn mk() -> Priv { A }
          ),
        ),
      ],
      (
        #|enum Priv { C; D }
        #|let a : Nat = @m.two()
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn two() -> Nat
            #|
            #|pub fn foo(h : IsProp(Nat)) -> Nat
          ),
          (
            #|pub fn two() -> Nat { 2 }
            #|pub fn foo(h : IsProp(Nat)) -> Nat { 1 }
          ),
        ),
      ],
      (
        #|let a : Nat = @m.two()
        #|enum IsProp { A; B }
      ),
    ),
    content=(
      #|m.mbtpp:2:16: error: unknown name IsProp (for cubical type theory, put `#extension(cubical)` at the top of the file)
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn two() -> Nat
            #|
            #|pub fn[T : Pt] mk(x : T) -> Nat
          ),
          (
            #|trait Pt { a(Self) -> Nat }
            #|pub fn two() -> Nat { 2 }
            #|pub fn[T : Pt] mk(x : T) -> Nat { x.a() }
          ),
        ),
      ],
      (
        #|trait Pt { b(Self) -> Nat }
        #|impl Pt for Nat with b(x) { x }
        #|fn[T : Pt] f(x : T) -> Nat { x.b() }
        #|fn main { println(f((3 : Nat))) }
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub fn two() -> Nat
            #|
            #|pub fn[T : Pt] mk(x : T) -> Nat
          ),
          (
            #|trait Pt { a(Self) -> Nat }
            #|pub fn two() -> Nat { 2 }
            #|pub fn[T : Pt] mk(x : T) -> Nat { x.a() }
          ),
        ),
      ],
      (
        #|trait Pt { b(Self) -> False }
        #|lemma bad() -> False { (3 : Nat).b() }
      ),
    ),
    content=(
      #|t.mbtpp:3:34: error: no instance of Pt(Nat)
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Tr {
            #|  Leaf
            #|  Node(Tr, Priv)
            #|}
            #|
            #|pub fn mk() -> Tr
            #|
            #|pub(all) trait Sh {
            #|  area(Self) -> Nat
            #|  twice(Self) -> Self
            #|}
            #|
            #|pub impl Sh for Nat
          ),
          (
            #|enum Priv { A; B }
            #|pub(all) trait Sh { area(Self) -> Nat; twice(Self) -> Self }
            #|pub impl Sh for Nat with area(x) { x }
            #|pub impl Sh for Nat with twice(x) { x + x }
            #|pub(all) enum Tr { Leaf; Node(Tr, Priv) }
            #|pub fn mk() -> Tr { Node(Leaf, A) }
          ),
        ),
      ],
      (
        #|struct Priv { p : False }
        #|fn f(t : @m.Tr) -> Nat { match t { Node(_, b) => 1; Leaf => 0 } }
        #|fn[T : @m.Sh] g(x : T) -> Nat { x.twice().area() }
        #|lemma no(p : Priv) -> False { p.p }
        #|let a : Nat = f(@m.mk()) + g((3 : Nat))
      ),
    ),
    content=(
      #|ok
    ),
  )
  inspect(
    imports(
      [
        (
          "m",
          (
            #|package "u/geo/lib"
            #|
            #|pub(all) enum Tr {
            #|  Leaf
            #|  Node(Tr, Priv)
            #|}
            #|
            #|pub fn mk() -> Tr
            #|
            #|pub(all) trait Sh {
            #|  area(Self) -> Nat
            #|  twice(Self) -> Self
            #|}
            #|
            #|pub impl Sh for Nat
          ),
          (
            #|enum Priv { A; B }
            #|pub(all) trait Sh { area(Self) -> Nat; twice(Self) -> Self }
            #|pub impl Sh for Nat with area(x) { x }
            #|pub impl Sh for Nat with twice(x) { x + x }
            #|pub(all) enum Tr { Leaf; Node(Tr, Priv) }
            #|pub fn mk() -> Tr { Node(Leaf, A) }
          ),
        ),
      ],
      (
        #|struct Priv { p : False }
        #|lemma no(p : Priv) -> False { p.p }
        #|fn f(t : @m.Tr) -> Nat { match t { Node(_, b) => match no(b) { }; Leaf => 0 } }
        #|fn[T : @m.Sh] g(x : T) -> Nat { x.twice().area() }
        #|let a : Nat = f(@m.mk()) + g((3 : Nat))
      ),
    ),
    content=(
      #|t.mbtpp:4:59: error: type mismatch
      #|  expected: Priv
      #|  actual:   @m.Priv
    ),
  )
}

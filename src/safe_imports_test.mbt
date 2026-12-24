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
      #|t.mbtpp:24:29: error: @lib.mk is not imported: the interface (.mbti) of its package does not say what it is (it mentions @lib.W, which the imported interfaces do not define)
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
      #|t.mbtpp:24:29: error: @lib.mk is not imported: the interface (.mbti) of its package does not say what it is (it mentions @lib.W, which the imported interfaces do not define)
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
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: its interface does not say what it means in its package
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
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: its interface does not say what it means in its package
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
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: its interface does not say what it means in its package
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
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: its interface does not say what it means in its package
      #|hint: this is an error because of #extension(safe)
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
      #|t.mbtpp:3:1: error: bad uses @b.W, which cannot be imported: its interface does not say what it means in its package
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
      #|t.mbtpp:3:1: error: bad uses @lib.W, which cannot be imported: its interface does not say what it means in its package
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
      #|t.mbtpp:2:60: error: type @lib.M has no field p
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
      #|t.mbtpp:2:30: error: @lib.f is not imported: the interface (.mbti) of its package does not say what it is (its source has other labelled parameters)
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
      #|t.mbtpp:2:9: error: @lib.Is is not imported: the interface (.mbti) of its package does not say what it is (its source has other types for Zero)
      #|hint: this is an error because of #extension(safe)
    ),
  )
}

///|
/// The traversals of the terms: what a function does to the parts of a term
/// that it has nothing special to say about.

///|
/// Apply `f` to the subterms of `t`, with the number of binders above them
/// (`d` above `t`).
fn tm_map_d(t : Tm, d : Int32, f : (Tm, Int32) -> Tm) -> Tm {
  let here = (x : Tm) => f(x, d)
  let clause = (cl : Clause) => {
    let k = pats_slots(cl.pats)
    cl.map(x => f(x, d + k))
  }
  match t {
    Lam(x, i, g, b) => Lam(x, i, g, f(b, d + 1))
    App(a, b, i) => App(here(a), here(b), i)
    Pi(x, i, g, a, b) => Pi(x, i, g, here(a), f(b, d + 1))
    Let(x, a, v, b) => Let(x, here(a), here(v), f(b, d + 1))
    LetMut(x, a, v, b) => LetMut(x, here(a), here(v), f(b, d + 1))
    Match(ss, cls) => Match(ss.map(here), cls.map(clause))
    Try(b, cls) => Try(here(b), cls.map(clause))
    Raises(a, e) => Raises(here(a), here(e))
    Assign(ix, v) => Assign(ix, here(v))
    While(c, b, s) => While(here(c), here(b), here(s))
    Return(v) => Return(here(v))
    Raise(v) => Raise(here(v))
    ArrayLit(es) => ArrayLit(es.map(here))
    Seq(a, b) => Seq(here(a), here(b))
    Defer(a, b) => Defer(here(a), here(b))
    Var(_)
    | Global(_)
    | Meta(_)
    | InsertedMeta(_, _)
    | U(_)
    | PropU
    | Lit(_)
    | Break
    | Continue
    | Native(_) => t
  }
}

///|
/// Apply `f` to the subterms of `t`.
fn tm_map(t : Tm, f : (Tm) -> Tm) -> Tm {
  tm_map_d(t, 0, (x, _) => f(x))
}

///|
/// Is `f` true of a subterm of `t`, which is under `d` binders? Without
/// `types`, the types in `t` are not asked about, as they do not run.
fn tm_any(
  t : Tm,
  d : Int32,
  types~ : Bool = true,
  f : (Tm, Int32) -> Bool,
) -> Bool {
  let here = (x : Tm) => f(x, d)
  let clause = (cl : Clause) => {
    let d = d + pats_slots(cl.pats)
    (cl.cond is Some(g) && f(g, d)) || f(cl.body, d)
  }
  match t {
    Lam(_, _, _, b) => f(b, d + 1)
    App(a, b, _) | Seq(a, b) | Defer(a, b) => here(a) || here(b)
    Pi(_, _, _, a, b) => types && (here(a) || f(b, d + 1))
    Raises(a, e) => types && (here(a) || here(e))
    Let(_, a, v, b) | LetMut(_, a, v, b) =>
      (types && here(a)) || here(v) || f(b, d + 1)
    Match(ss, cls) => ss.iter().any(here) || cls.iter().any(clause)
    Try(b, cls) => here(b) || cls.iter().any(clause)
    While(c, b, s) => here(c) || here(b) || here(s)
    Assign(_, v) | Return(v) | Raise(v) => here(v)
    ArrayLit(es) => es.iter().any(here)
    Var(_)
    | Global(_)
    | Meta(_)
    | InsertedMeta(_, _)
    | U(_)
    | PropU
    | Lit(_)
    | Break
    | Continue
    | Native(_) => false
  }
}

///|
/// Is there a term in `t` (or is it `t`) that `p` says yes to? Where `p` gives
/// no answer, the parts of the term are asked about. (`types`: see `tm_any`.)
fn tm_has(t : Tm, types~ : Bool = true, p : (Tm) -> Bool?) -> Bool {
  match p(t) {
    Some(b) => b
    None => tm_any(t, 0, types~, (x, _) => tm_has(x, types~, p))
  }
}

///|
/// Do `f` for `t` and all the terms in it.
fn tm_each(t : Tm, f : (Tm) -> Unit) -> Unit {
  ignore(
    tm_has(t, x => {
      f(x)
      None
    }),
  )
}

///|
/// Does a free variable of `t` satisfy `p`? `d` binders are crossed: `p`
/// gets the index outside of them. (A negative index, of a variable out of
/// scope, always counts.)
fn var_exists(t : Tm, d : Int32, p : (Int32) -> Bool) -> Bool {
  let at = (ix : Int32) => ix < 0 || (ix >= d && p(ix - d))
  match t {
    Var(ix) => at(ix)
    InsertedMeta(_, mask) => {
      let n = mask.length()
      (0).until(n - d).any(i => mask[i] && p(n - 1 - i - d))
    }
    Assign(ix, v) => at(ix) || var_exists(v, d, p)
    _ => tm_any(t, d, (x, d) => var_exists(x, d, p))
  }
}

///|
/// Does `t`, under `k` binders, mention a variable `x` (counted from the
/// outside) with `f(x)`?
fn tm_uses(t : Tm, k : Int32, f : (Int32) -> Bool) -> Bool {
  match t {
    Var(ix) => f(k - 1 - ix)
    InsertedMeta(_, mask) => (0).until(mask.length()).any(l => mask[l] && f(l))
    Assign(ix, v) => f(k - 1 - ix) || tm_uses(v, k, f)
    _ => tm_any(t, k, (x, k) => tm_uses(x, k, f))
  }
}

///|
/// Does the de Bruijn index `ix` occur in `t`?
fn tm_occurs(t : Tm, ix : Int32) -> Bool {
  tm_uses(t, ix + 1, l => l == 0)
}

///|
/// The occurrences of the variable `d` in `t`.
fn var_count(t : Tm, d : Int32) -> Int32 {
  if t is Var(ix) {
    return if ix == d { 1 } else { 0 }
  }
  let mut n = 0
  ignore(
    tm_any(t, d, (x, d) => {
      n = n + var_count(x, d)
      false
    }),
  )
  n
}

///|
/// Rename the free variables of `t` (under `d` binders): `r` maps their
/// indices outside of these binders.
fn map_free(t : Tm, d : Int32, r : (Int32) -> Int32) -> Tm {
  match t {
    Var(ix) => if ix >= d { Var(d + r(ix - d)) } else { t }
    Assign(ix, v) =>
      Assign(if ix >= d { d + r(ix - d) } else { ix }, map_free(v, d, r))
    _ => tm_map_d(t, d, (x, d2) => map_free(x, d2, r))
  }
}

///|
/// The globals that `t` mentions, also the constructors in its patterns.
fn collect_globals(t : Tm, out : Map[String, Bool]) -> Unit {
  letrec pattern = (p : CPat) => {
    if p is CPCon(c, ps) {
      out.set(c, true)
      ps.each(pattern)
    }
  }
  tm_each(t, x => {
    match x {
      Global(n) => out.set(n, true)
      Match(_, cls) | Try(_, cls) => cls.each(cl => cl.pats.each(pattern))
      _ => ()
    }
  })
}

///|
/// `t` with other names for the globals.
fn rename_globals(t : Tm, f : (String) -> String) -> Tm {
  letrec pattern = (p : CPat) => {
    match p {
      CPCon(c, ps) => CPCon(f(c), ps.map(pattern))
      _ => p
    }
  }
  let clause = (cl : Clause) => { ..cl, pats: cl.pats.map(pattern), }
  match tm_map(t, x => rename_globals(x, f)) {
    Global(n) => Global(f(n))
    Match(ss, cls) => Match(ss, cls.map(clause))
    Try(b, cls) => Try(b, cls.map(clause))
    t => t
  }
}

///|
/// The result type of a function type after `n` arguments.
fn tm_result(ty : Tm, n : Int32) -> Tm? {
  let mut t = ty
  for _ in 0..<n {
    guard t is Pi(_, _, _, _, b) else { return None }
    t = b
  }
  Some(t)
}

///|
/// What a function of the type `ty` gives after all its arguments.
fn pi_result(ty : Tm) -> Tm {
  match ty {
    Pi(_, _, _, _, b) => pi_result(b)
    _ => ty
  }
}

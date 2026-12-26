///|
/// The kernel on cubical type theory (kernel_check.mbt): the types of the
/// primitives, whose universes have levels. The ends of paths, the sides of
/// compositions and the clauses of systems are compared again, as what the
/// elaborator takes for equal may be at different levels, or be two values
/// that a program reads at different times.

///|
/// A line of types: `(i) => A`, and the level of `A`.
fn k_line(c : Cxt, t : Tm) -> (Tm, Val, Level) raise ElabError {
  let l = fresh_level()
  let t = match t {
    Lam(x, i, g, b) => {
      let c2 = c.bind(x, interval())
      let (b, s) = k_sort(c2, b)
      match s {
        KType(l2) => k_unify(c2, VU(l), VU(l2))
        KProp => ()
        KPre | KPreType =>
          k_no_pre(c2, s, "a path, a transport or a composition")
      }
      Lam(x, i, g, b)
    }
    _ => k_check(c, t, over_interval(_ => VU(l)))
  }
  (t, c.eval(t), l)
}

///|
/// Is the face `phi` never true?
fn never_true(c : Cxt, phi : Val) -> Bool raise ElabError {
  for f in faces_of(phi) {
    if restrict(c, f) is Some(_) {
      return false
    }
  }
  true
}

///|
/// `t`, of the type `ty`, and its value.
fn k_checked(c : Cxt, t : Tm, ty : Val) -> (Tm, Val) raise ElabError {
  let (t, run) = k_running(() => k_check(c, t, ty))
  (t, k_value(c, t, ty, run))
}

///|
/// A partial element, of the type `a(o)` where `phi` is true. If it never is,
/// there is only one: what the evaluator leaves there may have no type.
fn k_partial(
  c : Cxt,
  t : Tm,
  phi : Val,
  a : (Val) -> Val,
) -> Tm raise ElabError {
  if never_true(c, phi) {
    Global("%nil")
  } else {
    k_check(c, t, partial_type(phi, a))
  }
}

///|
/// Where the face `dom` (`IsOne(phi)`) is true, one of the clauses of a system
/// is: `covered` is.
fn k_covered(c : Cxt, dom : Val, covered : Val) -> Unit raise ElabError {
  guard force(dom) is VData("%IsOne", [(phi, _)]) else {
    c.fail("a system against a function of " + c.show(dom))
  }
  for f in faces_of(phi) {
    if restrict(c, f) is Some(c2) && !is_i1(c2.subst(covered)) {
      c.fail("the system has no case for " + c.show(dom))
    }
  }
}

///|
/// The system `[face => u, ..rest]` against `(IsOne(phi)) -> A`: `u` is
/// checked where its face is true. The clauses before it are for the face
/// `covered` (`None`: a proof of `phi` is given, which says which clause it
/// is).
fn k_system(
  c : Cxt,
  face : Tm,
  u : Tm,
  rest : Tm,
  ty : Val,
  covered~ : Val? = None,
) -> Tm raise ElabError {
  let face = k_check(c, face, interval())
  let phi = c.eval(face)
  guard force(ty) is VPi(x, i, g, whole, cl) else {
    c.fail("a system against " + c.show(ty))
  }
  let mut out = u
  for f in faces_of(phi) {
    if restrict(c, f) is Some(c2) {
      let dom = VData("%IsOne", [(phi, Expl)])
      out = k_check(c2, u, c2.subst(VPi(x, i, g, dom, cl)))
    }
  }
  let covered = covered.map(psi => imax(psi, phi))
  let rest = match rest {
    Global("%nil") => {
      if covered is Some(psi) {
        k_covered(c, whole, psi)
      }
      rest
    }
    App(App(App(Global("%sys"), f, _), u, _), rest, _) =>
      k_system(c, f, u, rest, ty, covered~)
    _ => k_check(c, rest, ty)
  }
  // the clauses agree where their faces meet
  let u = c.eval(out)
  let mut r = rest
  while flatten_app(r) is (Global("%sys"), [(f, _), (v, _), (r2, _)]) {
    agree_on(
      c,
      imin(phi, c.eval(f)),
      pel(u),
      pel(c.eval(v)),
      "the clauses of the system disagree",
    )
    r = r2
  }
  prim("%sys", [face, out, rest])
}

///|
/// The sides `u` of a composition start at the base `x` where `phi` is true.
fn k_sides(c : Cxt, phi : Val, u : Val, x : Val) -> Unit raise ElabError {
  agree_on(c, phi, pel(ap(u, i0())), x, "the sides do not start at the base")
}

///|
/// The application of the primitive `n`. A path, and what a composition is made
/// of, are functions of the interval: those that read the state of the program
/// are called here, unless they are only put in a value.
fn k_cubical(
  c : Cxt,
  n : String,
  args : Array[(Tm, Icit)],
) -> (Tm, Val) raise ElabError {
  let (r, run) = k_running(() => k_cubical_prim(c, n, args))
  if !(n is ("%plam" | "%sys" | "%glue" | "%inS")) {
    if run.captures || run.reads {
      k_unknown_call()
    } else if run.open {
      k_unknown_call(own=true)
    }
  }
  r
}

///|
fn k_cubical_prim(
  c : Cxt,
  n : String,
  args : Array[(Tm, Icit)],
) -> (Tm, Val) raise ElabError {
  guard cub_arity.get(n) is Some(arity) else { return k_case(c, n, args) }
  // the constants and the operations of the interval have ordinary types
  if n is ("%i0" | "%i1" | "%imin" | "%imax" | "%ineg" | "%one") {
    let (f, ty) = k_use(c, n, [])
    return k_apply(c, f, ty, args)
  }
  if args.length() < arity {
    c.fail("internal error: " + n + " without its arguments")
  }
  let a = (k : Int32) => args[k].0
  let (t, ty) = match n {
    "%plam" => {
      let (line, lv, _) = k_line(c, a(0))
      let (x, xv) = k_checked(c, a(1), ap(lv, i0()))
      let (y, yv) = k_checked(c, a(2), ap(lv, i1()))
      let (f, fv) = k_checked(c, a(3), over_interval(i => ap(lv, i)))
      let i = match f {
        Lam(i, _, _, _) => i
        _ => "i"
      }
      for end in [(i0(), xv, "i0"), (i1(), yv, "i1")] {
        let v = ap(fv, end.0)
        if !c.try_unify(end.1, v) {
          c.fail(
            "this path does not have the expected end at " +
            i +
            " = " +
            end.2 +
            ":\n  expected: " +
            c.show(end.1) +
            "\n  actual:   " +
            c.show(v),
          )
        }
      }
      (
        prim(n, [line, x, y, f]),
        VData("%PathP", [(lv, Expl), (xv, Expl), (yv, Expl)]),
      )
    }
    "%papp" => {
      let (line, lv, _) = k_line(c, a(0))
      let x = k_check(c, a(1), ap(lv, i0()))
      let y = k_check(c, a(2), ap(lv, i1()))
      let p = k_check(
        c,
        a(3),
        VData("%PathP", [(lv, Expl), (c.eval(x), Expl), (c.eval(y), Expl)]),
      )
      let r = k_check(c, a(4), interval())
      match k_loose(c, p) {
        Known => ()
        state => k_unknown_call(own=state is Own)
      }
      (prim(n, [line, x, y, p, r]), ap(lv, c.eval(r)))
    }
    "%transp" | "%transpX" | "%transpP" => {
      let (line, lv, _) = k_line(c, a(0))
      let phi = k_check(c, a(1), interval())
      on_faces(c, c.eval(phi), c2 => {
        let l = c2.subst(lv)
        let c3 = c2.bind("i", interval())
        if !c3.try_unify(ap(l, v_var(c2.lvl)), ap(l, i0())) {
          c.fail("transp: the line of types is not constant: " + c.show(lv))
        }
      })
      let x = k_check(c, a(2), ap(lv, i0()))
      (prim(n, [line, phi, x]), ap(lv, i1()))
    }
    "%hcomp" => {
      let (ty, s) = k_sort(c, a(0))
      k_no_pre(c, s, "`" + short_name(n) + "`")
      let tv = c.eval(ty)
      let phi = k_check(c, a(1), interval())
      let pv = c.eval(phi)
      let (u, uv) = k_checked(
        c,
        a(2),
        over_interval(_ => partial_type(pv, _ => tv)),
      )
      let (x, xv) = k_checked(c, a(3), tv)
      k_sides(c, pv, uv, xv)
      (prim(n, [ty, phi, u, x]), tv)
    }
    "%comp" => {
      let (line, lv, _) = k_line(c, a(0))
      let phi = k_check(c, a(1), interval())
      let pv = c.eval(phi)
      let (u, uv) = k_checked(
        c,
        a(2),
        over_interval(i => partial_type(pv, _ => ap(lv, i))),
      )
      let (x, xv) = k_checked(c, a(3), ap(lv, i0()))
      k_sides(c, pv, uv, xv)
      (prim(n, [line, phi, u, x]), ap(lv, i1()))
    }
    "%Glue" => {
      let (g, _, _, _, _, l) = k_glue(c, args)
      (g, VU(l))
    }
    "%glue" => {
      let (g, tb, pv, tv, ev, _) = k_glue(c, args)
      let (x, run) = k_running(() => k_partial(c, a(4), pv, o => ap(tv, o)))
      let xv = k_value(c, x, partial_type(pv, o => ap(tv, o)), run)
      let (b, bv) = k_checked(c, a(5), tb)
      agree_on(
        c,
        pv,
        equiv_fun(pel(tv), tb, pel(ev), pel(xv)),
        bv,
        "glue: the equivalence does not send the first argument to the second",
      )
      (prim(n, [..flatten_app(g).1.map(y => y.0), x, b]), c.eval(g))
    }
    "%unglue" => {
      let (g, tb, _, _, _, _) = k_glue(c, args)
      let x = k_check(c, a(4), c.eval(g))
      (prim(n, [..flatten_app(g).1.map(y => y.0), x]), tb)
    }
    "%inS" => {
      let (ty, s) = k_sort(c, a(0))
      k_no_pre(c, s, "`" + short_name(n) + "`")
      let tv = c.eval(ty)
      let phi = k_check(c, a(1), interval())
      let x = k_check(c, a(2), tv)
      let xv = c.eval(x)
      let u = VLam("_", Expl, true, native(_ => xv))
      (
        prim(n, [ty, phi, x]),
        VData("%Sub", [(tv, Expl), (c.eval(phi), Expl), (u, Expl)]),
      )
    }
    "%outS" => {
      let (ty, s) = k_sort(c, a(0))
      k_no_pre(c, s, "`" + short_name(n) + "`")
      let tv = c.eval(ty)
      let phi = k_check(c, a(1), interval())
      let pv = c.eval(phi)
      let u = k_partial(c, a(2), pv, _ => tv)
      let s = VData("%Sub", [(tv, Expl), (pv, Expl), (c.eval(u), Expl)])
      let x = k_check(c, a(3), s)
      (prim(n, [ty, phi, u, x]), tv)
    }
    // a system applied to a proof that a face is true
    "%sys" => {
      // (a case whose face is never true may not have a type)
      let mut sys = prim(n, [a(0), a(1), a(2)])
      while flatten_app(sys) is (Global("%sys"), [(f, _), _, (rest, _)]) &&
            never_true(c, c.eval(f)) {
        sys = rest
      }
      let head = match flatten_app(sys) {
        (Global("%sys"), [_, (u, _), _]) => u
        _ => sys
      }
      let (_, ty) = k_infer(c, App(head, a(3), Expl))
      let o = k_check(c, a(3), VData("%IsOne", [(c.eval(a(0)), Expl)])) catch {
        _ => a(3)
      }
      let (_, dom) = (o, native(_ => ty))
      let pty = VPi("_", Expl, true, VData("%IsOne", [(i1(), Expl)]), dom)
      (App(k_system(c, a(0), a(1), a(2), pty), o, Expl), ty)
    }
    _ => c.fail("internal error: the kernel does not know " + n)
  }
  k_apply(c, t, ty, args[arity:].to_owned())
}

///|
/// `Glue(A, phi, T, e)`: the term, `A`, `phi`, `T`, `e` and the level, that
/// of `A` and of `T`: where `phi` is false it is a copy of `A`, so with the
/// level of `T` alone, `Glue(Type, [])` would be a copy of `Type` in `Type`.
fn k_glue(
  c : Cxt,
  args : Array[(Tm, Icit)],
) -> (Tm, Val, Val, Val, Val, Level) raise ElabError {
  let (base, sort) = k_sort(c, args[0].0)
  let bv = c.eval(base)
  let phi = k_check(c, args[1].0, interval())
  let pv = c.eval(phi)
  k_no_pre(c, sort, "`Glue`")
  let l = match sort {
    KType(l) => l
    _ => level_zero
  }
  let t = k_partial(c, args[2].0, pv, _ => VU(l))
  let tv = c.eval(t)
  ignore(k_use(c, "Equiv", []))
  let e = k_partial(c, args[3].0, pv, o => equiv_ty(ap(tv, o), bv))
  (prim("%Glue", [base, phi, t, e]), bv, pv, tv, c.eval(e), l)
}

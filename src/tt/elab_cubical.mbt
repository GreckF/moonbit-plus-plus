///|
/// Elaboration of cubical type theory (see cubical.mbt): the interval, path
/// types, systems, the Kan operations and `Glue`.

///|
/// The names of cubical type theory, unless the program defines them.
/// Constant (never changed).
let cubical_names : Map[String, String] = {
  "I": "%I",
  "i0": "%i0",
  "i1": "%i1",
  "IsOne": "%IsOne",
  "PreType": "%PreType",
  "PathP": "%PathP",
  "Extension": "%Sub",
  "transp": "%transp",
  "hcomp": "%hcomp",
  "comp": "%comp",
  "hfill": "%hfill",
  "fill": "%fill",
  "Glue": "%Glue",
  "glue": "%glue",
  "unglue": "%unglue",
  "inS": "%inS",
  "outS": "%outS",
}

///|
/// The reserved name `x` stands for here.
fn cubical_name(cxt : Cxt, x : String) -> String? {
  if !cubical() ||
    cxt.lookup(x) is Some(_) ||
    globals.contains(x) ||
    st.thunks.contains(x) ||
    st.cons_by_short.contains(x) {
    None
  } else {
    cubical_names.get(x)
  }
}

///|
/// The names with an ordinary type, which can be used without arguments.
fn has_plain_type(n : String) -> Bool {
  n is ("%I" | "%i0" | "%i1" | "%IsOne" | "%PathP" | "%Sub")
}

///|
/// The types of the primitives that have one.
fn cubical_type(n : String) -> Tm {
  let i = Global("%I")
  let fun = (x : String, a : Tm, b : Tm) => Pi(x, Expl, true, a, b)
  let arg = (x : String, a : Tm, b : Tm) => Pi(x, Expl, false, a, b)
  let app = (f : Tm, a : Tm) => App(f, a, Expl)
  match n {
    "%I" => U(LPre)
    "%i0" | "%i1" => i
    "%imin" | "%imax" => fun("i", i, arg("j", i, i))
    "%ineg" => fun("i", i, i)
    "%IsOne" => fun("phi", i, U(LPre))
    "%one" => app(Global("%IsOne"), Global("%i1"))
    "%PathP" =>
      fun(
        "A",
        fun("i", i, U(LAny)),
        arg(
          "x",
          app(Var(0), Global("%i0")),
          arg("y", app(Var(1), Global("%i1")), U(LAny)),
        ),
      )
    "%Sub" =>
      fun(
        "A",
        U(LAny),
        arg(
          "phi",
          i,
          arg("u", fun("o", app(Global("%IsOne"), Var(0)), Var(2)), U(LPre)),
        ),
      )
    _ => U(LAny)
  }
}

///|
fn quote_line(cxt : Cxt, name : String, f : Val) -> Tm {
  Lam(name, Expl, true, quote(cxt.lvl + 1, ap(f, v_var(cxt.lvl))))
}

///|
fn expl(args : Array[Tm]) -> Array[(Tm, Icit)] {
  args.map(a => (a, Expl))
}

///|
fn prim(n : String, args : Array[Tm]) -> Tm {
  apps(Global(n), expl(args))
}

///|
/// The type of functions of the interval into `a(i)`.
fn over_interval(a : (Val) -> Val) -> Val {
  VPi("i", Expl, true, interval(), native(a))
}

///|
/// The type of the elements of `a` defined where `phi` is true.
fn partial_type(phi : Val, a : (Val) -> Val) -> Val {
  VPi("_", Expl, true, VData("%IsOne", [(phi, Expl)]), native(a))
}

// ---------------------------------------------------------------------------
// Faces

///|
/// The context where a face is true: its variables are the constants. `None`
/// if it is never true.
fn restrict(cxt : Cxt, f : Face) -> Cxt? raise ElabError {
  let mut cur = cxt
  for x in f {
    match force(cur.subst(x.0)) {
      VPrim("%i0", _, ..) => if x.1 { return None }
      VPrim("%i1", _, ..) => if !x.1 { return None }
      VRigid(l, []) if cur.bound[l] => cur = cur.define_var(l, face_const(x.1))
      v =>
        cxt.fail(
          "a face must be about variables of the interval, not " + cur.show(v),
        )
    }
  }
  Some(cur)
}

///|
/// Do `f` in the contexts where `phi` is true.
fn on_faces(
  cxt : Cxt,
  phi : Val,
  f : (Cxt) -> Unit raise ElabError,
) -> Unit raise ElabError {
  for face in faces_of(phi) {
    match restrict(cxt, face) {
      Some(c) => f(c)
      None => ()
    }
  }
}

///|
fn show_face(cxt : Cxt, phi : Val) -> String {
  show_faces(cxt.names, cxt.quote(phi))
}

///|
/// `a` and `b` must be equal where `phi` is true.
fn agree_on(
  cxt : Cxt,
  phi : Val,
  a : Val,
  b : Val,
  what : String,
) -> Unit raise ElabError {
  on_faces(cxt, phi, c => {
    if !c.try_unify(c.subst(a), c.subst(b)) {
      cxt.fail(
        what +
        " when " +
        show_face(cxt, phi) +
        ":\n  " +
        c.show(c.subst(a)) +
        "\n  is not\n  " +
        c.show(c.subst(b)),
      )
    }
  })
}

///|
/// A clause of a system: its face and the terms on it.
priv struct SysClause {
  face : Tm
  phi : Val
  terms : Array[Tm]
}

///|
/// Elaborate the clauses of a system, `elab` giving the terms of one (all
/// of them are partial elements). They must agree where faces meet.
fn elab_clauses(
  cxt : Cxt,
  cls : Array[(Tm, @parser.Expr)],
  elab : (Cxt, @parser.Expr) -> Array[Tm] raise ElabError,
) -> Array[SysClause] raise ElabError {
  let out : Array[SysClause] = []
  for cl in cls {
    let phi = cxt.eval(cl.0)
    let faces = faces_of(phi)
    for f in faces {
      match restrict(cxt.at(cl.1.pos()), f) {
        Some(c) => {
          let terms = elab(c, cl.1)
          let mut one = i1()
          for x in f {
            one = imin(one, if x.1 { x.0 } else { ineg(x.0) })
          }
          out.push({
            face: if faces.length() == 1 {
              cl.0
            } else {
              cxt.quote(one)
            },
            phi: one,
            terms,
          })
        }
        None => ()
      }
    }
  }
  for j = 0; j < out.length(); j = j + 1 {
    for k = 0; k < j; k = k + 1 {
      for m = 0; m < out[j].terms.length(); m = m + 1 {
        agree_on(
          cxt,
          imin(out[k].phi, out[j].phi),
          cxt.eval(out[k].terms[m]),
          cxt.eval(out[j].terms[m]),
          "the clauses of the system disagree",
        )
      }
    }
  }
  out
}

///|
/// The partial element made of the `m`-th terms of the clauses.
fn system_tm(cls : Array[SysClause], m : Int32) -> Tm {
  let mut t = Global("%nil")
  for k = cls.length() - 1; k >= 0; k = k - 1 {
    t = prim("%sys", [
      cls[k].face,
      Lam("_", Expl, true, tm_shift_all(cls[k].terms[m], 1)),
      t,
    ])
  }
  t
}

///|
fn total_face(cls : Array[SysClause]) -> (Tm, Val) {
  if cls.is_empty() {
    return (Global("%i0"), i0())
  }
  let mut t = cls[0].face
  let mut v = cls[0].phi
  for k = 1; k < cls.length(); k = k + 1 {
    t = prim("%imax", [t, cls[k].face])
    v = imax(v, cls[k].phi)
  }
  (t, v)
}

///|
/// Weaken a term, whatever it contains.
fn tm_shift_all(t : Tm, d : Int32) -> Tm {
  tm_subst(t, 0, (ix, k) => Var(ix + d + k))
}

///|
/// Substitute the free variables of `t`: `f(ix, k)` is the term for the
/// variable `ix`, under `k` more binders.
fn tm_subst(t : Tm, k : Int32, f : (Int32, Int32) -> Tm) -> Tm {
  let go = (x : Tm) => tm_subst(x, k, f)
  let under = (x : Tm, n : Int32) => tm_subst(x, k + n, f)
  let cl = (c : Clause) => c.map(b => under(b, pats_slots(c.pats)))
  let v_at = (ix : Int32) => if ix < k { Var(ix) } else { f(ix - k, k) }
  match t {
    Var(ix) => v_at(ix)
    InsertedMeta(m, mask) => {
      let mut r = Meta(m)
      for l = 0; l < mask.length(); l = l + 1 {
        if mask[l] {
          r = App(r, v_at(mask.length() - 1 - l), Expl)
        }
      }
      r
    }
    Lam(x, i, g, b) => Lam(x, i, g, under(b, 1))
    App(a, b, i) => App(go(a), go(b), i)
    Pi(x, i, g, a, b) => Pi(x, i, g, go(a), under(b, 1))
    Let(x, a, v, b) => Let(x, go(a), go(v), under(b, 1))
    LetMut(x, a, v, b) => LetMut(x, go(a), go(v), under(b, 1))
    Match(ss, cls) => Match(ss.map(go), cls.map(cl))
    Try(b, cls) => Try(go(b), cls.map(cl))
    Raises(a, e) => Raises(go(a), go(e))
    Assign(ix, v) =>
      match v_at(ix) {
        Var(jx) => Assign(jx, go(v))
        // a value: what is assigned is a copy of it
        w => Let("_", Lit(LUnit), w, Assign(0, tm_shift(go(v), 1, 0)))
      }
    While(c, b, s) => While(go(c), go(b), go(s))
    Return(v) => Return(go(v))
    Raise(v) => Raise(go(v))
    ArrayLit(es) => ArrayLit(es.map(go))
    Seq(a, b) => Seq(go(a), go(b))
    Defer(a, b) => Defer(go(a), go(b))
    Global(_)
    | Meta(_)
    | U(_)
    | PropU
    | Lit(_)
    | Break
    | Continue
    | Native(_) => t
  }
}

///|
/// The faces and right-hand sides of a system expression (`[]` is the empty
/// one).
fn system_of(e : @parser.Expr) -> Array[(@parser.Expr, @parser.Expr)]? {
  match e {
    ESys(_, cls) => Some(cls)
    EArray(_, []) => Some([])
    EBlock(_, [SExpr(_, x)]) => system_of(x)
    _ => None
  }
}

///|
fn check_faces(
  cxt : Cxt,
  cls : Array[(@parser.Expr, @parser.Expr)],
) -> Array[(Tm, @parser.Expr)] raise ElabError {
  cls.map(c => (check(cxt, c.0, interval()), c.1))
}

///|
/// A system or a lambda against the type of partial elements `IsOne(phi) ->
/// A`.
fn check_partial(
  cxt : Cxt,
  e : @parser.Expr,
  phi : Val,
  a : (Val) -> Val,
) -> Tm raise ElabError {
  let cxt = { ..cxt, in_fun: true, }
  match (system_of(e), e) {
    (Some(cls), _) => {
      let ty = a(v_prim("%one", []))
      let cls = elab_clauses(cxt, check_faces(cxt, cls), (c, x) => {
        [check(c, x, c.subst(ty))]
      })
      let (_, total) = total_face(cls)
      if !cxt.try_unify(phi, total) {
        cxt.fail(
          "this system is defined when " +
          show_face(cxt, total) +
          ", but it should be when " +
          show_face(cxt, phi),
        )
      }
      system_tm(cls, 0)
    }
    // `(o) => e`: `e` is checked where `phi` is true
    (None, ELam(_, [], [p], _, body)) => {
      let phi_tm = cxt.quote(phi)
      let dom = VData("%IsOne", [(phi, Expl)])
      let cls = elab_clauses(cxt, [(phi_tm, body)], (c, x) => {
        let c2 = c.bind(p.name, c.subst(dom))
        [Lam(p.name, Expl, true, check(c2, x, c2.subst(a(v_var(c.lvl)))))]
      })
      let mut t = Global("%nil")
      for k = cls.length() - 1; k >= 0; k = k - 1 {
        t = prim("%sys", [cls[k].face, cls[k].terms[0], t])
      }
      t
    }
    _ => cxt.fail("expected a system")
  }
}

///|
/// The tube `(i) => [φ => u, ..]` of a composition, in the line of types
/// `ty`: its face and the tube, a function of `i` and of a proof of the
/// face.
fn elab_tube(
  cxt : Cxt,
  e : @parser.Expr,
  ty : (Val) -> Val,
) -> (Tm, Tm) raise ElabError {
  match e {
    ELam(_, [], [p], None, body) if system_of(body) is Some(cls) => {
      match p.ty {
        Some(t) => cxt.unify(cxt.eval(check_type(cxt, t)), interval())
        None => ()
      }
      // the faces do not depend on `i`
      let faces = check_faces(cxt, cls)
      let c2 = cxt.bind(p.name, interval())
      let a = ty(v_var(cxt.lvl))
      let cls = elab_clauses(c2, faces.map(f => (tm_shift_all(f.0, 1), f.1)), (
        c,
        x,
      ) => [check(c, x, c.subst(a))])
      let mut phi = i0()
      for f in faces {
        phi = imax(phi, cxt.eval(f.0))
      }
      (cxt.quote(phi), Lam(p.name, Expl, true, system_tm(cls, 0)))
    }
    _ => {
      let m = cxt.fresh_meta()
      let phi = cxt.eval(m)
      let t = check(cxt, e, over_interval(i => partial_type(phi, _ => ty(i))))
      (cxt.quote(phi), t)
    }
  }
}

// ---------------------------------------------------------------------------
// Paths

///|
/// `(i) => e` against a path type.
fn check_path_lam(
  cxt : Cxt,
  ps : Array[@parser.Binder],
  ret : @parser.Expr?,
  body : @parser.Expr,
  a : Val,
  x : Val,
  y : Val,
) -> Tm raise ElabError {
  let p = match ps {
    [p, ..] => p
    [] => cxt.fail("a path is a function of the interval: `(i) => ..`")
  }
  match p.ty {
    Some(t) => cxt.unify(cxt.eval(check_type(cxt, t)), interval())
    None => ()
  }
  let c = {
    ..cxt.bind(p.name, interval()),
    in_fun: true,
    can_raise: false,
    can_async: false,
    ret_ty: None,
    in_loop: false,
    eff_row: VData("%RowNil", []),
    handled: [],
  }
  let bty = ap(a, v_var(cxt.lvl))
  let t = if ps.length() == 1 {
    match ret {
      Some(r) => c.unify(c.eval(check_type(c, r)), bty)
      None => ()
    }
    check(c, body, bty)
  } else {
    check_lam(c, [], ps[1:].to_owned(), ret, body, bty)
  }
  check_ends(cxt, p.name, t, x, y)
  plam_tm(cxt, p.name, a, x, y, t)
}

///|
/// The path `(i) => t`.
fn plam_tm(cxt : Cxt, i : String, a : Val, x : Val, y : Val, t : Tm) -> Tm {
  prim("%plam", [
    quote_line(cxt, i, a),
    cxt.quote(x),
    cxt.quote(y),
    Lam(i, Expl, true, t),
  ])
}

///|
/// Is the path `(i) => t` from `x` to `y`?
fn check_ends(
  cxt : Cxt,
  i : String,
  t : Tm,
  x : Val,
  y : Val,
) -> Unit raise ElabError {
  for side in [(i0(), x, "i0"), (i1(), y, "i1")] {
    let v = eval(env_push(cxt.env, side.0), t)
    if !cxt.try_unify(v, side.1) {
      cxt.fail(
        "this path does not have the expected end at " +
        i +
        " = " +
        side.2 +
        ":\n  expected: " +
        cxt.show(side.1) +
        "\n  actual:   " +
        cxt.show(v),
      )
    }
  }
}

///|
/// `t(r)` for a path `t : PathP(a, x, y)`.
fn path_app(cxt : Cxt, t : Tm, a : Val, x : Val, y : Val, r : Tm) -> (Tm, Val) {
  (
    prim("%papp", [quote_line(cxt, "i", a), cxt.quote(x), cxt.quote(y), t, r]),
    ap(a, cxt.eval(r)),
  )
}

///|
/// `i && j`, `i || j` and `!i` on the interval, once the type of the first
/// operand is known to be `I`.
fn interval_bin(
  cxt : Cxt,
  op : String,
  a : Tm,
  b : @parser.Expr,
) -> (Tm, Val) raise ElabError {
  let tb = check(cxt, b, interval())
  (prim(if op == "&&" { "%imin" } else { "%imax" }, [a, tb]), interval())
}

///|
fn is_interval(ty : Val) -> Bool {
  force(ty) is VData("%I", _)
}

// ---------------------------------------------------------------------------
// The operations

///|
/// A line of types `(i) => A` (propositions are types too).
fn check_line(cxt : Cxt, e : @parser.Expr) -> Tm raise ElabError {
  match e {
    ELam(_, [], [p], None, body) => {
      match p.ty {
        Some(t) => cxt.unify(cxt.eval(check_type(cxt, t)), interval())
        None => ()
      }
      let t = check_type(cxt.bind(p.name, interval()), body)
      Lam(p.name, Expl, true, t)
    }
    _ => check(cxt, e, over_interval(_ => VU(LAny)))
  }
}

///|
/// `hcomp(u, u0)`, `Glue(A, [..])`, ...: applications of the names of
/// `cubical_names` whose types cannot be written.
fn elab_cubical_op(
  cxt : Cxt,
  n : String,
  impls : Array[@parser.Expr],
  args : Array[@parser.Expr],
  expected : Val?,
) -> (Tm, Val) raise ElabError {
  let name = n.unsafe_substring(start=1, end=n.length())
  let arity = (ok : Array[Int32], form : String) => {
    if !ok.contains(args.length()) {
      cxt.fail(name + " is used as `" + form + "`")
    }
  }
  if impls.length() > 0 && !(n is ("%hcomp" | "%hfill") && impls.length() == 1) {
    cxt.fail(name + " takes no implicit arguments")
  }
  let expected = match expected {
    Some(e) if !(force(e) is VFlex(_, _)) => Some(e)
    _ => None
  }
  match n {
    "%transp" => {
      arity([3], "transp((i) => A, phi, x)")
      let ta = check_line(cxt, args[0])
      let tphi = check(cxt, args[1], interval())
      let a = cxt.eval(ta)
      let phi = cxt.eval(tphi)
      on_faces(cxt, phi, c => {
        let c2 = c.bind("i", interval())
        let b = c.subst(a)
        if !c2.try_unify(ap(b, v_var(c.lvl)), ap(b, i0())) {
          cxt.fail(
            "transp: the line of types is not constant when " +
            show_face(cxt, phi) +
            ": " +
            cxt.show(a),
          )
        }
      })
      let tx = check(cxt, args[2], ap(a, i0()))
      (prim(n, [ta, tphi, tx]), ap(a, i1()))
    }
    "%hcomp" | "%hfill" => {
      if n == "%hcomp" {
        arity([2], "hcomp((i) => [face => u, ..], base)")
      } else {
        arity([3], "hfill((i) => [face => u, ..], base, i)")
      }
      let (base, a) = match (impls, expected) {
        ([t], _) => {
          let a = cxt.eval(check_type(cxt, t))
          (None, a)
        }
        (_, Some(e)) => (None, e)
        _ => {
          let (t, a) = infer_ins(cxt, args[1])
          (Some(t), a)
        }
      }
      let (tphi, tu) = elab_tube(cxt, args[0], _ => a)
      let t0 = match base {
        Some(t) => t
        None => check(cxt, args[1], a)
      }
      let phi = cxt.eval(tphi)
      let u = cxt.eval(tu)
      let u0 = cxt.eval(t0)
      agree_on(
        cxt,
        phi,
        pel(ap(u, i0())),
        u0,
        name + ": the sides do not start at the base",
      )
      if n == "%hcomp" {
        (prim(n, [cxt.quote(a), tphi, tu, t0]), a)
      } else {
        let r = cxt.eval(check(cxt, args[2], interval()))
        let v = hcomp_v(
          a,
          [(phi, i => pel(ap(u, imin(r, i)))), (ineg(r), _ => u0)],
          u0,
        )
        (cxt.quote(v), a)
      }
    }
    "%comp" | "%fill" => {
      if n == "%comp" {
        arity([3], "comp((i) => A, (i) => [face => u, ..], base)")
      } else {
        arity([4], "fill((i) => A, (i) => [face => u, ..], base, i)")
      }
      let ta = check_line(cxt, args[0])
      let a = cxt.eval(ta)
      let (tphi, tu) = elab_tube(cxt, args[1], i => ap(a, i))
      let t0 = check(cxt, args[2], ap(a, i0()))
      let phi = cxt.eval(tphi)
      let u = cxt.eval(tu)
      let u0 = cxt.eval(t0)
      agree_on(
        cxt,
        phi,
        pel(ap(u, i0())),
        u0,
        name + ": the sides do not start at the base",
      )
      if n == "%comp" {
        (prim(n, [ta, tphi, tu, t0]), ap(a, i1()))
      } else {
        let r = cxt.eval(check(cxt, args[3], interval()))
        let v = comp_v(
          i => ap(a, imin(r, i)),
          [(phi, i => pel(ap(u, imin(r, i)))), (ineg(r), _ => u0)],
          u0,
        )
        (cxt.quote(v), ap(a, r))
      }
    }
    "%Glue" => {
      arity([2, 3], "Glue(A, [face => (T, e), ..])")
      no_glue_in_sets(cxt)
      needs_prelude_type(cxt, "Equiv", "Glue")
      ensure(cxt, "Equiv")
      let ta = check(cxt, args[0], VU(LAny))
      let a = cxt.eval(ta)
      if args.length() == 3 {
        let phi = cxt.eval(cxt.fresh_meta())
        let tt = check(cxt, args[1], partial_type(phi, _ => VU(LAny)))
        let t = cxt.eval(tt)
        let te = check(
          cxt,
          args[2],
          partial_type(phi, o => equiv_ty(ap(t, o), a)),
        )
        return (prim(n, [ta, cxt.quote(phi), tt, te]), VU(LAny))
      }
      let cls = match system_of(args[1]) {
        Some(cls) => cls
        None => cxt.fail("Glue is used as `Glue(A, [face => (T, e), ..])`")
      }
      let cls = elab_clauses(cxt, check_faces(cxt, cls), (c, x) => {
        match x {
          ETuple(_, [t, e]) => {
            let tt = check(c, t, VU(LAny))
            [tt, check(c, e, equiv_ty(c.eval(tt), c.subst(a)))]
          }
          _ =>
            c.fail(
              "a clause of Glue is `face => (T, e)` with `e : Equiv(T, A)`",
            )
        }
      })
      let (_, phi) = total_face(cls)
      (
        prim(n, [ta, cxt.quote(phi), system_tm(cls, 0), system_tm(cls, 1)]),
        VU(LAny),
      )
    }
    "%glue" => {
      arity([2], "glue([face => t, ..], a)")
      match expected.map(force) {
        Some(VPrim("%Glue", [(a, _), (phi, _), (t, _), (e, _)], ..) as g) => {
          let tx = check(cxt, args[0], partial_type(phi, o => ap(t, o)))
          let tb = check(cxt, args[1], a)
          let x = cxt.eval(tx)
          agree_on(
            cxt,
            phi,
            equiv_fun(pel(t), a, pel(e), pel(x)),
            cxt.eval(tb),
            "glue: the equivalence does not send the first argument to the second",
          )
          (
            prim(n, [
              cxt.quote(a),
              cxt.quote(phi),
              cxt.quote(t),
              cxt.quote(e),
              tx,
              tb,
            ]),
            g,
          )
        }
        Some(t) => cxt.fail("glue is not an element of " + cxt.show(t))
        None => cxt.fail("glue needs a type annotation (a Glue type)")
      }
    }
    "%unglue" => {
      arity([1], "unglue(g)")
      let (tg, ty) = infer_ins(cxt, args[0])
      match force(ty) {
        VPrim("%Glue", [(a, _), (phi, _), (t, _), (e, _)], ..) =>
          (
            prim(n, [
              cxt.quote(a),
              cxt.quote(phi),
              cxt.quote(t),
              cxt.quote(e),
              tg,
            ]),
            a,
          )
        t =>
          cxt.fail("unglue needs an element of a Glue type, not " + cxt.show(t))
      }
    }
    "%inS" => {
      arity([1], "inS(x)")
      match expected.map(force) {
        Some(VData("%Sub", [(a, _), (phi, _), (u, _)]) as s) => {
          let tx = check(cxt, args[0], a)
          agree_on(
            cxt,
            phi,
            cxt.eval(tx),
            pel(u),
            "inS: not the given partial element",
          )
          (prim(n, [cxt.quote(a), cxt.quote(phi), tx]), s)
        }
        _ => cxt.fail("inS needs a type annotation (an Extension type)")
      }
    }
    "%outS" => {
      arity([1], "outS(x)")
      let (ts, ty) = infer_ins(cxt, args[0])
      match force(ty) {
        VData("%Sub", [(a, _), (phi, _), (u, _)]) =>
          (prim(n, [cxt.quote(a), cxt.quote(phi), cxt.quote(u), ts]), a)
        t =>
          cxt.fail(
            "outS needs an element of an Extension type, not " + cxt.show(t),
          )
      }
    }
    _ => cxt.fail("internal error: unknown cubical operation " + n)
  }
}

///|
fn equiv_ty(t : Val, a : Val) -> Val {
  let ics = icits("Equiv")
  VData("Equiv", [
    (t, ics.get(0).unwrap_or(Expl)),
    (a, ics.get(1).unwrap_or(Expl)),
  ])
}

///|
fn no_glue_in_sets(cxt : Cxt) -> Unit raise ElabError {
  if xtt() {
    cxt.fail(
      "there are no Glue types with #extension(set-level-cubical): univalence contradicts the uniqueness of identity proofs",
    )
  }
}

// ---------------------------------------------------------------------------
// Path constructors

///|
/// The global standing for the path constructor `c` as an expression: a
/// path.
fn path_wrapper(c : String) -> String {
  "%path:" + c
}

///|
/// What a type `Path(x, y)` says about its elements (see `path_boundary`).
priv struct PathBoundary {
  /// The context with the dimensions `dims`.
  cxt : Cxt
  dims : Array[(String, Icit, Tm)]
  /// The ends of the paths: a face of a dimension, and the value there,
  /// applied to the dimensions after it.
  faces : Array[(Val, Val)]
  /// The type of what is between.
  ty : Val
}

///|
/// The boundary of the elements of the type `ty`, a path of paths.
fn path_boundary(c : Cxt, ty : Val) -> PathBoundary {
  let mut c = c
  let mut ty = force(ty)
  let mut faces : Array[(Val, Val)] = []
  let dims : Array[(String, Icit, Tm)] = []
  while ty is VData("%PathP", [(a, _), (x, _), (y, _)]) {
    let r = v_var(c.lvl)
    let at_face = (f : (Val, Val)) => {
      let on = (v : Val) => {
        faces_of(f.0).fold(init=v, (v, face) => on_face(face, v).unwrap_or(v))
      }
      (f.0, papp(on(a), on(x), on(y), f.1, r))
    }
    faces = faces.map(at_face)
    faces.push((ineg(r), x))
    faces.push((r, y))
    let i = fresh_name(c.names, "i")
    dims.push((i, Expl, Global("%I")))
    c = c.bind(i, interval())
    ty = force(ap(a, r))
  }
  { cxt: c, dims, faces, ty, }
}

///|
/// A constructor `c(..) : Path(x, y)` of the datatype `d` (`rt` is its type,
/// in the context `c2` of its arguments): a higher inductive type. The
/// constructor takes the dimensions as further arguments, and reduces on
/// their ends (`PathCon`).
fn elab_path_con(
  d : String,
  cd : @parser.ConDecl,
  c2 : Cxt,
  impls : Array[(String, Icit, Tm)],
  ebs : Array[(String, Icit, Tm)],
  rt : Tm,
) -> Unit raise ElabError {
  let di = data_info(d).unwrap()
  let name = d + "::" + cd.name
  let bs = concat(impls, ebs)
  let { cxt: c, dims, faces, ty, } = path_boundary(c2, c2.eval(rt))
  match ty {
    VData(d2, sp) if d2 == d =>
      for k = 0; k < di.nparams; k = k + 1 {
        if !c.try_unify(sp[k].0, v_var(k)) {
          c2.fail(
            "constructor " +
            cd.name +
            " must return a path in " +
            d +
            " applied to its parameters",
          )
        }
      }
    _ => c2.fail("constructor " + cd.name + " must return a path in " + d)
  }
  if di.is_prop {
    c2.fail("a proposition cannot have path constructors (" + cd.name + ")")
  }
  let all = concat(bs, dims)
  let in_args = (t : Tm) => lams(all, t)
  let ts = [pis(all, c.quote(ty)), pis(bs, rt)]
  for f in faces {
    ts.push(in_args(c.quote(f.0)))
    ts.push(in_args(c.quote(f.1)))
  }
  let ts = finish(empty_cxt(cd.pos), name, ts)
  let strip = (t : Tm) => {
    let mut t = t
    for _ in 0..<all.length() {
      if t is Lam(_, _, _, b) {
        t = b
      }
    }
    t
  }
  let own = bs.length() - di.nparams
  let nimpl = own - ebs.length()
  // the names of the arguments and dimensions are the labels of patterns
  let fs : Array[(Tm, Tm)] = []
  for k = 2; k < ts.length(); k = k + 2 {
    let end = strip(ts[k + 1])
    // (a path has values)
    if tm_may_raise(end, fresh_vars(0, all.length()), 0) {
      c.fail("an end of the path " + cd.name + " may raise an error")
    }
    fs.push((strip(ts[k]), end))
  }
  register(
    name,
    ts[0],
    GCon({
      name,
      data: d,
      nparams: di.nparams,
      nargs: own + dims.length(),
      nimpl,
    }),
  )
  hits.set(d, true)
  path_cons.set(name, { total: all.length(), faces: fs, })
  // the constructor as a path
  let nb = bs.length()
  let nd = dims.length()
  let mut con = Global(name)
  for k = 0; k < all.length(); k = k + 1 {
    con = App(con, Var(all.length() - 1 - k), all[k].1)
  }
  let body = path_of(
    eval(
      fresh_vars(0, nb),
      {
        let mut t = ts[1]
        for _ in 0..<nb {
          if t is Pi(_, _, _, _, b) {
            t = b
          }
        }
        t
      },
    ),
    nb,
    nd,
    con,
  )
  let w = path_wrapper(name)
  register(w, ts[1], GFunc(Some(lams(bs, body)), false, nb))
}

///|
/// The path `(i) => (j) => .. con` of type `ty`, in a context with `lvl`
/// variables; `con` is under the `nd` dimensions.
fn path_of(ty : Val, lvl : Int32, nd : Int32, con : Tm) -> Tm {
  if nd == 0 {
    return con
  }
  match force(ty) {
    VData("%PathP", [(a, _), (x, _), (y, _)]) => {
      let q = (v : Val) => quote(lvl, v)
      let under = ap(a, v_var(lvl))
      prim("%plam", [
        Lam("i", Expl, true, quote(lvl + 1, under)),
        q(x),
        q(y),
        Lam("i", Expl, true, path_of(under, lvl + 1, nd - 1, con)),
      ])
    }
    _ => con
  }
}

// ---------------------------------------------------------------------------
// The Prelude in cubical mode

///|
/// What the Prelude has only without cubical type theory: its proof needs
/// the K rule or proof irrelevance.
let not_cubical : Map[String, Bool] = @percheck.names()

///|
/// Remove the functions of the Prelude whose definitions do not check in
/// cubical type theory, and what uses them.
fn drop_unproved() -> Unit {
  let removed : Map[String, Bool] = Map([])
  for n, g in globals {
    if g.kind is GFunc(None, _, _) {
      removed.set(n, true)
    }
  }
  remove_globals(removed)
  for n in removed.keys() {
    not_cubical.set(n, true)
  }
}

///|
/// `ctl` operations (see doc/mbtpp/effects.md): handlers that resume any
/// number of times. Code that may perform them is translated into code that
/// returns a computation, a value of `%Comp`:
///
/// - `Pure(v)`: done, with the value `v`;
/// - `Op(m, i, p, k)`: performs operation `i` of the handler with marker `m`;
///   `p` applies a function to the operation's arguments, `k` is the rest of
///   the computation, given the result of the operation;
/// - `Ret(v)`, `Brk`, `Cont`: `return v`, `break` and `continue`, on their
///   way to the function or the loop.
///
/// A handler (`%eff_handle`) runs the arm of its operations, with `resume`
/// = `v => handle(k(v))`, and passes the others on with a longer `k`. The
/// marker of a handler is fresh each time it runs: handlers are lexically
/// scoped. `let mut` variables keep their values per resumption: each bind
/// saves the variables of its function when an operation passes, and the
/// continuation restores them.
///
/// During elaboration, effectful calls are marked `%mcall[row](call)`, and
/// function bodies `%mbody[row](body)`; a `try` with `ctl` arms is
/// `%handle(marker, dispatch, body)`. When a body is stored, the marks are
/// lowered (`lower`): bodies whose row has a `ctl` effect are translated,
/// the others keep direct code. A function with effect variables gets other
/// versions, used where these stand for `ctl` effects (`ensure_m`).

// ---------------------------------------------------------------------------
// Named terms, to write the runtime

///|
priv enum N {
  NV(String)
  NG(String)
  NLit(Lit)
  NApp(N, Array[N])
  NLam(Array[String], N)
  NLet(String, N, N)
  NSeq(N, N)
  /// A match on a `%Comp`: (constructor, variables, body), and a default
  /// (the value is bound to the given name).
  NCase(N, Array[(String, Array[String], N)], (String, N)?)
  NIf(N, N, N)
  NCon(String, Array[N])
}

///|
fn n_index(scope : Array[String], x : String) -> Int32 {
  for k = scope.length() - 1; k >= 0; k = k - 1 {
    if scope[k] == x {
      return scope.length() - 1 - k
    }
  }
  abort("ctl runtime: unbound " + x)
}

///|
fn n_tm(n : N, scope : Array[String]) -> Tm {
  match n {
    NV(x) => Var(n_index(scope, x))
    NG(g) => Global(g)
    NLit(l) => Lit(l)
    NApp(f, args) => {
      let mut t = n_tm(f, scope)
      for a in args {
        // (a type argument)
        let icit = if a is NG("%Any") { Impl } else { Expl }
        t = App(t, n_tm(a, scope), icit)
      }
      t
    }
    NLam(xs, b) => {
      let s = concat(scope, xs)
      let mut t = n_tm(b, s)
      for k = xs.length() - 1; k >= 0; k = k - 1 {
        t = Lam(xs[k], Expl, true, t)
      }
      t
    }
    NLet(x, v, b) => Let(x, any_ty(), n_tm(v, scope), n_tm(b, push1(scope, x)))
    NSeq(a, b) => Seq(n_tm(a, scope), n_tm(b, scope))
    NCase(s, cases, dflt) => {
      let cls : Array[Clause] = []
      for c in cases {
        let (con, xs, body) = c
        let s2 = concat(push1(scope, "%con"), xs)
        cls.push({
          pats: [CPCon("%Comp::" + con, xs.map(x => CPVar(x)))],
          cond: None,
          body: n_tm(body, s2),
        })
      }
      match dflt {
        Some((x, body)) =>
          cls.push({
            pats: [CPVar(x)],
            cond: None,
            body: n_tm(body, push1(scope, x)),
          })
        None => ()
      }
      Match([n_tm(s, scope)], cls)
    }
    NIf(c, t, f) =>
      Match([n_tm(c, scope)], [
        {
          pats: [CPLit(LBool(true))],
          cond: None,
          body: n_tm(t, push1(scope, "%t")),
        },
        { pats: [CPWild], cond: None, body: n_tm(f, push1(scope, "%f")), },
      ])
    NCon(c, fields) => comp(c, fields.map(f => n_tm(f, scope)))
  }
}

///|
/// The type of the runtime's values (not erased; never checked).
fn any_ty() -> Tm {
  Global("%Any")
}

///|
/// A `%Comp` constructor applied to its fields (its four type parameters are
/// not used).
fn comp(con : String, fields : Array[Tm]) -> Tm {
  let mut t = Global("%Comp::" + con)
  for _ in 0..<4 {
    t = App(t, any_ty(), Impl)
  }
  for f in fields {
    t = App(t, f, Expl)
  }
  t
}

///|
fn napp(g : String, args : Array[N]) -> N {
  NApp(NG(g), args)
}

///|
fn is_int(a : N, b : N) -> N {
  napp(prelude_fn("Int::op_equal"), [a, b])
}

///|
let ctl_ready : Ref[Bool] = @percheck.cell(false)

///|
/// Define the runtime of `ctl` operations (once per check).
fn ensure_ctl_runtime() -> Unit {
  if ctl_ready.val && globals.contains("%eff_bind") {
    return
  }
  ctl_ready.val = true
  let any = any_ty()
  let fn_ty = (n : Int32) => {
    let mut t = any
    for _ in 0..<n {
      t = Pi("_", Expl, true, any, t)
    }
    t
  }
  let def = (name : String, params : Array[String], body : N) => {
    register(name, fn_ty(params.length()), GFunc(None, false, params.length()))
    let t = n_tm(NLam(params, body), [])
    globals
    .get(name)
    .unwrap()
    .set_kind(GFunc(Some(t), contains_imperative(t), params.length()))
  }
  register(
    "%effect_marker",
    Pi("_", Expl, true, Global("Unit"), Global("Int")),
    GPrim("%effect_marker", 1),
  )
  // bind(c, f, save): `save()` saves the `let mut` variables of the bind's
  // function and returns their restorer
  def(
    "%eff_bind",
    ["c", "f", "save"],
    NCase(
      NV("c"),
      [
        ("Pure", ["v"], NApp(NV("f"), [NV("v")])),
        (
          "Op",
          ["m", "i", "p", "k"],
          NLet(
            "r",
            NApp(NV("save"), [NLit(LUnit)]),
            NCon("Op", [
              NV("m"),
              NV("i"),
              NV("p"),
              NLam(
                ["v"],
                NSeq(
                  NApp(NV("r"), [NLit(LUnit)]),
                  napp("%eff_bind", [
                    NApp(NV("k"), [NV("v")]),
                    NV("f"),
                    NV("save"),
                  ]),
                ),
              ),
            ]),
          ),
        ),
      ],
      Some(("other", NV("other"))),
    ),
  )
  // handle(c, marker, dispatch): dispatch(i, p, resume)
  def(
    "%eff_handle",
    ["c", "marker", "dispatch"],
    NCase(
      NV("c"),
      [
        (
          "Op",
          ["m", "i", "p", "k"],
          NLet(
            "resume",
            NLam(
              ["v"],
              napp("%eff_handle", [
                NApp(NV("k"), [NV("v")]),
                NV("marker"),
                NV("dispatch"),
              ]),
            ),
            NIf(
              is_int(NV("m"), NV("marker")),
              NApp(NV("dispatch"), [NV("i"), NV("p"), NV("resume")]),
              NCon("Op", [NV("m"), NV("i"), NV("p"), NV("resume")]),
            ),
          ),
        ),
      ],
      Some(("other", NV("other"))),
    ),
  )
  // the value of a computation in direct code
  def(
    "%eff_run",
    ["c"],
    NCase(
      NV("c"),
      [("Pure", ["v"], NV("v"))],
      Some(
        (
          "other",
          napp(prelude_fn("abort"), [
            // (its type argument)
            NG("%Any"),
            NLit(
              LStr(
                "an operation was performed after the `try` that handles it had ended",
              ),
            ),
          ]),
        ),
      ),
    ),
  )
  // the end of a function: `return v` is its result
  def(
    "%eff_fn",
    ["c"],
    NCase(
      NV("c"),
      [
        ("Ret", ["v"], NCon("Pure", [NV("v")])),
        (
          "Op",
          ["m", "i", "p", "k"],
          NCon("Op", [
            NV("m"),
            NV("i"),
            NV("p"),
            NLam(["v"], napp("%eff_fn", [NApp(NV("k"), [NV("v")])])),
          ]),
        ),
      ],
      Some(("other", NV("other"))),
    ),
  )
  // `return`, `break` and `continue` leave a `try` and all that its arms do,
  // also the functions and the loops around a `resume` there. So they are an
  // operation for the marker `jump` of the `try`,
  def(
    "%eff_leave",
    ["c", "jump"],
    {
      let leave = (k : Int32, v : N) => {
        let k = NLit(LInt(k))
        NCon("Op", [NV("jump"), k, v, NLam(["v"], NCon("Pure", [NV("v")]))])
      }
      NCase(
        NV("c"),
        [
          ("Ret", ["v"], leave(0, NV("v"))),
          ("Brk", [], leave(1, NLit(LUnit))),
          ("Cont", [], leave(2, NLit(LUnit))),
          (
            "Op",
            ["m", "i", "p", "k"],
            NCon("Op", [
              NV("m"),
              NV("i"),
              NV("p"),
              NLam(
                ["v"],
                napp("%eff_leave", [NApp(NV("k"), [NV("v")]), NV("jump")]),
              ),
            ]),
          ),
        ],
        Some(("other", NV("other"))),
      )
    },
  )
  // which becomes a jump again outside of it
  def(
    "%eff_jump",
    ["c", "jump"],
    NCase(
      NV("c"),
      [
        (
          "Op",
          ["m", "i", "p", "k"],
          NIf(
            is_int(NV("m"), NV("jump")),
            NIf(
              is_int(NV("i"), NLit(LInt(0))),
              NCon("Ret", [NV("p")]),
              NIf(
                is_int(NV("i"), NLit(LInt(1))),
                NCon("Brk", []),
                NCon("Cont", []),
              ),
            ),
            NCon("Op", [
              NV("m"),
              NV("i"),
              NV("p"),
              NLam(
                ["v"],
                napp("%eff_jump", [NApp(NV("k"), [NV("v")]), NV("jump")]),
              ),
            ]),
          ),
        ),
      ],
      Some(("other", NV("other"))),
    ),
  )
  // the body of a loop, then `next(())` (also on `continue`), or `done`
  // on `break`
  def(
    "%eff_body",
    ["c", "next"],
    NCase(
      NV("c"),
      [
        ("Pure", ["v"], NApp(NV("next"), [NLit(LUnit)])),
        ("Cont", [], NApp(NV("next"), [NLit(LUnit)])),
        ("Brk", [], NCon("Pure", [NLit(LUnit)])),
        (
          "Op",
          ["m", "i", "p", "k"],
          NCon("Op", [
            NV("m"),
            NV("i"),
            NV("p"),
            NLam(
              ["v"],
              napp("%eff_body", [NApp(NV("k"), [NV("v")]), NV("next")]),
            ),
          ]),
        ),
      ],
      Some(("other", NV("other"))),
    ),
  )
  // while(cond, body, step): thunks of computations
  def(
    "%eff_while",
    ["cond", "body", "step"],
    napp("%eff_bind", [
      NApp(NV("cond"), [NLit(LUnit)]),
      NLam(
        ["b"],
        NIf(
          NV("b"),
          napp("%eff_body", [
            NApp(NV("body"), [NLit(LUnit)]),
            NLam(
              ["_"],
              napp("%eff_bind", [
                NApp(NV("step"), [NLit(LUnit)]),
                NLam(
                  ["_"],
                  napp("%eff_while", [NV("cond"), NV("body"), NV("step")]),
                ),
                NG("%eff_nosave"),
              ]),
            ),
          ]),
          NCon("Pure", [NLit(LUnit)]),
        ),
      ),
      NG("%eff_nosave"),
    ]),
  )
  def("%eff_nosave", ["_"], NLam(["_"], NLit(LUnit)))
}

// ---------------------------------------------------------------------------
// Shifting

///|
/// Shift the free variables (index >= c) of `t` by `d`; all constructs.
pub fn shift_tm(t : Tm, d : Int32, c : Int32) -> Tm {
  if d == 0 {
    return t
  }
  let go = (x : Tm) => shift_tm(x, d, c)
  let cl = (k : Clause) => k.map(b => shift_tm(b, d, c + pats_slots(k.pats)))
  match t {
    Var(ix) => if ix >= c { Var(ix + d) } else { t }
    Lam(x, i, g, b) => Lam(x, i, g, shift_tm(b, d, c + 1))
    App(f, a, i) => App(go(f), go(a), i)
    Pi(x, i, g, a, b) => Pi(x, i, g, go(a), shift_tm(b, d, c + 1))
    Let(x, a, v, b) => Let(x, go(a), go(v), shift_tm(b, d, c + 1))
    LetMut(x, a, v, b) => LetMut(x, go(a), go(v), shift_tm(b, d, c + 1))
    Assign(ix, v) => Assign(if ix >= c { ix + d } else { ix }, go(v))
    Match(ss, cls) => Match(ss.map(go), cls.map(cl))
    Try(b, cls) => Try(go(b), cls.map(cl))
    Raises(a, e) => Raises(go(a), go(e))
    While(a, b, s) => While(go(a), go(b), go(s))
    Return(v) => Return(go(v))
    Raise(v) => Raise(go(v))
    Seq(a, b) => Seq(go(a), go(b))
    Defer(a, b) => Defer(go(a), go(b))
    ArrayLit(es) => ArrayLit(es.map(go))
    // its arguments are the variables of the mask, the last one being
    // variable 0
    InsertedMeta(m, mask) => {
      let n = mask.length()
      let at = if c < n { n - c } else { 0 }
      if d > 0 {
        InsertedMeta(
          m,
          mask[0:at].to_owned() + Array::make(d, false) + mask[at:].to_owned(),
        )
      } else {
        let mut u = Meta(m)
        for i = 0; i < n; i = i + 1 {
          if mask[i] {
            u = App(u, go(Var(n - 1 - i)), Expl)
          }
        }
        u
      }
    }
    _ => t
  }
}

// ---------------------------------------------------------------------------
// Marks

///|
fn mark(g : String, row : Tm, t : Tm) -> Tm {
  App(App(Global(g), row, Impl), t, Expl)
}

///|
/// Could a row contain `ctl` effects (now or once its metas are solved)?
fn row_may_ctl(row : Val) -> Bool {
  let (items, tail) = row_flat(row)
  items.iter().any(it => item_effect(it) is Some(n) && is_ctl_effect(n)) ||
  !(tail is VData("%RowNil", _))
}

///|
/// Mark an effectful call (or `perform`) whose row may contain `ctl` effects.
fn mark_call(cxt : Cxt, t : Tm, row : Val) -> Tm {
  if cxt.in_type || !row_may_ctl(row) {
    t
  } else {
    mark("%mcall", cxt.quote(row), t)
  }
}

///|
/// Mark the body of a function or lambda whose row may contain `ctl` effects.
fn mark_body(cxt : Cxt, t : Tm, row : Val) -> Tm {
  if cxt.in_type || !row_may_ctl(row) {
    t
  } else {
    mark("%mbody", cxt.quote(row), t)
  }
}

///|
/// Does the effect have `ctl` operations (`%Resume`: the calls of `resume`)?
fn is_ctl_effect(name : String) -> Bool {
  name == "%Resume" ||
  (match effect_decls.get(name) {
    Some(ops) => ops.iter().any(op => effect_ops[op].ctl)
    None => false
  })
}

///|
/// Is a (marked) row `ctl`? Effect variables are not: a function called where
/// they are has another version (`translated`).
fn row_is_ctl(row : Tm) -> Bool {
  let mut r = row
  while r is App(App(Global("%Row"), item, _), rest, _) {
    if (flatten_app(item).0 is Global(n) && is_ctl_effect(n)) ||
      row_is_ctl(item) {
      return true
    }
    r = rest
  }
  false
}

///|
/// Do the effects `e` of a codomain (`%Effs[row, err]`) have `ctl` operations?
/// A function of such a type returns a computation.
pub fn has_ctl_effect(e : Tm) -> Bool {
  e is App(App(Global("%Effs"), row, _), _, _) && row_is_ctl(row)
}

///|
/// Does the row of a function's type have an effect variable?
fn global_row_has_var(name : String) -> Bool {
  global_row_param(name) is Some(_)
}

///|
/// The parameter of the function that is the effect variable of its row.
fn global_row_param(name : String) -> Int32? {
  match globals.get(name) {
    Some({ ty, kind: GFunc(_, _, n) | GPrim(_, n), .. }) => {
      let mut t = ty
      for _ in 0..<n {
        match t {
          Pi(_, _, _, _, b) => t = b
          _ => return None
        }
      }
      match t {
        Raises(_, App(App(Global("%Effs"), row, _), _, _)) => {
          let mut r = row
          while r is App(App(Global("%Row"), _, _), rest, _) {
            r = rest
          }
          match flatten_app(r).0 {
            Var(ix) if ix < n => Some(n - 1 - ix)
            _ => None
          }
        }
        _ => None
      }
    }
    _ => None
  }
}

// ---------------------------------------------------------------------------
// Lowering

///|
/// The parameters of definitions that are effect variables (`row_params`).
let known_row_params : Map[String, Array[Int32]] = @percheck.names()

///|
/// The parameters of `n` that its type has as an effect: of a function that it
/// takes or gives, of its own calls, or of a datatype (`Box[e]`, with a function
/// of the effects `e` in it).
fn row_params(n : String) -> Array[Int32] {
  if known_row_params.get(n) is Some(ps) {
    return ps
  }
  // (while it is being computed)
  known_row_params.set(n, [])
  guard globals.get(n) is Some(g) else { return [] }
  let found : Array[Int32] = []
  let note = (t : Tm, lvl : Int32) => {
    if t is Var(ix) && ix < lvl && !found.contains(lvl - 1 - ix) {
      found.push(lvl - 1 - ix)
    }
  }
  letrec row = (r : Tm, lvl : Int32) => {
    match r {
      App(App(Global("%Row"), item, _), rest, _) => {
        row(item, lvl)
        row(rest, lvl)
      }
      _ => note(r, lvl)
    }
  }
  and go = (t : Tm, lvl : Int32) => {
    match t {
      App(App(Global("%Effs"), r, _), _, _) => row(r, lvl)
      App(_, _, _) if flatten_app(t) is (Global(d), args) =>
        for k in row_params(d) {
          if k < args.length() {
            row(args[k].0, lvl)
          }
        }
      _ => ()
    }
    tm_any(t, lvl, types=true, (t, lvl) => {
      go(t, lvl)
      false
    })
    |> ignore
  }
  go(g.ty, 0)
  // (those of a datatype are in its constructors)
  if data_info(n) is Some(di) {
    for c in di.cons {
      if globals.get(c) is Some(g) {
        go(g.ty, 0)
      }
    }
    found.retain(k => k < di.nparams)
  } else {
    // the parameters come first: the other variables are bound in the types
    let mut arity = 0
    let mut t = g.ty
    while t is Pi(_, _, _, _, b) {
      arity = arity + 1
      t = b
    }
    found.retain(k => k < arity)
  }
  known_row_params.set(n, found)
  found
}

///|
/// The parameters of `n`, applied to `args`, that are `ctl` effects here: its
/// code calls functions that return computations.
fn ctl_params(n : String, args : Array[(Tm, Icit)]) -> Array[Int32] {
  if translated.contains(n) ||
    !(globals.get(n) is Some({ kind: GFunc(_, _, _) | GPrim(_, _), .. })) ||
    is_operation(n) {
    return []
  }
  // (a field is what the struct has: only its own parameters count)
  let from = if is_field(Global(n)) { global_arity(n) } else { 0 }
  row_params(n).filter(k => {
    k >= from && k < args.length() && row_is_ctl(args[k].0)
  })
}

///|
/// The bodies of functions before they are lowered, for their translated
/// versions.
let marked_bodies : Map[String, Tm] = @percheck.names()

///|
/// The translated versions: the function, and its parameters that are `ctl`
/// effects.
let translated : Map[String, (String, Array[Int32])] = @percheck.names()

///|
/// Translated versions waiting for the body of their function.
let pending_m : Array[String] = @percheck.array()

///|
/// An error found while translating (reported by the declaration).
let ctl_error : Ref[String?] = @percheck.cell(None)

///|
/// The body to store for the function `name` (marked `body`).
fn lower_body(name : String, body : Tm) -> Tm {
  if has_marks(body) || !row_params(name).is_empty() {
    marked_bodies.set(name, body)
  }
  let out = lower(body)
  let waiting = pending_m.filter(m => translated[m].0 == name)
  pending_m.retain(m => !waiting.contains(m))
  waiting.each(make_m)
  out
}

///|
/// Does `t` have something that `lower` changes?
fn has_marks(t : Tm) -> Bool {
  tm_has(t, types=false, x => {
    match x {
      Global(n) => Some(n is ("%mcall" | "%mbody" | "%marm" | "%handle"))
      App(_, _, _) if flatten_app(x) is (Global(n), args) &&
        !ctl_params(n, args).is_empty() => Some(true)
      _ => None
    }
  })
}

///|
/// The version of the function `name` where its parameters `ks` are `ctl`
/// effects, made now or once its body is known.
fn ensure_m(name : String, ks : Array[Int32]) -> String {
  let m = name + "$" + ks.map(k => k.to_string()).join("_") + "$m"
  if globals.contains(m) {
    return m
  }
  let g = globals.get(name).unwrap()
  let n = match g.kind {
    GFunc(_, _, n) => n
    _ => 0
  }
  register(m, with_ctl(g.ty, ks, 0), GFunc(None, false, n))
  translated.set(m, (name, ks))
  if marked_bodies.contains(name) {
    make_m(m)
  } else {
    pending_m.push(m)
  }
  m
}

///|
/// Its body: that of the function, with `ctl` effects for these parameters.
fn make_m(m : String) -> Unit {
  let (name, ks) = translated[m]
  guard marked_bodies.get(name) is Some(body) &&
    globals.get(m) is Some({ kind: GFunc(_, _, n), .. } as g) else {
    return
  }
  let mut lambdas = 0
  let mut t = body
  while t is Lam(_, _, _, b) {
    lambdas = lambdas + 1
    t = b
  }
  if ks.any(k => k >= lambdas) {
    no_ctl_version("a function that " + show_def(name) + " returns")
    return
  }
  let t = lower(with_ctl(body, ks, 0))
  g.set_kind(GFunc(Some(t), contains_imperative(t), n))
  // unfolded where the function is (controlled unfolding)
  unfold_deps.set(m, [name])
}

///|
/// `t`, a function or its type under `k` of its parameters, with `ctl` effects
/// for the parameters `ks`.
fn with_ctl(t : Tm, ks : Array[Int32], k : Int32) -> Tm {
  let body = (b : Tm) => {
    let b = with_ctl(b, ks, k + 1)
    if ks.contains(k) {
      tm_subst(b, 0, (ix, d) => if ix == 0 { some_ctl() } else { Var(ix + d) })
    } else {
      b
    }
  }
  match t {
    Lam(x, i, g, b) if ks.any(j => j >= k) => Lam(x, i, g, body(b))
    Pi(x, i, g, a, b) if ks.any(j => j >= k) => Pi(x, i, g, a, body(b))
    _ => t
  }
}

///|
/// A row that is `ctl`.
fn some_ctl() -> Tm {
  let item = App(Global("%Resume"), Global("%RowNil"), Impl)
  App(App(Global("%Row"), item, Impl), Global("%RowNil"), Impl)
}

///|
/// Remove the marks of direct code, translating the bodies of `ctl`
/// functions and the `try`s with `ctl` arms. A function that gets a `ctl`
/// effect becomes the version for it, also where it is not called.
fn lower(t : Tm) -> Tm {
  let go = (x : Tm) => lower(x)
  match t {
    App(App(Global("%mcall"), _, _), c, _) => go(c)
    App(App(Global("%mbody"), row, _), b, _) =>
      if row_is_ctl(row) {
        App(Global("%eff_fn"), m_tr(b, []), Expl)
      } else {
        go(b)
      }
    // the body of a `ctl` arm: its `return` goes on to the function
    App(App(Global("%marm"), _, _), b, _) => m_tr(b, [])
    App(App(App(Global("%handle"), marker, _), dispatch, _), body, _) => {
      let h = handle_tm(marker, dispatch, body)
      // `return`, `break` and `continue` in the body or the arms leave the
      // `try`: done here, in direct code
      let ret = [body, dispatch]
        .iter()
        .any(t => has_jump(t, true, lambdas=true))
      let brk = [body, dispatch]
        .iter()
        .any(t => has_jump(t, false, lambdas=true))
      if !ret && !brk {
        return App(Global("%eff_run"), h, Expl)
      }
      let pv = (c : String) => [CPCon("%Comp::" + c, [CPVar("v")])]
      let cls : Array[Clause] = [
        { pats: pv("Pure"), cond: None, body: Var(0), },
      ]
      if ret {
        cls.push({ pats: pv("Ret"), cond: None, body: Return(Var(0)), })
      }
      if brk {
        cls.push({ pats: [CPCon("%Comp::Brk", [])], cond: None, body: Break, })
        cls.push({
          pats: [CPCon("%Comp::Cont", [])],
          cond: None,
          body: Continue,
        })
      }
      cls.push({
        pats: [CPVar("c")],
        cond: None,
        body: App(Global("%eff_run"), Var(0), Expl),
      })
      Match([h], cls)
    }
    App(f, a, i) =>
      if flatten_app(t) is (Global(n), args) && ctl_version(n, args) is Some(m) {
        apps(Global(m), args.map(a => (go(a.0), a.1)))
      } else {
        if i == Impl && flatten_app(f).0 is Var(_) && row_is_ctl(a) {
          no_ctl_version("a function that is not known")
        }
        App(go(f), go(a), i)
      }
    Lam(x, i, g, b) => Lam(x, i, g, go(b))
    Let(x, a, v, b) => Let(x, a, go(v), go(b))
    LetMut(x, a, v, b) => LetMut(x, a, go(v), go(b))
    Assign(ix, v) => Assign(ix, go(v))
    Match(ss, cls) => Match(ss.map(go), cls.map(c => c.map(go)))
    Try(b, cls) => Try(go(b), cls.map(c => c.map(go)))
    While(a, b, s) => While(go(a), go(b), go(s))
    Return(v) => Return(go(v))
    Raise(v) => Raise(go(v))
    Seq(a, b) => Seq(go(a), go(b))
    Defer(a, b) => Defer(go(a), go(b))
    ArrayLit(es) => ArrayLit(es.map(go))
    _ => t
  }
}

///|
/// The version of `n` for its arguments `args`, if it needs one.
fn ctl_version(n : String, args : Array[(Tm, Icit)]) -> String? {
  let ks = ctl_params(n, args)
  if ks.is_empty() {
    return None
  }
  if is_field(Global(n)) || globals[n].kind is GPrim(_, _) {
    no_ctl_version(show_def(n))
    return None
  }
  Some(ensure_m(n, ks))
}

///|
fn no_ctl_version(what : String) -> Unit {
  ctl_error.val = Some(
    "`ctl` operations cannot be performed through the effect variable of " +
    what +
    ": only a top-level function has another version for them",
  )
}

///|
/// A handler: its body is translated (a new function frame).
fn handle_tm(marker : Tm, dispatch : Tm, body : Tm) -> Tm {
  let call = (f : String, args : Array[Tm]) => {
    apps(Global(f), args.map(a => (a, Expl)))
  }
  if ![body, dispatch]
    .iter()
    .any(t => {
      has_jump(t, true, lambdas=true) || has_jump(t, false, lambdas=true)
    }) {
    return call("%eff_handle", [m_tr(body, []), lower(marker), lower(dispatch)])
  }
  // under `jump`, the marker of its jumps: the body and the arms leave
  let shifted = (t : Tm, d : Int32) => shift_tm(t, d, 0)
  let mut arms = lower(shifted(dispatch, 4))
  for ix in [2, 1, 0] {
    arms = App(arms, Var(ix), Expl)
  }
  arms = call("%eff_leave", [arms, Var(3)])
  for x in ["resume", "p", "i"] {
    arms = Lam(x, Expl, true, arms)
  }
  let inside = call("%eff_handle", [
    call("%eff_leave", [m_tr(shifted(body, 1), []), Var(0)]),
    lower(shifted(marker, 1)),
    arms,
  ])
  Let(
    "jump",
    Global("Int"),
    App(Global("%effect_marker"), Lit(LUnit), Expl),
    call("%eff_jump", [inside, Var(0)]),
  )
}

// ---------------------------------------------------------------------------
// Translation

///|
/// Can `t` be evaluated directly in translated code: no `ctl` call, no
/// `return`, no `break`/`continue` out of `t`?
fn is_direct(t : Tm, loops : Int32) -> Bool {
  let go = (x : Tm) => is_direct(x, loops)
  match t {
    App(App(Global("%mcall"), row, _), c, _) => !row_is_ctl(row) && go(c)
    App(App(App(Global("%handle"), _, _), _, _), _, _) => false
    Return(_) => false
    Break | Continue => loops > 0
    While(a, b, s) => go(a) && is_direct(b, loops + 1) && go(s)
    // a lambda is a value; its body is lowered on its own
    Lam(_, _, _, _) => true
    App(f, a, _) => go(f) && go(a)
    Let(_, _, v, b) | LetMut(_, _, v, b) => go(v) && go(b)
    Match(ss, cls) =>
      ss.iter().all(go) &&
      cls.iter().all(c => go(c.body) && c.cond.map(go).unwrap_or(true))
    Try(b, cls) =>
      go(b) && cls.iter().all(c => go(c.body) && c.cond.map(go).unwrap_or(true))
    Seq(a, b) | Defer(a, b) => go(a) && go(b)
    Assign(_, v) | Raise(v) => go(v)
    ArrayLit(es) => es.iter().all(go)
    _ => true
  }
}

///|
fn pure_tm(t : Tm) -> Tm {
  comp("Pure", [t])
}

///|
/// `%eff_bind(c, f, save)`; `muts` are the indices of the `let mut`
/// variables of the frame, where the bind is.
fn bind_tm(c : Tm, f : Tm, muts : Array[Int32]) -> Tm {
  App(App(App(Global("%eff_bind"), c, Expl), f, Expl), save_tm(muts), Expl)
}

///|
/// The computation `c` in tail position: a bind, if it is needed to save the
/// `let mut` variables here too.
fn saving(c : Tm, muts : Array[Int32]) -> Tm {
  if muts.is_empty() {
    c
  } else {
    bind_tm(c, Lam("v", Expl, true, pure_tm(Var(0))), muts)
  }
}

///|
/// A function saving the variables `muts` (indices) and returning their
/// restorer.
fn save_tm(muts : Array[Int32]) -> Tm {
  if muts.length() == 0 {
    return Global("%eff_nosave")
  }
  let n = muts.length()
  // under `_` and the saved values s0 .. s(n-1), then `_` again
  let mut restore = Lit(LUnit)
  for k = n - 1; k >= 0; k = k - 1 {
    // inside the restorer: `_`(0), s(n-1) .. s0, `_`
    let s_ix = 1 + (n - 1 - k)
    let x_ix = muts[k] + 1 + n + 1
    restore = Seq(Assign(x_ix, Var(s_ix)), restore)
  }
  let mut body = Lam("_", Expl, true, restore)
  for k = n - 1; k >= 0; k = k - 1 {
    // `let s_k = x_k`, under `_` and s0 .. s(k-1)
    body = Let("s", any_ty(), Var(muts[k] + 1 + k), body)
  }
  Lam("_", Expl, true, body)
}

///|
/// Shift the indices of `let mut` variables when going under `d` binders.
fn shift_muts(muts : Array[Int32], d : Int32) -> Array[Int32] {
  muts.map(i => i + d)
}

///|
/// The translation of `t`: a term whose value is a computation. `muts`:
/// indices of the `let mut` variables of the current function.
fn m_tr(t : Tm, muts : Array[Int32]) -> Tm {
  if is_direct(t, 0) {
    return pure_tm(lower(t))
  }
  match t {
    App(App(Global("%mcall"), row, _), c, _) =>
      if row_is_ctl(row) {
        saving(call_tr(c, muts), muts)
      } else {
        m_tr(c, muts)
      }
    App(App(App(Global("%handle"), marker, _), dispatch, _), body, _) =>
      saving(handle_tm(marker, dispatch, body), muts)
    Let(x, a, v, b) =>
      if is_direct(v, 0) {
        Let(x, a, lower(v), m_tr(b, shift_muts(muts, 1)))
      } else {
        bind_tm(
          m_tr(v, muts),
          Lam(x, Expl, true, m_tr(b, shift_muts(muts, 1))),
          muts,
        )
      }
    LetMut(x, a, v, b) =>
      if is_direct(v, 0) {
        LetMut(x, a, lower(v), m_tr(b, [0, ..shift_muts(muts, 1)]))
      } else {
        // under the value's binder `v`: `let mut x = v`
        let b2 = shift_tm(b, 1, 1)
        bind_tm(
          m_tr(v, muts),
          Lam(
            "v",
            Expl,
            true,
            LetMut(
              x,
              shift_tm(a, 1, 0),
              Var(0),
              m_tr(b2, [0, ..shift_muts(muts, 2)]),
            ),
          ),
          muts,
        )
      }
    Seq(a, b) =>
      if is_direct(a, 0) {
        Seq(lower(a), m_tr(b, muts))
      } else {
        bind_tm(
          m_tr(a, muts),
          Lam("_", Expl, true, m_tr(shift_tm(b, 1, 0), shift_muts(muts, 1))),
          muts,
        )
      }
    Assign(ix, v) =>
      bind_tm(
        m_tr(v, muts),
        Lam("v", Expl, true, Seq(Assign(ix + 1, Var(0)), pure_tm(Lit(LUnit)))),
        muts,
      )
    Return(v) =>
      bind_tm(m_tr(v, muts), Lam("v", Expl, true, comp("Ret", [Var(0)])), muts)
    Break => comp("Brk", [])
    Continue => comp("Cont", [])
    While(c, b, s) => {
      let thunk = (x : Tm) => {
        Lam("_", Expl, true, m_tr(shift_tm(x, 1, 0), shift_muts(muts, 1)))
      }
      App(
        App(App(Global("%eff_while"), thunk(c), Expl), thunk(b), Expl),
        thunk(s),
        Expl,
      )
    }
    Match(ss, cls) =>
      seq_tr(ss, muts, (vs, d) => {
        let cls2 = cls.map(cl => {
          let k = pats_slots(cl.pats)
          match cl.cond {
            Some(g) if !is_direct(g, 0) =>
              ctl_error.val = Some("a guard cannot perform `ctl` operations")
            _ => ()
          }
          {
            pats: cl.pats,
            cond: cl.cond.map(g => lower(shift_tm(g, d, k))),
            body: m_tr(shift_tm(cl.body, d, k), shift_muts(muts, d + k)),
          }
        })
        Match(vs, cls2)
      })
    App(_, _, _) => seq_call(t, muts, pure_tm)
    ArrayLit(es) => seq_tr(es, muts, (vs, _) => pure_tm(ArrayLit(vs)))
    Raise(v) =>
      bind_tm(m_tr(v, muts), Lam("v", Expl, true, Raise(Var(0))), muts)
    Try(_, _) | Defer(_, _) => {
      ctl_error.val = Some(
        "`try` and `defer` around code that performs `ctl` operations are not supported yet",
      )
      pure_tm(lower(t))
    }
    // (the others are direct)
    _ => {
      ctl_error.val = Some(
        "internal error: a `ctl` operation is not translated",
      )
      pure_tm(lower(t))
    }
  }
}

///|
/// A call that returns a computation: its arguments are evaluated first.
fn call_tr(c : Tm, muts : Array[Int32]) -> Tm {
  seq_call(c, muts, r => r)
}

///|
/// `build` of the call `c`, whose function and arguments are evaluated from
/// left to right. The mark `%call[row](f, a)` stays on the call (calls.mbt).
fn seq_call(c : Tm, muts : Array[Int32], build : (Tm) -> Tm) -> Tm {
  let (row, c) = match c {
    App(App(App(Global("%call"), row, _), f, _), a, i) =>
      (Some(row), App(f, a, i))
    _ => (None, c)
  }
  let (h, args) = flatten_app(c)
  let h = if h is Global(n) && ctl_version(n, args) is Some(m) {
    Global(m)
  } else {
    h
  }
  seq_tr([h, ..args.map(a => a.0)], muts, (vs, d) => {
    let mut r = vs[0]
    for k = 0; k < args.length(); k = k + 1 {
      r = App(r, vs[k + 1], args[k].1)
    }
    match (row, r) {
      (Some(row), App(f, a, _)) =>
        build(
          App(
            App(App(Global("%call"), shift_tm(row, d, 0), Impl), f, Expl),
            a,
            Expl,
          ),
        )
      _ => build(r)
    }
  })
}

///|
/// Evaluate `parts` from left to right, then `build` from their values
/// (terms valid under `d` new binders, given as the second argument).
/// Direct parts stay in place when no later part needs a bind.
fn seq_tr(
  parts : Array[Tm],
  muts : Array[Int32],
  build : (Array[Tm], Int32) -> Tm,
) -> Tm {
  // the last part that is not direct
  let mut last = -1
  for k = 0; k < parts.length(); k = k + 1 {
    if !is_direct(parts[k], 0) {
      last = k
    }
  }
  if last < 0 {
    return build(parts.map(p => lower(p)), 0)
  }
  // parts 0..=last are bound in order; the others stay in place
  seq_go(parts, muts, 0, last + 1, build)
}

///|
fn seq_go(
  parts : Array[Tm],
  muts : Array[Int32],
  k : Int32,
  n : Int32,
  build : (Array[Tm], Int32) -> Tm,
) -> Tm {
  if k == n {
    // parts 0..n-1 are the variables n-1 .. 0; the rest are shifted
    let vs : Array[Tm] = []
    for j = 0; j < parts.length(); j = j + 1 {
      if j < n {
        vs.push(Var(n - 1 - j))
      } else {
        vs.push(lower(shift_tm(parts[j], n, 0)))
      }
    }
    return build(vs, n)
  }
  let p = shift_tm(parts[k], k, 0)
  let m = shift_muts(muts, k)
  let rest = seq_go(parts, muts, k + 1, n, build)
  if is_direct(p, 0) {
    Let("p", any_ty(), lower(p), rest)
  } else {
    bind_tm(m_tr(p, m), Lam("p", Expl, true, rest), m)
  }
}

///|
/// Does `t` have a `return` (`ret`), or a `break`/`continue` out of `t`
/// (`in_loop`: in the body of a loop of `t`; those in the condition or the
/// update of a loop leave the loop around it)? `lambdas`: also in the lambdas
/// in it, as the arms of a handler are.
pub fn has_jump(
  t : Tm,
  ret : Bool,
  in_loop~ : Bool = false,
  lambdas~ : Bool = false,
) -> Bool {
  tm_has(t, types=false, x => {
    match x {
      Return(_) if ret => Some(true)
      Break | Continue => Some(!ret && !in_loop)
      Lam(_, _, _, _) if !lambdas => Some(false)
      While(a, b, s) =>
        Some(
          has_jump(a, ret, in_loop~, lambdas~) ||
          has_jump(b, ret, in_loop=true, lambdas~) ||
          has_jump(s, ret, in_loop~, lambdas~),
        )
      _ => None
    }
  })
}

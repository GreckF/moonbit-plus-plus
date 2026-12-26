///|
/// Recursive local functions. The core has no local recursion: a local
/// function that calls itself is lifted to a global function `f$go$N`
/// taking the variables of the enclosing context as parameters. Its body is
/// the lambda, where `go` is `f$go$N(ctx)`, and so is the local definition: the
/// function sees the context as it was when it was defined (it may not use
/// `let mut` variables, which a MoonBit closure would share).

///|
/// Lifted functions waiting for the end of the declaration that defines
/// them (their metas may be solved by the rest of it): owner, name, type,
/// body, arity.
let lifted : Array[(String, String, Tm, Tm, Int32)] = @percheck.array()

///|
/// The lifted functions, with the size of their contexts.
let lifted_fns : Map[String, Int32] = @percheck.names()

///|
let lifted_count : Ref[Int32] = @percheck.cell(0)

///|
/// `mentions(e, any_function)`: does `e` have a function?
let any_function : String = "%function"

///|
/// Does `e` mention the variable `x` (ignoring shadowing)?
fn mentions(e : @parser.Expr, x : String) -> Bool {
  let found = Ref(false)
  mention_walk(e, x, found)
  found.val
}

///|
/// Is the variable `x` used by the code `code { e }` when it runs, or does
/// it escape in a splice of `e`? (A splice runs where the code is made.)
fn code_mentions(e : @parser.Expr, x : String) -> Bool {
  let saved = code_depth.val
  code_depth.val = 0
  let found = Ref(false)
  mention_walk(e, x, found)
  code_depth.val = saved
  found.val
}

///|
/// When not negative, `mention_walk` is in `code { }` (for `code_mentions`),
/// that many `code { }` below the code asked about.
/// Not reset: saved and restored around its use by `code_mentions`.
let code_depth : Ref[Int32] = Ref(-1)

///|
fn mention_walk(e : @parser.Expr, x : String, found : Ref[Bool]) -> Unit {
  let walk = (y : @parser.Expr) => mention_walk(y, x, found)
  let walk_s = (st : @parser.Stmt) => mention_walk_s(st, x, found)
  match e {
    EVar(_, y) => if y == x { found.val = true }
    // (see `code_mentions`)
    EApp(_, EVar(_, "%quote"), None, Some([a])) if code_depth.val >= 0 => {
      code_depth.val = code_depth.val + 1
      walk(a)
      code_depth.val = code_depth.val - 1
    }
    EApp(_, EVar(_, "%splice"), None, Some([a])) if code_depth.val > 0 => {
      code_depth.val = code_depth.val - 1
      walk(a)
      code_depth.val = code_depth.val + 1
    }
    // a splice given code (of the variables around it, most likely) runs
    // when that code does
    EApp(_, EVar(_, "%splice"), None, Some([a])) if code_depth.val == 0 => {
      code_depth.val = -1
      if (mentions(a, "%quote") && mentions(a, x)) || escapes(a, x) {
        found.val = true
      }
      code_depth.val = 0
    }
    EApp(_, f, i, a) => {
      walk(f)
      for y in i.unwrap_or([]) {
        walk(y)
      }
      for y in a.unwrap_or([]) {
        walk(y)
      }
    }
    ELam(_, _, _, _, b) => {
      if x == any_function {
        found.val = true
      }
      walk(b)
    }
    EBlock(_, stmts) =>
      for s in stmts {
        walk_s(s)
      }
    EIf(_, c, t, el) => {
      walk(c)
      walk(t)
      el.map(walk) |> ignore
    }
    EMatch(_, s, _, arms) | ETry(_, s, arms, _) => {
      walk(s)
      for a in arms {
        a.cond.map(walk) |> ignore
        a.rhs.map(walk) |> ignore
      }
    }
    ELoop(_, _, args, arms) => {
      args.each(walk)
      for a in arms {
        a.cond.map(walk) |> ignore
        a.rhs.map(walk) |> ignore
      }
    }
    EAnn(_, a, _)
    | EField(_, a, _)
    | EUn(_, _, a)
    | ETryQ(_, a)
    | ERaise(_, a)
    | EMonad(_, a)
    | EUnfold(_, _, a)
    | ELevels(_, a, _)
    | EBind(_, a) => walk(a)
    ERange(_, a, b, _) => {
      walk(a)
      walk(b)
    }
    EPerform(_, _, args) => args.each(walk)
    EMethod(_, a, _, _, args) => {
      walk(a)
      args.each(walk)
    }
    EBin(_, _, a, b) => {
      walk(a)
      walk(b)
    }
    ETuple(_, es) | EArray(_, es) => es.each(walk)
    ESys(_, cs) =>
      for c in cs {
        walk(c.0)
        walk(c.1)
      }
    EStruct(_, fs) => fs.each(f => walk(f.1))
    EReturn(_, v) | EBreak(_, _, v) => v.map(walk) |> ignore
    EContinue(_, _, args) => args.each(walk)
    EIs(_, a, _) => walk(a)
    EInterp(_, parts) =>
      for q in parts {
        if q is IExpr(y) {
          walk(y)
        }
      }
    ETagged(_, _, a, _) => walk(a)
    _ => ()
  }
}

///|
fn mention_walk_s(s : @parser.Stmt, x : String, found : Ref[Bool]) -> Unit {
  let walk = (y : @parser.Expr) => mention_walk(y, x, found)
  let walk_s = (st : @parser.Stmt) => mention_walk_s(st, x, found)
  match s {
    SLet(_, _, _, e)
    | SLetMut(_, _, _, e)
    | SLetBind(_, _, e)
    | SAssign(_, _, _, e)
    | SDefer(_, e)
    | SExpr(_, e) => walk(e)
    SFn(_, d) => {
      if x == any_function {
        found.val = true
      }
      match d.body {
        BodyExpr(b) => walk(b)
        _ => ()
      }
    }
    SGuard(_, c, el) => {
      walk(c)
      el.map(walk) |> ignore
    }
    SWhile(_, c, b) => {
      walk(c)
      walk(b)
    }
    SFor(_, inits, c, ups, b) => {
      inits.each(x => walk(x.1))
      c.map(walk) |> ignore
      ups.each(x => walk(x.1))
      walk(b)
    }
    SForIn(_, _, e, b) => {
      walk(e)
      walk(b)
    }
    SLoopX(_, _, inner, nb) => {
      walk_s(inner)
      nb.map(walk) |> ignore
    }
  }
}

///|
/// The levels of the context (below `lvl`) that `t` refers to, `t` being
/// under `depth` more binders.
fn ref_levels(t : Tm, lvl : Int32, depth : Int32, out : Array[Int32]) -> Unit {
  ignore(
    var_exists(t, depth, ix => {
      out.push(lvl - 1 - ix)
      false
    }),
  )
}

///|
/// Which variables of `cxt` do the terms `ts` (with the number of variables that
/// they are under) use, also in the types of those that they use?
fn context_uses(cxt : Cxt, ts : Array[(Tm, Int32)]) -> Array[Bool] {
  let uses = Array::make(cxt.lvl, false)
  let todo = ts.copy()
  while todo.pop() is Some((t, lvl)) {
    let used : Array[Int32] = []
    ref_levels(t, lvl, 0, used)
    for l in used {
      if l < cxt.lvl && !uses[l] {
        uses[l] = true
        todo.push((zonk(l, quote(l, cxt.types[l])), l))
      }
    }
  }
  uses
}

///|
/// A recursive local function `name`: elaborate it with itself in scope,
/// lift it, and continue with `rest` where `name` is the lifted function
/// applied to the variables of the context that it uses.
fn elab_local_rec(
  cxt : Cxt,
  p : Pos,
  name : String,
  lam : @parser.Expr,
) -> (Tm, Val, Tm) raise ElabError {
  let c = cxt.at(p)
  let (impls, ps, ret) = match lam {
    ELam(_, i, ps, r, _) => (i, ps, r)
    _ => c.fail("expected a function")
  }
  let (fty_tm, fty) = infer_lam_type(c, impls, ps, ret)
  // the function, with itself as the last variable of its context
  let c2 = c.bind(name, fty)
  let t = check(c2, lam, fty)
  solve_pending(false)
  let t = zonk(c2.lvl, t)
  let n = cxt.lvl
  let gty = zonk(n, quote(n, fty))
  let uses = context_uses(cxt, [(t, c2.lvl), (gty, n)])
  for l in 0..<n {
    if uses[l] && cxt.muts[l] {
      c.fail(
        "the recursive local function " +
        name +
        " cannot use the mutable variable " +
        cxt.names[l],
      )
    }
  }
  // (all, if something is not known yet)
  let uses = if has_metas(t) || has_metas(gty) {
    uses.map(_ => true)
  } else {
    uses
  }
  lifted_count.val = lifted_count.val + 1
  let owner = current_declaration()
  let g = owner + "$" + name + "$" + lifted_count.val.to_string()
  // what it uses of the context as parameters: g(ctx) is the function
  let ctx : Array[(Tm, Icit)] = []
  for l in 0..<n {
    if uses[l] {
      ctx.push((Var(n - 1 - l), Expl))
    }
  }
  let call = apps(Global(g), ctx)
  let mut gty = gty
  // `go` is replaced by `g(ctx)` (a `let` would evaluate it, forever)
  let mut gbody = tm_subst(t, 0, (ix, k) => {
    if ix == 0 {
      shift_tm(call, k, 0)
    } else {
      Var(ix - 1 + k)
    }
  })
  let mut first = ctx.length()
  for k = n - 1; k >= 0; k = k - 1 {
    if uses[k] {
      first = first - 1
      gty = Pi(cxt.names[k], Expl, first == 0, quote(k, cxt.types[k]), gty)
      gbody = Lam(cxt.names[k], Expl, first == 0, gbody)
    } else {
      gty = tm_subst(gty, 0, (ix, d) => Var(ix - 1 + d))
      gbody = tm_subst(gbody, 0, (ix, d) => Var(ix - 1 + d))
    }
  }
  ignore(fty_tm)
  // its splices are those of the stage it is defined at (staging.mbt)
  if cxt.stage != 0 {
    lifted_stages.set(g, cxt.stage)
  }
  lifted.push((owner, g, gty, gbody, ctx.length()))
  lifted_fns.set(g, ctx.length())
  (call, fty, Global(g))
}

///|
/// Register the functions lifted from the declaration that is checked (it may
/// have interrupted another one), now that its metas are solved.
fn register_lifted(cxt : Cxt) -> Unit raise ElabError {
  let owner = current_declaration()
  let mine = lifted.filter(x => x.0 == owner)
  if mine.length() == 0 {
    return
  }
  let others = lifted.filter(x => x.0 != owner)
  lifted.clear()
  for x in others {
    lifted.push(x)
  }
  for x in mine {
    let (_, g, ty, body, n) = x
    let ty = zonk(0, ty)
    let body = zonk(0, body)
    if has_metas(ty) || has_metas(body) {
      cxt.fail("cannot infer the types of the local function " + g)
    }
    register(g, ty, GFunc(None, false, n))
    set_body(g, body, n)
    check_own_termination(g)
    made_for(g, owner)
  }
}

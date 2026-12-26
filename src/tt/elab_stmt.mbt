///|
/// Blocks, statements and `monad` blocks.
fn unit_ty() -> Val {
  VData("Unit", [])
}

///|
fn check_block(
  cxt : Cxt,
  stmts : Array[@parser.Stmt],
  goal : Val?,
) -> (Tm, Val) raise ElabError {
  if stmts.length() == 0 {
    match goal {
      Some(g) => cxt.unify(g, unit_ty())
      None => ()
    }
    return (Lit(LUnit), unit_ty())
  }
  let s = stmts[0]
  let rest = stmts[1:].to_owned()
  let last = rest.length() == 0
  match with_loop_values(s) {
    SExpr(p, e) =>
      if last {
        let c = cxt.at(p)
        match goal {
          Some(g) => (check(c, e, g), g)
          None => infer_ins(c, e)
        }
      } else {
        let (t, _) = infer_ins(cxt.at(p), e)
        let (r, rty) = check_block(cxt, rest, goal)
        (Seq(t, r), rty)
      }
    SLet(p, pat, ty, e) => {
      let c = cxt.at(p)
      match pat {
        PVar(_, x) => check_let(c, x, ty, e, rest, goal)
        PWild(_) => check_let(c, "_", ty, e, rest, goal)
        _ => {
          let scr : @parser.Expr = match ty {
            Some(ty) => EAnn(p, e, ty)
            None => e
          }
          let m : @parser.Expr = EMatch(p, scr, None, [
            { pos: p, pat, cond: None, rhs: Some(EBlock(p, rest)), },
          ])
          match goal {
            Some(g) => (check(c, m, g), g)
            None => infer(c, m)
          }
        }
      }
    }
    SLetMut(p, x, ty, e) => {
      let c = cxt.at(p)
      let (t, a) = match ty {
        Some(ty) => {
          let a = c.eval(check_type(c, ty))
          (check(c, e, a), a)
        }
        None => infer_ins(c, e)
      }
      let c2 = cxt.bind_mut(x, a)
      let (r, rty) = check_block(c2, rest, goal)
      let rty = if goal is None { c.leave(c2, rty) } else { rty }
      (LetMut(x, cxt.quote(a), t, r), rty)
    }
    SLetBind(p, _, _) =>
      cxt.at(p).fail("`let x <- e` can only be used inside a monad block")
    SFn(p, d) => {
      let body = match d.body {
        BodyExpr(b) => b
        BodyExtern(_) => cxt.at(p).fail("local functions cannot be external")
      }
      // the effect of a local function is part of its result type
      let ret = match d.raises {
        Some(eff) => Some(@parser.EEff(p, d.ret.unwrap_or(EHole(p)), eff))
        None => d.ret
      }
      let lam : @parser.Expr = ELam(
        p,
        d.impl_params,
        d.params.unwrap_or([]),
        ret,
        body,
      )
      if !mentions(body, d.name) {
        return check_block(
          cxt,
          [SLet(p, PVar(p, d.name), None, lam), ..rest],
          goal,
        )
      }
      // a recursive local function (see localfn.mbt)
      let (call, fty, _) = elab_local_rec(cxt, p, d.name, lam)
      let c2 = cxt.define_local(d.name, fty, cxt.eval(call))
      let (r, rty) = check_block(c2, rest, goal)
      (Let(d.name, cxt.quote(fty), call, r), rty)
    }
    SAssign(p, lhs, op, rhs) if op != "=" &&
      assign_parts(p, lhs) is ([_, ..] as lets, lhs) => {
      let (t, _) = check_block(
        cxt,
        [..lets, SAssign(p, lhs, op, rhs)],
        Some(unit_ty()),
      )
      let (r, rty) = check_block(cxt, rest, goal)
      (Seq(t, r), rty)
    }
    SAssign(p, lhs, op, rhs) => {
      let c = cxt.at(p)
      let rhs : @parser.Expr = if op == "=" {
        rhs
      } else {
        EBin(p, op.unsafe_substring(start=0, end=1), lhs, rhs)
      }
      let t = match lhs {
        EVar(_, x) =>
          match cxt.lookup(x) {
            Some(l) if cxt.muts[l] => {
              check_stage(c, x, l)
              note_run_effect(c, Assigns(l))
              check_effect_stays(c, l, cxt.types[l])
              Assign(cxt.lvl - 1 - l, check(c, rhs, cxt.types[l]))
            }
            _ => c.fail(x + " is not a mutable variable")
          }
        EApp(_, arr, Some([i]), None) =>
          infer_ins(c, EMethod(p, arr, "op_set", None, [i, rhs])).0
        // `p.x = v`: a mutable field, written in its box
        EField(fp, e, f) => {
          let (te, tye) = infer_ins(c, e)
          let (tb, tyb) = elab_field(c, te, tye, f, at=fp, raw=true)
          match head_name(tye) {
            Some(d) if mut_fields.contains(d + "::" + f) => ()
            _ => c.fail("the field " + f + " is not mutable")
          }
          elab_method(c, tb, tyb, "op_set", None, [
            AV(Lit(LInt(0)), VData("Int", [])),
            AE(rhs),
          ]).0
        }
        _ => c.fail("invalid assignment target")
      }
      let (r, rty) = check_block(cxt, rest, goal)
      (Seq(t, r), rty)
    }
    // `while x is Some(y) { .. }`: the test is the first statement
    SWhile(p, cond, body) if has_is(cond) => {
      let body2 = cond_expr(cond, body, EBreak(p, None, None))
      check_block(cxt, [SWhile(p, ELit(p, LBool(true)), body2), ..rest], goal)
    }
    // loops with labels, `break` values or `nobreak` (see loops.mbt)
    SLoopX(p, label, lp, nb) =>
      check_block(cxt, [SExpr(p, rewrite_loop(p, label, lp, nb)), ..rest], goal)
    // `defer e; rest`
    SDefer(p, e) => {
      let (items, tail) = row_flat(cxt.eff_row)
      let mut row = if tail is VRigid(_, _) { row_nil() } else { tail }
      for it in items.rev() {
        if item_effect(it) != Some("%Exn") {
          row = row_cons(it, row)
        }
      }
      let raised : Array[Val] = []
      let c = {
        ..cxt.at(p),
        can_raise: true,
        raised: Some(raised),
        eff_row: row,
      }
      let td = check(c, e, unit_ty())
      if !raised.is_empty() {
        c.fail(
          "the expression of `defer` cannot raise errors\nhint: catch them with `try` in it",
        )
      }
      let (r, rty) = check_block(cxt, rest, goal)
      (Defer(td, r), rty)
    }
    // `guard c else { e }; rest` is `if c { rest } else { e }`
    SGuard(p, cond, el) => {
      let el = el.unwrap_or(
        EApp(
          p,
          EVar(p, prelude_fn("abort")),
          None,
          Some([ELit(p, LStr("guard failed"))]),
        ),
      )
      check_block(
        cxt,
        [SExpr(p, EIf(p, cond, EBlock(p, rest), Some(el)))],
        goal,
      )
    }
    SWhile(p, cond, body) => {
      let c = cxt.at(p)
      let tc = check(c, cond, bool_ty())
      let tb = check_loop_body(c, body)
      let (r, rty) = check_block(cxt, rest, goal)
      (Seq(While(tc, tb, Lit(LUnit)), r), rty)
    }
    SFor(p, inits, cond, updates, body) => {
      let mut c = cxt.at(p)
      let lets : Array[(String, Tm, Tm)] = []
      // (as in MoonBit, an initial value does not see the loop variables, and
      // the updates see their old values)
      for k, init in inits {
        let (t, a) = infer_ins(cxt.at(p), init.1)
        lets.push((init.0, shift_tm(cxt.quote(a), k, 0), shift_tm(t, k, 0)))
        c = c.bind_mut(init.0, a)
      }
      // as in MoonBit, the body sees an immutable copy of each loop variable
      // (closures keep the value of their iteration)
      let mut cb = c
      for k = 0; k < lets.length(); k = k + 1 {
        cb = cb.bind(lets[k].0, c.types[c.lvl - lets.length() + k])
      }
      // `t`, under the variables and their copies, under the variables only
      let with_copies = (t : Tm) => {
        let mut t = t
        for k = lets.length() - 1; k >= 0; k = k - 1 {
          // under the variables and the copies 0 .. k-1: variable `k` is n-1
          let (x, a, _) = lets[k]
          t = Let(x, tm_shift(a, lets.length(), 0), Var(lets.length() - 1), t)
        }
        t
      }
      let tc = match cond {
        // (its functions keep the values too)
        Some(e) if mentions(e, any_function) =>
          with_copies(check(cb, e, bool_ty()))
        Some(e) => check(c, e, bool_ty())
        None => Lit(LBool(true))
      }
      let tb = with_copies(check_loop_body(cb, body))
      let step = if updates_see_old_values(updates) {
        with_copies(loop_step(c, cb, updates))
      } else {
        loop_step(c, c, updates)
      }
      let mut loop_tm = While(tc, tb, step)
      for k = lets.length() - 1; k >= 0; k = k - 1 {
        let (x, a, t) = lets[k]
        loop_tm = LetMut(x, a, t, loop_tm)
      }
      let (r, rty) = check_block(cxt, rest, goal)
      (Seq(loop_tm, r), rty)
    }
    // `for k, v in m` on a map: its pairs
    SForIn(p, [k, v], e, body) if infer_ins(cxt.at(p), e).1
      is VData("Map" | "HashMap", _) => {
      let pair = fresh_name_gen("__kv")
      let body2 : @parser.Expr = EBlock(p, [
        SLet(p, PTuple(p, [PVar(p, k), PVar(p, v)]), None, EVar(p, pair)),
        SExpr(p, body),
      ])
      check_block(
        cxt,
        [SForIn(p, [pair], EMethod(p, e, "to_array", None, []), body2), ..rest],
        goal,
      )
    }
    SForIn(p, xs, e, body) => {
      let x = xs[xs.length() - 1]
      let i = fresh_name_gen("__i")
      let ev : @parser.Expr = EVar(p, i)
      let one : @parser.Expr = ELit(p, LInt(1))
      let step : Array[(String, @parser.Expr)] = [
        (i, @parser.EBin(p, "+", ev, one)),
      ]
      let loop_stmts : Array[@parser.Stmt] = match e {
        ERange(_, a, b, incl) => {
          // the bounds are computed once
          if !is_constant(cxt, b) {
            let c = cxt.at(p)
            let (lo, hi) = (fresh_name_gen("__lo"), fresh_name_gen("__hi"))
            let (ta, ty) = infer_ins(c, a)
            let c1 = c.bind(lo, ty)
            let tb = check(c1, b, ty)
            let range : @parser.Expr = ERange(p, EVar(p, lo), EVar(p, hi), incl)
            let (t, _) = check_block(
              c1.bind(hi, ty),
              [SForIn(p, xs, range, body)],
              Some(unit_ty()),
            )
            let t = Let(lo, c.quote(ty), ta, Let(hi, c1.quote(ty), tb, t))
            let (r, rty) = check_block(cxt, rest, goal)
            return (Seq(t, r), rty)
          }
          let cond : @parser.Expr = EBin(
            p,
            if incl {
              "<="
            } else {
              "<"
            },
            ev,
            b,
          )
          if xs.length() > 1 {
            cxt.at(p).fail("a range has one loop variable")
          }
          let body2 : @parser.Expr = EBlock(p, [
            SLet(p, PVar(p, x), None, ev),
            SExpr(p, body),
          ])
          [SFor(p, [(i, a)], Some(cond), step, body2)]
        }
        _ => {
          // `xs` has a name first, and its type is known
          guard e is EVar(_, arr) && arr.has_prefix("%xs") else {
            let arr = fresh_name_gen("%xs")
            let (t, _) = check_block(
              cxt,
              [
                SLet(p, PVar(p, arr), None, e),
                SLet(
                  p,
                  PVar(p, arr + "%length"),
                  None,
                  EMethod(p, EVar(p, arr), "length", None, []),
                ),
                SForIn(p, xs, EVar(p, arr), body),
              ],
              Some(unit_ty()),
            )
            let (r, rty) = check_block(cxt, rest, goal)
            return (Seq(t, r), rty)
          }
          let av = e
          let is_string = cxt.lookup(arr) is Some(l) &&
            force(cxt.types[l]) is VData("String", _)
          // a character of a string may take two units: the index passes both
          let step : Array[(String, @parser.Expr)] = if is_string {
            [(i, EApp(p, EVar(p, "String::next"), None, Some([av, ev])))]
          } else {
            step
          }
          // the elements that the body adds are not visited
          let cond : @parser.Expr = EBin(p, "<", ev, EVar(p, arr + "%length"))
          // `for i, x in xs`: the index and the element
          let body2 : @parser.Expr = EBlock(
            p,
            [
              ..xs[0:xs.length() - 1]
              .to_owned()
              .map(i0 => @parser.SLet(p, PVar(p, i0), None, ev)),
              SLet(p, PVar(p, x), None, EApp(p, av, Some([ev]), None)),
              SExpr(p, body),
            ],
          )
          [SFor(p, [(i, ELit(p, LInt(0)))], Some(cond), step, body2)]
        }
      }
      let (t, _) = check_block(cxt, loop_stmts, Some(unit_ty()))
      let (r, rty) = check_block(cxt, rest, goal)
      (Seq(t, r), rty)
    }
  }
}

///|
/// Can `e` be written twice: does computing it again do nothing else, and
/// give the same value?
fn can_repeat(e : @parser.Expr) -> Bool {
  match e {
    EVar(_, _) | ELit(_, _) => true
    EField(_, a, _) => can_repeat(a)
    EBin(_, _, a, b) => can_repeat(a) && can_repeat(b)
    _ => false
  }
}

///|
/// `lhs += e`: the parts of `lhs` that are computed once, before (`xs()[f()]
/// += e` calls `xs` and `f` once), and what is left of it.
fn assign_parts(
  p : Pos,
  lhs : @parser.Expr,
) -> (Array[@parser.Stmt], @parser.Expr) {
  let lets : Array[@parser.Stmt] = []
  let part = (e : @parser.Expr) => {
    if can_repeat(e) {
      e
    } else {
      let x = fresh_name_gen("%part")
      lets.push(SLet(p, PVar(p, x), None, e))
      @parser.EVar(p, x)
    }
  }
  let lhs = match lhs {
    EApp(q, arr, Some([i]), None) =>
      @parser.EApp(q, part(arr), Some([part(i)]), None)
    EField(q, e, f) => EField(q, part(e), f)
    _ => lhs
  }
  (lets, lhs)
}

// ---------------------------------------------------------------------------
// monad blocks

///|
fn monad_bind(p : Pos, m : @parser.Expr, f : @parser.Expr) -> @parser.Expr {
  EApp(p, EVar(p, "Monad::bind"), None, Some([m, f]))
}

///|
fn pat_lam(p : Pos, pat : @parser.Pat, body : @parser.Expr) -> @parser.Expr {
  match pat {
    PVar(q, x) =>
      ELam(
        p,
        [],
        [{ pos: q, name: x, ty: None, kind: Positional, }],
        None,
        body,
      )
    PWild(q) =>
      ELam(
        p,
        [],
        [{ pos: q, name: "_", ty: None, kind: Positional, }],
        None,
        body,
      )
    _ => {
      let x = fresh_name_gen("__p")
      ELam(
        p,
        [],
        [{ pos: p, name: x, ty: None, kind: Positional, }],
        None,
        EMatch(p, EVar(p, x), None, [
          { pos: p, pat, cond: None, rhs: Some(body), },
        ]),
      )
    }
  }
}

///|
/// Replace nested `<- m` by fresh variables, collecting the lifted actions.
fn lift_binds(
  e : @parser.Expr,
  out : Array[(String, @parser.Expr)],
) -> @parser.Expr {
  let go = x => lift_binds(x, out)
  match e {
    EBind(p, m) => {
      let m2 = lift_binds(m, out)
      let x = fresh_name_gen("__m")
      out.push((x, m2))
      EVar(p, x)
    }
    EApp(p, f, i, x) => {
      let f2 = go(f)
      let i2 = i.map(xs => xs.map(go))
      EApp(p, f2, i2, x.map(xs => xs.map(go)))
    }
    EMethod(p, x, m, i, args) => {
      let x2 = go(x)
      EMethod(p, x2, m, i, args.map(go))
    }
    EBin(p, op, a, b) => {
      let a2 = go(a)
      EBin(p, op, a2, go(b))
    }
    EUn(p, op, a) => EUn(p, op, go(a))
    ETuple(p, es) => ETuple(p, es.map(go))
    EArray(p, es) => EArray(p, es.map(go))
    ESys(p, cs) => ESys(p, cs.map(c => (go(c.0), go(c.1))))
    EStruct(p, fs) => EStruct(p, fs.map(f => (f.0, go(f.1))))
    EAnn(p, x, t) => EAnn(p, go(x), t)
    EField(p, x, f) => EField(p, go(x), f)
    EIf(p, c, t, el) => EIf(p, go(c), t, el)
    EMatch(p, s, r, arms) => EMatch(p, go(s), r, arms)
    EInterp(p, parts) =>
      EInterp(
        p,
        parts.map(q => {
          match q {
            IExpr(x) => IExpr(go(x))
            other => other
          }
        }),
      )
    _ => e
  }
}

///|
fn desugar_monad(b : @parser.Expr) -> @parser.Expr {
  match b {
    EBlock(_, stmts) => desugar_stmts(stmts)
    _ => desugar_stmts([SExpr(b.pos(), b)])
  }
}

///|
fn desugar_stmts(stmts : Array[@parser.Stmt]) -> @parser.Expr {
  if stmts.length() == 0 {
    return ELit({ line: 0, col: 0, }, LUnit)
  }
  let rest = stmts[1:].to_owned()
  let last = rest.length() == 0
  let binds : Array[(String, @parser.Expr)] = []
  let s : @parser.Stmt = match stmts[0] {
    SExpr(p, e) => SExpr(p, lift_binds(e, binds))
    SLet(p, pat, ty, e) => SLet(p, pat, ty, lift_binds(e, binds))
    SLetBind(p, pat, e) => SLetBind(p, pat, lift_binds(e, binds))
    SAssign(p, l, op, e) => SAssign(p, l, op, lift_binds(e, binds))
    other => other
  }
  let mut inner : @parser.Expr = match s {
    SLetBind(p, pat, m) =>
      monad_bind(p, m, pat_lam(p, pat, desugar_stmts(rest)))
    SExpr(_, e) if last => e
    SExpr(p, e) => monad_bind(p, e, pat_lam(p, PWild(p), desugar_stmts(rest)))
    other => {
      let p = match other {
        SLet(p, _, _, _)
        | SLetMut(p, _, _, _)
        | SFn(p, _)
        | SAssign(p, _, _, _) => p
        SWhile(p, _, _)
        | SFor(p, _, _, _, _)
        | SForIn(p, _, _, _)
        | SLoopX(p, _, _, _) => p
        SExpr(p, _) | SLetBind(p, _, _) | SGuard(p, _, _) | SDefer(p, _) => p
      }
      EBlock(p, [other, SExpr(p, desugar_stmts(rest))])
    }
  }
  for k = binds.length() - 1; k >= 0; k = k - 1 {
    let (x, m) = binds[k]
    let p = m.pos()
    inner = monad_bind(p, m, pat_lam(p, PVar(p, x), inner))
  }
  inner
}

///|
/// The body of a loop (`break` and `continue` do not leave more than it).
fn check_loop_body(cxt : Cxt, body : @parser.Expr) -> Tm raise ElabError {
  let before = run_effects.length()
  let t = check({ ..cxt, in_loop: true, }, body, unit_ty())
  forget_effects(before, e => e is Breaks)
  t
}

///|
/// `let x : ty = e`, and the statements after it.
fn check_let(
  c : Cxt,
  x : String,
  ty : @parser.Expr?,
  e : @parser.Expr,
  rest : Array[@parser.Stmt],
  goal : Val?,
) -> (Tm, Val) raise ElabError {
  let effects = run_effects.length()
  let lambdas = lambda_effects.length()
  let (t, a) = match ty {
    Some(ty) => {
      let at = check_type(c, ty)
      let a = c.eval(at)
      let t = check(c, e, a)
      // (the proof is of what is written, whether or not it is used: `k_let`)
      (if is_prop_head(at) { k_mark("%ann", at, t) } else { t }, a)
    }
    None => infer_ins(c, e)
  }
  check_pure_proof(c, a, effects)
  let c0 = c
  let parts : Array[(Tm, Tm, Val)] = []
  let (c, t) = if checks.val.purity { name_parts(c, t, parts) } else { (c, t) }
  let value = c.eval(t)
  let unknown = c0.lvl.until(c.lvl).any(l => c.loose.contains(l)) ||
    only_known_running(c, t, value)
  let c2 = c.define_term(x, a, t, value)
  let c2 = if holds_closure(a) && acts_silently(c, effects, lambdas) {
    { ..c2, acting: push1(c.acting, c.lvl), }
  } else {
    c2
  }
  let (r, rty) = check_block(c2, rest, goal)
  let rty = if goal is Some(_) || !c2.bound[c.lvl] {
    rty
  } else if unknown {
    c0.leave(c2, rty)
  } else {
    eval([..c0.env, ..parts.map(p => p.2), value], c2.quote(rty))
  }
  let mut out = Let(x, c.quote(a), t, r)
  for k = parts.length() - 1; k >= 0; k = k - 1 {
    out = Let("%part" + k.to_string(), parts[k].0, parts[k].1, out)
  }
  (out, rty)
}

///|
/// Is the value `v` of `t` only known when the program runs?
fn only_known_running(c : Cxt, t : Tm, v : Val) -> Bool {
  runs_unknown(c, t) || only_runs(v) || raises(v)
}

///|
/// `let x : ty = t`, where `t` has the value `v`.
fn Cxt::define_term(self : Cxt, x : String, ty : Val, t : Tm, v : Val) -> Cxt {
  if only_known_running(self, t, v) {
    self.bind_loose(x, ty)
  } else {
    self.define_value(x, ty, v)
  }
}

///|
/// The value `t` of a variable, where the calls of functions that are not known
/// in the arguments of constructors have names: `let k = S(f(1))` is
/// `let j = f(1); let k = S(j)`. An implicit argument may be a part of `k`, and
/// is then `j`: `f(1)` would call `f` again (implicit_effects.mbt). The `let`s,
/// with their types and values, go to `parts`.
fn name_parts(c : Cxt, t : Tm, parts : Array[(Tm, Tm, Val)]) -> (Cxt, Tm) {
  let con = (t : Tm) => {
    match flatten_app(t).0 {
      Global(n) if con_info(n) is Some(_) => Some(n)
      _ => None
    }
  }
  guard con(t) is Some(n) && repeats(t, [t]) else { return (c, t) }
  let mut inner = c
  letrec go = (t : Tm, n : String) => {
    let (h, args) = flatten_app(t)
    let mut ty = globals[n].vty
    let mut out = h
    for a in args {
      let at = inner.lvl
      let dom = match force(ty) {
        VPi(_, _, _, dom, _) => Some(dom)
        // (a point of a path)
        _ => None
      }
      let x = match (con(a.0), dom) {
        _ if a.1 != Expl || is_value_tm(c, a.0) =>
          shift_tm(a.0, inner.lvl - c.lvl, 0)
        (Some(m), _) => go(a.0, m)
        // (every one, so that they run in this order)
        (None, Some(dom)) => {
          let x = shift_tm(a.0, inner.lvl - c.lvl, 0)
          let v = inner.eval(x)
          let name = "%part" + parts.length().to_string()
          parts.push((inner.quote(dom), x, v))
          inner = inner.define_term(name, dom, x, v)
          Var(0)
        }
        (None, None) => shift_tm(a.0, inner.lvl - c.lvl, 0)
      }
      // (the arguments before are under the variables of this one)
      out = App(shift_tm(out, inner.lvl - at, 0), x, a.1)
      if force(ty) is VPi(_, _, _, _, cl) {
        ty = inst(cl, inner.eval(x))
      }
    }
    out
  }
  let t = go(t, n)
  (inner, t)
}

///|
/// Is `e` a literal or a variable that is not assigned?
fn is_constant(cxt : Cxt, e : @parser.Expr) -> Bool {
  match e {
    ELit(_, _) => true
    EVar(_, x) => cxt.lookup(x) is Some(l) && !cxt.muts[l]
    _ => false
  }
}

///|
/// The updates of a `for` loop, whose variables are in `c`. They see the
/// variables of `cu`: these, or copies of them.
fn loop_step(
  c : Cxt,
  cu : Cxt,
  updates : Array[(String, @parser.Expr)],
) -> Tm raise ElabError {
  let news = updates.map(u => {
    match c.lookup(u.0) {
      Some(l) => (l, check(cu, u.1, c.types[l]))
      None => c.fail("unknown loop variable " + u.0)
    }
  })
  let mut step = Lit(LUnit)
  for u in news.rev() {
    step = Seq(Assign(cu.lvl - 1 - u.0, u.1), step)
  }
  step
}

///|
/// Do the updates need copies of the variables, with the values before all of
/// them? One may use a variable that one before it assigns, and a function
/// keeps the values.
fn updates_see_old_values(updates : Array[(String, @parser.Expr)]) -> Bool {
  updates
  .mapi((k, u) => {
    updates[:k].iter().any(v => mentions(u.1, v.0)) ||
    (mentions(u.1, any_function) && updates.iter().any(v => mentions(u.1, v.0)))
  })
  .contains(true)
}

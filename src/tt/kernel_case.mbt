///|
/// Eliminators (cubical_match.mbt) in the terms that the kernel checks. The
/// elaborator leaves the matches of a definition as they were written, but a
/// type that it computed, which can be an implicit argument, has eliminators.

///|
/// The value of the pattern `p`, of type `ty`, whose variables are bound in
/// `cxt`. `v`: the index that it matches.
fn k_index_pat(
  cxt : Ref[Cxt],
  p : IdxPat,
  ty : Val,
  v : Val,
) -> (Val, IdxPat) raise ElabError {
  let c = cxt.val
  match (p, force(ty)) {
    (IVar, _) => {
      cxt.val = c.bind("n", ty)
      (v_var(c.lvl), IVar)
    }
    (ILit(l), _) => {
      ignore(k_check(c, Lit(l), ty))
      (VLit(l), p)
    }
    // (the same for all elements that the eliminator looks at)
    (IAny, _) => {
      ignore(k_check(c, c.quote(v), ty))
      (v, IAny)
    }
    (ICon(n, ps), VData(d, sp)) if data_info(d) is Some(di) &&
      di.cons.iter().find_first(m => same_con(m, n)) is Some(n) &&
      con_info(n) is Some(ci) &&
      ps.length() == ci.nargs &&
      force(v) is VCon(m, vs) &&
      same_con(m, n) => {
      let args = vals(sp[0:ci.nparams])
      let mut cty = globals[n].vty
      let qs : Array[IdxPat] = []
      for k in 0..<(ci.nparams + ci.nargs) {
        guard force(cty) is VPi(_, _, _, a, cl) else {
          c.fail("internal error: the constructor " + n)
        }
        if k >= ci.nparams {
          let (w, q) = k_index_pat(cxt, ps[k - ci.nparams], a, vs[k].0)
          args.push(w)
          qs.push(q)
        }
        cty = inst(cl, args[k])
      }
      (con_v(n, args), ICon(n, qs))
    }
    _ => c.fail("cannot match the index " + c.show(v))
  }
}

///|
/// `t` under `n` lambdas, if it is one with these.
fn k_under(c : Cxt, t : Tm, n : Int32) -> Tm raise ElabError {
  let mut t = t
  for _ in 0..<n {
    guard t is Lam(_, _, _, b) else {
      c.fail("internal error: a branch of an eliminator")
    }
    t = b
  }
  t
}

///|
/// The eliminator `n` applied to `args`.
fn k_case(
  c : Cxt,
  n : String,
  args : Array[(Tm, Icit)],
) -> (Tm, Val) raise ElabError {
  guard case_infos.get(n) is Some(ci) && args.length() >= ci.arity else {
    c.fail("internal error: an eliminator without its arguments")
  }
  let first = 1 + ci.ndeps
  let xpos = first + ci.cons.length() + ci.nvars
  let ((x, xty), run) = k_running(() => k_infer(c, args[xpos].0))
  let xv = k_value(c, x, xty, run)
  guard force(strip_raises(xty)) is VData(d, sp) &&
    k_base(d) == k_base(ci.data) &&
    data_info(d) is Some(di) &&
    sp.length() == di.nparams + di.nindices &&
    ci.idx.length() == di.nindices else {
    c.fail("cannot match on a value of type " + c.show(xty))
  }
  // under the variables of the indices, the element and those whose types
  // depend on them
  let np = di.nparams
  let cur : Ref[Cxt] = Ref(c)
  let mut dty = globals[d].vty
  let tsp : Spine = []
  let idx : Array[IdxPat] = []
  for k in 0..<sp.length() {
    guard force(dty) is VPi(_, i, _, dom, cl) else {
      c.fail("internal error: the datatype " + d)
    }
    let v = if k < np {
      sp[k].0
    } else {
      let (v, p) = k_index_pat(cur, ci.idx[k - np], dom, sp[k].0)
      idx.push(p)
      v
    }
    tsp.push((v, i))
    dty = inst(cl, v)
  }
  let ys : Array[Val] = []
  guard cur.val.lvl == c.lvl + ci.nvars &&
    (0).until(di.nindices).all(k => match_index(idx[k], sp[np + k].0, ys)) else {
    c.fail("internal error: the indices of an eliminator")
  }
  let xl = cur.val.lvl
  cur.val = cur.val.bind("x", VData(d, tsp))
  let deps : Array[Tm] = []
  for k in 0..<ci.ndeps {
    let z = k_sort(cur.val, k_under(c, args[1 + k].0, ci.nvars + 1 + k)).0
    deps.push(z)
    cur.val = cur.val.bind("z", cur.val.eval(z))
  }
  let inner = cur.val
  let group = inner.lvl - c.lvl
  let (motive, sort) = k_sort(inner, k_under(c, args[0].0, group))
  let goal = inner.eval(motive)
  k_no_pre(
    c, sort, "a match on a higher inductive type or on a type with indices",
  )
  // the branches
  let cons : Array[String] = []
  let branches : Array[Tm] = []
  let whole : Ref[Tm] = Ref(U(LAny))
  for con in di.cons {
    let (c1, cv, ret) = bind_con_args(inner, con, vals(sp[0:np]), [])
    let eqs = [(v_var(xl), cv)]
    if ret is VData(_, rsp) {
      for k in np..<sp.length() {
        eqs.push((tsp[k].0, rsp[k].0))
      }
    }
    match c1.refine(eqs) {
      RConflict => continue
      RStuck(msg) =>
        c.fail(
          "cannot decide whether " + short_name(con) + " matches (" + msg + ")",
        )
      ROk(c2) => {
        guard ci.cons.search_by(m => same_con(m, con)) is Some(k) else {
          c.fail("internal error: an eliminator without " + con)
        }
        check_prop_pats(c, [CPCon(con, [])], goal)
        let own = c1.lvl - inner.lvl
        let body = k_check(
          c2,
          k_under(c, args[first + k].0, group + own),
          c2.subst(goal),
        )
        cons.push(con)
        branches.push(k_lams(c1, c.lvl, body))
        if path_con(con) is Some(pc) {
          k_case_boundary(inner, c2, cv, pc, body, whole)
        }
      }
    }
  }
  let info : CaseInfo = {
    data: d,
    cons,
    idx,
    nvars: ci.nvars,
    ndeps: ci.ndeps,
    const_motive: !tm_uses(motive, inner.lvl, l => l >= c.lvl),
    arity: 1 + ci.ndeps + cons.length() + group,
  }
  let key = case_prim(info)
  let fixed = [
    k_lams(inner, c.lvl, motive),
    ..deps.mapi((k, z) => k_lams_at(inner.names, c.lvl, xl + 1 + k, z)),
    ..branches,
  ]
  whole.val = apps(
    Global(key),
    case_args(
      info,
      [
        ..fixed.map(t => shift_tm(t, group, 0)),
        ..Array::makei(group, k => Var(group - 1 - k)),
      ],
    ),
  )
  // the element, and what depends on it
  let env = [..c.env, ..ys, xv]
  let zs : Array[Tm] = []
  for k in 0..<ci.ndeps {
    let z = k_check(c, args[xpos + 1 + k].0, eval(env, deps[k]))
    zs.push(z)
    env.push(c.eval(z))
  }
  let t = apps(
    Global(key),
    case_args(info, [..fixed, ..ys.map(y => c.quote(y)), x, ..zs]),
  )
  k_apply(c, t, eval(env, motive), args[ci.arity:].to_owned())
}

///|
/// The branch `body` of the path constructor `pc`, with the value `cv` in
/// `c`, is the eliminator `whole` on the boundary (`check_leaf`).
fn k_case_boundary(
  inner : Cxt,
  c : Cxt,
  cv : Val,
  pc : PathCon,
  body : Tm,
  whole : Ref[Tm],
) -> Unit {
  later_checks.push(() => {
    let env = match cv {
      VCon(_, sp) => sp.map(a => c.subst(a.0))
      _ => []
    }
    for f in pc.faces {
      on_faces(c, eval(env, f.0), c3 => {
        let actual = eval(c3.env, body)
        let wanted = eval(c3.env[0:inner.lvl].to_owned(), whole.val)
        if !c3.try_unify(wanted, actual) {
          c.fail(
            "a branch does not agree with its boundary:\n  expected: " +
            c3.show(wanted) +
            "\n  actual:   " +
            c3.show(actual),
          )
        }
      })
    }
  })
}

///|
/// `t`, a term in `c`, as a function of the variables from level `from` on.
fn k_lams(c : Cxt, from : Int32, t : Tm) -> Tm {
  k_lams_at(c.names, from, c.lvl, t)
}

///|
fn k_lams_at(names : Array[String], from : Int32, lvl : Int32, t : Tm) -> Tm {
  let mut t = t
  for l = lvl - 1; l >= from; l = l - 1 {
    t = Lam(names[l], Expl, true, t)
  }
  t
}

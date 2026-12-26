// ---------------------------------------------------------------------------
// Application

///|
priv enum Arg {
  AE(@parser.Expr)
  AV(Tm, Val)
  /// The default value of a tagged parameter, computed by a helper.
  ADefault(String)
}

///|
fn check_arg(cxt : Cxt, a : Arg, ty : Val) -> Tm raise ElabError {
  match a {
    AE(ETagged(p, x, _, _)) =>
      cxt.at(p).fail("this function has no labelled parameter " + x)
    ADefault(_) => cxt.fail("internal error: unexpected default argument")
    AE(e) => {
      let effects = run_effects.length()
      let t = check(cxt, e, ty)
      check_pure_proof(cxt, ty, effects)
      t
    }
    AV(t, aty) => {
      let (t, aty) = insert_until(cxt, t, aty, ty)
      cxt.unify(ty, aty)
      t
    }
  }
}

///|
/// Insert implicit arguments unless the expected type is itself implicit.
fn insert_until(
  cxt : Cxt,
  t : Tm,
  aty : Val,
  ty : Val,
) -> (Tm, Val) raise ElabError {
  match force(ty) {
    VPi(_, i, _, _, _) if i != Expl => (t, aty)
    _ => insert(cxt, t, aty)
  }
}

///|
/// The result of applying `ty` to its next `n` explicit arguments, if it
/// does not depend on them and is not a function (the end of the
/// application). Errors and effects of the call are not part of it.
fn result_without_args(ty : Val, n : Int32, lvl : Int32) -> Val? {
  let mut t = force(ty)
  for _ in 0..<n {
    match t {
      VPi(_, Expl, _, _, cl) if !tm_occurs(cl.body, 0) =>
        t = force(inst(cl, v_var(lvl)))
      _ => return None
    }
  }
  match t {
    VPi(_, _, _, _, _) => None
    VRaises(r, _) => Some(r)
    _ => Some(t)
  }
}

///|
/// If applying `ty` to its next `n` explicit arguments gives a path: its line
/// of types, if that does not depend on them.
fn path_line_without_args(ty : Val, n : Int32, lvl : Int32) -> Val? {
  let mut t = force(ty)
  for k in 0..<n {
    guard t is VPi(_, Expl, _, _, cl) else { return None }
    t = force(inst(cl, v_var(lvl + k)))
  }
  guard t is VData("%PathP", [(a, _), ..]) else { return None }
  let line = quote(lvl + n, a)
  for k in 0..<n {
    if tm_occurs(line, k) {
      return None
    }
  }
  Some(a)
}

///|
/// Number of explicit binders in the argument group at the head of `ty`.
fn group_size(ty : Val, lvl : Int32) -> Int32 {
  let mut n = 0
  let mut t = force(ty)
  let mut l = lvl
  while t is VPi(_, Expl, g, _, cl) {
    if n > 0 && g {
      break
    }
    n = n + 1
    t = force(inst(cl, v_var(l)))
    l = l + 1
  }
  n
}

///|
fn app_core(
  cxt : Cxt,
  head : Tm,
  head_ty : Val,
  skip_params : Int32,
  impl_args : Array[@parser.Expr]?,
  expl_args : Array[Arg]?,
  expected~ : Val? = None,
  order~ : Array[Int32] = [],
) -> (Tm, Val) raise ElabError {
  // (the arguments of a type are not computed, where the type is not)
  let cxt = if cxt.in_fun && head is Global(n) && is_type_con(n) {
    { ..cxt, in_fun: false, }
  } else {
    cxt
  }
  let mut t = head
  let mut ty = head_ty
  let impls = impl_args.unwrap_or([])
  let mut k = 0
  let mut skip = skip_params
  let impl_terms : Array[(Tm, Icit)] = []
  while force(ty) is VPi(_, i, _, a, cl) && i != Expl {
    let arg = if i == Inst {
      let m = cxt.fresh_meta()
      add_pending(cxt, m, a)
      m
    } else if skip > 0 {
      skip = skip - 1
      implicit_meta(cxt, t)
    } else if k < impls.length() {
      k = k + 1
      let effects = run_effects.length()
      let arg = check(cxt, impls[k - 1], a)
      if has_run_effects(cxt, effects) {
        cxt.fail(
          "an implicit argument has effects, but it may be erased from the program that runs\nhint: give the value a name with `let` first",
        )
      }
      check_implicit_value(cxt, t, arg)
      arg
    } else {
      let m = implicit_meta(cxt, t)
      note_row_arg(m, cl.body)
      m
    }
    note_prop_arg(cxt, arg, a)
    impl_terms.push((arg, i))
    t = App(t, arg, i)
    ty = inst(cl, cxt.eval(arg))
  }
  if k < impls.length() {
    cxt.fail("too many implicit arguments")
  }
  match expl_args {
    None => (t, ty)
    Some(args) => {
      // a path is a function of the interval
      if force(ty) is VData("%PathP", [(a, _), (x, _), (y, _)]) {
        guard args is [r, .. more] else {
          cxt.fail("a path is applied to an element of the interval")
        }
        let (t, ty) = path_app(cxt, t, a, x, y, check_arg(cxt, r, interval()))
        return if more.is_empty() {
          (t, ty)
        } else {
          app_core(cxt, t, ty, 0, None, Some(more.to_owned()), expected~)
        }
      }
      if force(ty) is VFlex(_, _) {
        let ms : Array[(String, Icit, Tm)] = []
        for j = 0; j < args.length(); j = j + 1 {
          ms.push(("x" + j.to_string(), Expl, cxt.fresh_meta()))
        }
        if args.length() == 0 {
          ms.push(("_", Expl, Global("Unit")))
        }
        let fty = pis(ms, cxt.fresh_meta())
        cxt.unify(cxt.eval(fty), ty)
      }
      let n = group_size(ty, cxt.lvl)
      if n == 0 {
        cxt.fail("not a function: " + cxt.show(ty))
      }
      let labels = match head {
        Global(name) => st.labels.get(name)
        _ => None
      }
      let args = match labels {
        Some(infos) if infos.length() == n => place_tagged(cxt, infos, args)
        _ => args
      }
      // `p(x, i)` for `p : (x : A) -> Path(..)`, and `s.h(x)` for a field `h`
      if cubical() && labels is None && args.length() > n {
        let (t, ty) = app_core(cxt, t, ty, 0, None, Some(args[:n].to_owned()))
        if force(ty) is VData("%PathP", _) ||
          (force(ty) is VPi(_, _, _, _, _) && is_field(head)) {
          return app_core(
            cxt,
            t,
            ty,
            0,
            None,
            Some(args[n:].to_owned()),
            expected~,
          )
        }
      }
      let args = if args.length() == 0 && n == 1 && labels is None {
        [AV(Lit(LUnit), VData("Unit", []))]
      } else {
        args
      }
      if args.length() != n {
        cxt.fail(
          "expected " +
          n.to_string() +
          " argument(s), got " +
          args.length().to_string(),
        )
      }
      // The expected type first, when the result does not depend on the
      // arguments: it may determine the implicit arguments that the types
      // of the arguments mention (`MkIsZ(Refl) : IsZ(Z)` gives `n = Z` before
      // `Refl : f(n) === Z` is checked). Only an attempt: on failure the
      // arguments are checked as before, and the mismatch reported after.
      // (not when the expected type is itself unknown: solving it now would
      // guess)
      match expected {
        Some(e) if !(force(e) is VFlex(_, _)) =>
          match result_without_args(ty, n, cxt.lvl) {
            Some(r) => {
              let snap = snapshot_metas()
              cxt.unify(e, r) catch {
                _ => restore_metas(snap)
              }
            }
            // of a path, its type (`Equal(a, b, r) : Path(Class(a), Class(b))`)
            None =>
              if cubical() &&
                force(e) is VData("%PathP", [(e, _), ..]) &&
                path_line_without_args(ty, n, cxt.lvl) is Some(r) {
                let snap = snapshot_metas()
                cxt.unify(e, r) catch {
                  _ => restore_metas(snap)
                }
              }
          }
        _ => ()
      }
      // Lambdas are checked last, so that the other arguments can
      // determine the types of their parameters.
      // A lambda the rest of the type does not depend on is put in place
      // afterwards; otherwise it is a meta, solved by the lambda (which
      // must then not be imperative).
      let deferred : Array[(Int32, Tm?, @parser.Expr, Val)] = []
      let expl_terms : Array[(Tm, Icit)] = []
      let t0 = t
      let ty0 = ty
      let effects = run_effects.length()
      let lambdas = lambda_effects.length()
      for a in args {
        match force(ty) {
          VPi(_, _, _, dom, cl) => {
            let arg = match a {
              ADefault(helper) =>
                apps(
                  Global(helper),
                  concat(concat(impl_terms, expl_terms), [(Lit(LUnit), Expl)]),
                )
              AE(ELam(_, _, ps, _, _) as e) if ps.iter().any(p => p.ty is None) &&
                // (nothing to learn about a function of the interval)
                !(force(dom) is VPi(_, Expl, _, i, _) && is_interval(i)) &&
                // (the other arguments are checked against a motive)
                !(cubical() && is_motive(cxt, dom)) =>
                if tm_occurs(cl.body, 0) {
                  let m = cxt.fresh_meta()
                  deferred.push((expl_terms.length(), Some(m), e, dom))
                  m
                } else {
                  deferred.push((expl_terms.length(), None, e, dom))
                  Lit(LUnit)
                }
              _ => check_arg(cxt, a, dom)
            }
            expl_terms.push((arg, Expl))
            t = App(t, arg, Expl)
            ty = inst(cl, cxt.eval(arg))
          }
          _ => cxt.fail("not a function")
        }
      }
      if deferred.length() > 0 {
        for d in deferred {
          let (k, m, e, dom) = d
          let lt = check(cxt, e, dom)
          match m {
            Some(m) => {
              note_given(cxt, m, lt)
              cxt.unify(cxt.eval(m), cxt.eval(lt))
            }
            None => expl_terms[k] = (lt, Expl)
          }
        }
        t = apps(t0, expl_terms)
      }
      let (cxt, t, wrap) = let_args(
        cxt,
        t0,
        ty0,
        args,
        impl_terms,
        expl_terms.map(a => a.0),
        order,
      ).unwrap_or((cxt, t, t => t))
      note_call(cxt, flatten_app(t).0, ty, lambdas)
      let writes = !cxt.in_type &&
        gives_data(
          t0,
          ty0,
          flatten_app(t).1[flatten_app(t0).1.length():].to_owned(),
          x => cxt.eval(x),
        )
      match force(ty) {
        VRaises(r, _) => {
          // errors and async are effects of the row (effects.mbt); in a type
          // a call is not run
          if cxt.errors_are_values() {
            // only to find the effects of lambdas (anything may be called)
            require_row_lenient(cxt, codomain_row(ty))
          } else {
            check_captured(cxt, flatten_app(t).0, codomain_row(ty))
            require_row(cxt, t, codomain_row(ty))
          }
          // (a call that gives a proof is erased, also as what is matched)
          check_pure_proof(cxt, r, effects)
          let row = codomain_row(ty)
          let marked = mark_unknown(
            v => cxt.quote(v),
            t,
            with_writes(row, writes),
          )
          (wrap(mark_call(cxt, marked, row)), r)
        }
        _ => {
          check_pure_proof(cxt, ty, effects)
          let row = with_writes(row_nil(), writes)
          (wrap(mark_unknown(v => cxt.quote(v), t, row)), ty)
        }
      }
    }
  }
}

///|
/// Is running `t` nothing more than reading it?
fn is_value_tm(cxt : Cxt, t : Tm) -> Bool {
  match t {
    Var(ix) => !cxt.muts[cxt.lvl - 1 - ix]
    Lit(_) | Global(_) | Lam(_, _, _, _) | U(_) | PropU | Pi(_, _, _, _, _) =>
      true
    App(_, _, _) => {
      let (h, args) = flatten_app(t)
      h is Global(n) &&
      (
        con_info(n) is Some(_) ||
        data_info(n) is Some(_) ||
        (is_field(h) && !is_mut_field(n))
      ) &&
      args.iter().all(a => a.1 != Expl || is_value_tm(cxt, a.0))
    }
    _ => false
  }
}

///|
/// The application of `f`, of the type `fty`, to `terms` (elaborated from
/// `args`), with a `let` for each argument that has to be computed before
/// the others, and once: those that a default argument may mention, which
/// come before it, or all of them, when they are written in another order
/// (`order`, as positions). The context under the `let`s, the application
/// there, and the function that adds the `let`s; nothing if there is no such
/// argument.
fn let_args(
  cxt : Cxt,
  f : Tm,
  fty : Val,
  args : Array[Arg],
  impls : Array[(Tm, Icit)],
  terms : Array[Tm],
  order : Array[Int32],
) -> (Cxt, Tm, (Tm) -> Tm)? {
  let computed : Array[Int32] = []
  let mut once = 0
  for k = 0; k < terms.length(); k = k + 1 {
    if !is_value_tm(cxt, terms[k]) {
      computed.push(k)
    }
    if args[k] is ADefault(_) {
      once = k
    }
  }
  let written = if order.is_empty() {
    computed.filter(k => k < once)
  } else {
    let ks = order.filter(k => computed.contains(k))
    if ks == computed {
      return None
    }
    ks
  }
  if written.is_empty() {
    return None
  }
  let doms : Array[Val] = []
  let mut ty = fty
  for t in terms {
    guard force(ty) is VPi(_, _, _, dom, cl) else { return None }
    // (the type of an argument may mention those before it)
    if !order.is_empty() && tm_occurs(cl.body, 0) {
      return None
    }
    doms.push(dom)
    ty = inst(cl, cxt.eval(t))
  }
  // the `k`-th term under the first `j` of the `let`s, and as a variable if
  // it is one of them
  letrec place = (k : Int32, j : Int32) => {
    match args[k] {
      ADefault(helper) => {
        let all = impls.map(a => (tm_shift(a.0, j, 0), a.1))
        for i = 0; i < k; i = i + 1 {
          all.push((name(i, j), Expl))
        }
        all.push((Lit(LUnit), Expl))
        apps(Global(helper), all)
      }
      _ => tm_shift(terms[k], j, 0)
    }
  }
  and name = (k : Int32, j : Int32) => {
    match written.search(k) {
      Some(i) if i < j => Var(j - 1 - i)
      _ => place(k, j)
    }
  }
  let n = written.length()
  let mut c = cxt
  let lets : Array[(String, Tm, Tm)] = []
  for j = 0; j < n; j = j + 1 {
    let k = written[j]
    let x = "%arg" + k.to_string()
    lets.push((x, c.quote(doms[k]), place(k, j)))
    c = c.define_local(x, doms[k], cxt.eval(terms[k]))
  }
  let wrap = (t : Tm) => {
    let mut t = t
    for j = n - 1; j >= 0; j = j - 1 {
      t = Let(lets[j].0, lets[j].1, lets[j].2, t)
    }
    t
  }
  let all : Array[(Tm, Icit)] = []
  for k = 0; k < terms.length(); k = k + 1 {
    all.push((name(k, n), Expl))
  }
  Some((c, apps(tm_shift(f, n, 0), all), wrap))
}

///|
/// Is `ty` the type of a family of types over known types?
fn is_motive(cxt : Cxt, ty : Val) -> Bool {
  let mut ty = force(ty)
  let mut l = cxt.lvl
  while ty is VPi(_, Expl, _, a, cl) {
    guard !(force(a) is VFlex(_, _)) else { return false }
    ty = force(inst(cl, v_var(l)))
    l = l + 1
  }
  ty is VU(_) && l > cxt.lvl
}

///|
/// Is `t` the projection of a field of a struct?
fn is_field(t : Tm) -> Bool {
  match t {
    Global(n) if n.rev_find("::") is Some(k) => {
      let f = n.unsafe_substring(start=k + 2, end=n.length())
      data_info(n.unsafe_substring(start=0, end=k))
      is Some({ fields: Some(fs), .. }) &&
      fs.contains(f)
    }
    _ => false
  }
}

///|
/// Put tagged arguments (`label=e`, `label~`, `label?=e`) in the positions of
/// their parameters, and fill in omitted ones (default values, `None`).
fn place_tagged(
  cxt : Cxt,
  infos : Array[LabelInfo],
  args : Array[Arg],
) -> Array[Arg] raise ElabError {
  let slots : Array[Arg?] = infos.map(_ => None)
  let mut next = 0
  for a in args {
    match a {
      AE(ETagged(p, x, e, opt)) => {
        let c = cxt.at(p)
        let mut k = -1
        for j = 0; j < infos.length(); j = j + 1 {
          match infos[j] {
            LReq(l) | LDefault(l, _) | LOpt(l) if l == x => k = j
            _ => ()
          }
        }
        if k < 0 {
          c.fail("no labelled parameter " + x)
        }
        if slots[k] is Some(_) {
          c.fail("argument " + x + " is given twice")
        }
        slots[k] = Some(
          match (infos[k], opt) {
            (LOpt(_), true) => AE(e)
            (LOpt(_), false) =>
              AE(EApp(p, EVar(p, "Option::Some"), None, Some([e])))
            (_, true) =>
              c.fail(
                "`" + x + "?=` is only for parameters declared `" + x + "?`",
              )
            _ => AE(e)
          },
        )
      }
      _ => {
        while next < infos.length() &&
              !(infos[next] is LPos && slots[next] is None) {
          next = next + 1
        }
        if next >= infos.length() {
          cxt.fail("too many positional arguments")
        }
        slots[next] = Some(a)
        next = next + 1
      }
    }
  }
  let out : Array[Arg] = []
  for k = 0; k < infos.length(); k = k + 1 {
    match (slots[k], infos[k]) {
      (Some(a), _) => out.push(a)
      (None, LPos) => cxt.fail("missing positional argument")
      (None, LReq(l)) => cxt.fail("missing labelled argument " + l + "~")
      (None, LDefault(_, helper)) => out.push(ADefault(helper))
      (None, LOpt(_)) => out.push(AE(EVar(cxt.pos, "Option::None")))
    }
  }
  out
}

///|
fn nparams_of(name : String) -> Int32 {
  match con_info(name) {
    Some(ci) => ci.nparams
    None => 0
  }
}

///|
/// Elaborate the head of an application.
fn infer_head(
  cxt : Cxt,
  f : @parser.Expr,
  expected : Val?,
) -> (Tm, Val, Int32) raise ElabError {
  match f {
    // (an instance of `[A : Tr]` has no name in the program)
    EVar(p, x) if x.has_prefix(instance_prefix) =>
      cxt.at(p).fail("unknown name " + x)
    EVar(p, x) if !x.contains("::") && cxt.lookup(x) is Some(l) => {
      check_stage(cxt.at(p), x, l)
      if cxt.acting.contains(l) {
        note_run_effect(cxt, Mentions)
      }
      record_name(p, x, None, () => x + " : " + local_type(cxt, l))
      (Var(cxt.lvl - 1 - l), cxt.types[l], 0)
    }
    EVar(_, x) if cubical_name(cxt, x) is Some("%PreType") =>
      (U(LPre), VU(LAny), 0)
    EVar(p, x) if cubical_name(cxt, x) is Some(n) =>
      if has_plain_type(n) {
        (Global(n), global_entry(cxt, n).vty, 0)
      } else {
        cxt.at(p).fail(x + " must be applied to its arguments")
      }
    EVar(p, x) => {
      let c = cxt.at(p)
      let prefer_type = match expected {
        Some(e) => force(e) is (VU(_) | VProp)
        None => false
      }
      let h = match expected {
        Some(e) => head_name(e)
        None => None
      }
      let n = resolve_name(c, x, prefer_type, h)
      record_global(p, x, n)
      check_constructible(c, n)
      if is_effect(n) && !cxt.in_row {
        c.fail(x + " is an effect, not a type")
      }
      let g = global_entry(c, n)
      // a path constructor, as a path
      if is_path_con(n) {
        let w = path_wrapper(n)
        return (Global(w), global_entry(c, w).vty, nparams_of(n))
      }
      (Global(n), g.vty, nparams_of(n))
    }
    // (`Id(a)(b)` is `a === b`, not a function applied to `b`)
    EApp(p, g, i, x) => {
      let (t, ty) = elab_call(cxt.at(p), g, i, x, None)
      (t, ty, 0)
    }
    _ => {
      let (t, ty) = infer(cxt, f)
      (t, ty, 0)
    }
  }
}

///|
/// The type constructor `t : ty`, as a function of the explicit arguments that
/// it does not have yet (see `is_type_con`).
fn as_function(cxt : Cxt, t : Tm, ty : Val) -> Tm {
  let mut h = t
  let mut n = 0
  while h is App(f, a, _) {
    if f is App(Global("%levels"), _, _) {
      h = a
    } else {
      h = f
      n = n + 1
    }
  }
  if h is Global(d) && is_partial_type(d, n) {
    eta(cxt.lvl, t, ty)
  } else {
    t
  }
}

///|
fn eta(lvl : Int32, t : Tm, ty : Val) -> Tm {
  match force(ty) {
    VPi(x, i, g, _, cl) =>
      Lam(
        x,
        i,
        g,
        eta(lvl + 1, App(shift_tm(t, 1, 0), Var(0), i), inst(cl, v_var(lvl))),
      )
    _ => t
  }
}

///|
fn elab_app(
  cxt : Cxt,
  f : @parser.Expr,
  impl_args : Array[@parser.Expr]?,
  expl_args : Array[@parser.Expr]?,
  expected : Val?,
) -> (Tm, Val) raise ElabError {
  let (t, ty) = elab_call(cxt, f, impl_args, expl_args, expected)
  (as_function(cxt, t, ty), ty)
}

///|
fn elab_call(
  cxt : Cxt,
  f : @parser.Expr,
  impl_args : Array[@parser.Expr]?,
  expl_args : Array[@parser.Expr]?,
  expected : Val?,
) -> (Tm, Val) raise ElabError {
  // `code { e }` and `${ e }` (staging.mbt)
  match (f, impl_args, expl_args) {
    (EVar(_, "%quote"), None, Some([lam])) =>
      return elab_quote(cxt, lam, expected)
    (EVar(p, "%splice"), None, Some([x])) => return elab_splice(cxt, p, x)
    (EVar(p, x), _, Some(args)) if cubical_name(cxt, x) is Some(n) &&
      !has_plain_type(n) =>
      return elab_cubical_op(
        cxt.at(p),
        n,
        impl_args.unwrap_or([]),
        args,
        expected,
      )
    _ => ()
  }
  // `f.{u}(..)`: the levels are a mark on the function
  if f is ELevels(_, g, ls) {
    let (t, a) = elab_app(cxt, g, impl_args, expl_args, expected)
    return (with_levels(t, ls.map(level_of_expr)), a)
  }
  // `P(a, b)` builds the tuple struct `P`
  let f = match f {
    EVar(p, x) if expl_args is Some(_) &&
      tuple_structs.contains(x) &&
      cxt.lookup(x) is None => @parser.EVar(p, x + "::mk")
    _ => f
  }
  // An ambiguous constructor name: try each candidate on the arguments.
  match (f, expected.bind(head_name)) {
    (EVar(p, x), None) if !x.contains("::") &&
      cxt.lookup(x) is None &&
      !globals.contains(x) &&
      st.cons_by_short.get(x).unwrap_or([]).length() > 1 => {
      let errs : Array[String] = []
      for c in st.cons_by_short.get(x).unwrap() {
        let attempt = start_attempt()
        try {
          return elab_app(cxt, EVar(p, c), impl_args, expl_args, expected)
        } catch {
          ElabError(_, msg) => {
            attempt.undo()
            errs.push(c + ": " + msg)
          }
        }
      }
      cxt.fail(
        "no constructor named " + x + " fits here:\n  " + errs.join("\n  "),
      )
    }
    _ => ()
  }
  let effects = run_effects.length()
  let (ht, hty, np) = infer_head(cxt, f, expected)
  check_pure_proof(cxt, hty, effects)
  let row = f is EVar(_, "%Row")
  let cxt = if cxt.in_row == row { cxt } else { { ..cxt, in_row: row, } }
  // `xs[i]` is indexing unless `xs` takes implicit arguments; `fs[i](x)`
  // calls the element
  match (impl_args, expl_args) {
    (Some(idx), _) if idx.length() == 1 && np == 0 =>
      match force(hty) {
        VPi(_, i, _, _, _) if i != Expl => ()
        VU(_) | VProp => ()
        _ => {
          let (et, ety) = elab_method(cxt, ht, hty, "op_get", None, [AE(idx[0])])
          match expl_args {
            None => return (et, ety)
            Some(args) =>
              return app_core(cxt, et, ety, 0, None, Some(args.map(x => AE(x))))
          }
        }
      }
    _ => ()
  }
  app_core(
    cxt,
    ht,
    hty,
    np,
    impl_args,
    expl_args.map(as_ => as_.map(x => AE(x))),
    expected~,
  )
}

// ---------------------------------------------------------------------------
// Methods and operators

///|
fn resolve_method(
  cxt : Cxt,
  recv_ty : Val,
  m : String,
) -> String? raise ElabError {
  let h = match head_name(recv_ty) {
    // the methods of paths: `p.sym()` is `Path::sym(p)`
    Some("%PathP") => Some("Path")
    h => h
  }
  match h {
    Some(h) => {
      let name = h + "::" + m
      ensure(cxt, name)
      if globals.contains(name) {
        return Some(name)
      }
    }
    None => ()
  }
  let trs = st.trait_methods.get(m).unwrap_or([])
  let cands : Array[String] = []
  for tr in trs {
    let ok = match h {
      Some(h) => st.instance_heads.get(tr).unwrap_or([]).contains(h)
      None => true
    }
    if ok {
      cands.push(tr)
    }
  }
  if cands.length() == 0 && trs.length() == 1 {
    cands.push(trs[0])
  }
  if cands.length() == 1 {
    let name = cands[0] + "::" + m
    ensure(cxt, name)
    Some(name)
  } else {
    None
  }
}

///|
fn elab_method(
  cxt : Cxt,
  recv : Tm,
  recv_ty : Val,
  m : String,
  impl_args : Array[@parser.Expr]?,
  args : Array[Arg],
  at? : Pos,
) -> (Tm, Val) raise ElabError {
  let (recv, recv_ty) = insert(cxt, recv, recv_ty)
  match resolve_method(cxt, recv_ty, m) {
    Some(name) => {
      if at is Some(p) {
        record_global(p, m, name)
      }
      let g = global_entry(cxt, name)
      app_core(
        cxt,
        Global(name),
        g.vty,
        0,
        impl_args,
        Some([AV(recv, recv_ty), ..args]),
      )
    }
    None => cxt.fail("no method " + m + " for type " + cxt.show(recv_ty))
  }
}

///|
fn op_method(op : String) -> String {
  match op {
    "+" => "op_add"
    "-" => "op_sub"
    "*" => "op_mul"
    "/" => "op_div"
    "%" => "op_mod"
    "==" => "op_equal"
    "<" => "op_lt"
    "<=" => "op_le"
    ">" => "op_gt"
    ">=" => "op_ge"
    "&" => "op_land"
    "|" => "op_lor"
    "^" => "op_lxor"
    "<<" => "op_shl"
    ">>" => "op_shr"
    _ => "op_unknown"
  }
}

///|
fn bool_ty() -> Val {
  VData("Bool", [])
}

///|
fn if_tm(c : Tm, t : Tm, e : Tm) -> Tm {
  Match([c], [
    { pats: [CPLit(LBool(true))], cond: None, body: t, },
    { pats: [CPWild], cond: None, body: e, },
  ])
}

///|
/// Check `e` in a context extended by one (unnamed) slot.
fn check_under_slot(
  cxt : Cxt,
  e : @parser.Expr,
  ty : Val,
  slot_ty : Val,
  slot : Val,
) -> Tm raise ElabError {
  check(cxt.define_local("_", slot_ty, slot), e, ty)
}

///|
fn infer_bin(
  cxt : Cxt,
  op : String,
  a : @parser.Expr,
  b : @parser.Expr,
) -> (Tm, Val) raise ElabError {
  match op {
    "===" => {
      needs_prelude_type(cxt, "Id", "`===`")
      let (ta, ty) = infer_ins(cxt, a)
      let tb = check(cxt, b, ty)
      let t = apps(Global("Id"), [(cxt.quote(ty), Impl), (ta, Expl), (tb, Expl)])
      (t, VProp)
    }
    "&&" | "||" => {
      let ta = if cubical() {
        let (ta, ty) = infer_ins(cxt, a)
        if is_interval(ty) {
          return interval_bin(cxt, op, ta, b)
        }
        cxt.unify(bool_ty(), ty)
        ta
      } else {
        check(cxt, a, bool_ty())
      }
      let tb = check_under_slot(
        cxt,
        b,
        bool_ty(),
        bool_ty(),
        VLit(LBool(op == "&&")),
      )
      let t = if op == "&&" {
        if_tm(ta, tb, Lit(LBool(false)))
      } else {
        if_tm(ta, Lit(LBool(true)), tb)
      }
      (t, bool_ty())
    }
    "!=" => {
      let (t, _) = infer_bin(cxt, "==", a, b)
      (if_tm(t, Lit(LBool(false)), Lit(LBool(true))), bool_ty())
    }
    "<" | "<=" | ">" | ">=" => {
      let (ta, aty) = infer_arg(cxt, a)
      match resolve_method(cxt, aty, op_method(op)) {
        Some(_) => elab_method(cxt, ta, aty, op_method(op), None, [AE(b)])
        None => {
          let (c, _) = elab_method(cxt, ta, aty, "compare", None, [AE(b)])
          let int_ty = VData("Int", [])
          elab_method(cxt, c, int_ty, op_method(op), None, [
            AV(Lit(LInt(0)), int_ty),
          ])
        }
      }
    }
    _ => {
      let (ta, aty) = infer_arg(cxt, a)
      elab_method(cxt, ta, aty, op_method(op), None, [AE(b)])
    }
  }
}

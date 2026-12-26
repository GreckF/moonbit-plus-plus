///|
/// The type checker of the kernel, on core terms (see kernel.mbt). `k_infer`
/// and `k_check` return the term without the marks of the elaborator and with
/// all its levels.

///|
priv enum KSort {
  KType(Level)
  KProp
  /// `PreType`: no transport nor composition.
  KPre
  /// The universe of `PreType`: only for the results of functions.
  KPreType
}

///|
/// The marks that the elaborator leaves for the kernel around a term `t`:
/// `mark[x](t)` computes to `t`.
///
/// - `%ann[T](t)`: the type of `t`, which cannot be found from `t`;
/// - `%with[T](f)`: `f`, of type `T`, is a match on a variable, applied to the
///   expression it stands for (`with_motive`);
/// - `%motive[(indices, x) => R](match e { .. })`: the `return` clause;
/// - `%match[m](t)`: `t` is the match `m` translated to cubical type theory.
fn k_mark(name : String, x : Tm, t : Tm) -> Tm {
  if checks.val.any() && !kernel_on.val {
    App(App(Global(name), x, Impl), t, Expl)
  } else {
    t
  }
}

///|
/// The metavariables that stand for a term written in the program (the goal
/// of a tactic): the term, which has its marks, unlike the solution, which is
/// a value; and the size of its context.
let given_terms : Map[Int32, (Int32, Tm)] = @percheck.map()

///|
fn note_given(cxt : Cxt, meta : Tm, t : Tm) -> Unit {
  if checks.val.any() && meta is InsertedMeta(m, _) {
    given_terms.set(m, (cxt.lvl, t))
  }
}

///|
/// `t` with its type `ty`, if the kernel could not infer it.
fn k_annotate(cxt : Cxt, t : Tm, ty : Val) -> Tm {
  match t {
    Lam(_, _, _, _) | ArrayLit(_) | Match(_, _) | Try(_, _) =>
      if checks.val.any() && !kernel_on.val {
        k_mark("%ann", cxt.quote(ty), t)
      } else {
        t
      }
    _ => t
  }
}

///|
/// The names of the marks of `k_mark`.
fn is_k_mark(n : String) -> Bool {
  n is ("%levels" | "%ann" | "%with" | "%motive" | "%match")
}

///|
/// The term that was written, without marks: matches are not translated.
fn source_tm(t : Tm) -> Tm {
  match t {
    App(App(Global("%match"), m, _), _, _) => source_tm(m)
    App(App(Global("%levels" | "%ann" | "%with" | "%motive"), _, _), f, _) =>
      source_tm(f)
    App(App(App(Global("%call"), _, _), f, _), a, i) =>
      App(source_tm(f), source_tm(a), i)
    _ => tm_map(t, source_tm)
  }
}

///|
fn any_val() -> Val {
  VData("%Any", [])
}

///|
/// The type of what does not return (`raise e`, `break`), and of the code
/// that is generated for handlers of `ctl` operations.
fn is_any(v : Val) -> Bool {
  force(v) is VData("%Any", _)
}

///|
fn strip_raises(v : Val) -> Val {
  match force(v) {
    VRaises(r, _) => force(r)
    w => w
  }
}

///|
/// The sort of the type `t`.
fn k_sort(c : Cxt, t : Tm) -> (Tm, KSort) raise ElabError {
  // (types do not run, but the type checker computes them)
  let ((t, a), run) = k_running(
    () => k_infer({ ..c, in_type: true, }, t),
    keep=false,
  )
  if checks.val.purity && run.captures {
    c.fail(
      "a type cannot have a function that shares a `let mut` variable: " +
      show_tm(c.names, t),
    )
  }
  match force(a) {
    VU(l) =>
      match l.resolve() {
        LPre => (t, KPre)
        LPreType => (t, KPreType)
        l => (t, KType(l))
      }
    VProp => (t, KProp)
    VData("%Any", _) => (t, KType(level_zero))
    other => c.fail("not a type: " + c.show(c.eval(t)) + " : " + c.show(other))
  }
}

///|
fn sort_val(s : KSort) -> Val {
  match s {
    KType(l) => VU(l)
    KProp => VProp
    KPre => VU(LPre)
    KPreType => VU(LPreType)
  }
}

///|
/// Elements of types without transport can only be passed to functions.
fn k_no_pre(c : Cxt, s : KSort, what : String) -> Unit raise ElabError {
  if s is (KPre | KPreType) && checks.val.universes {
    c.fail(
      what +
      " has a type in `PreType` (the interval, `Partial`, `Extension`), which has no transport",
    )
  }
}

///|
/// A use of the global `n`, at the levels `written` (the others are found).
fn k_use(
  c : Cxt,
  n : String,
  written : Array[Level],
) -> (Tm, Val) raise ElabError {
  if kunknown.contains(n) {
    return (Global(n), globals[n].vty)
  }
  if kinstances.contains(n) {
    k_touch(n)
    return (Global(n), globals[n].vty)
  }
  if !elab_globals.contains(n) {
    c.fail("internal error: the kernel does not know " + n)
  }
  k_signature(n)
  if kgroup.contains(n) && !kentries.contains(n) {
    // used in its own definition: at the same levels
    for l in written {
      if !(l is (LMax(0, [(LParam(_), 0)]) | LAny)) {
        c.fail(
          short_name(n) + " is used at another level in its own definition",
        )
      }
    }
    guard globals.get(n) is Some(g) else {
      c.fail(short_name(n) + " is used in its own type")
    }
    return (Global(n), g.vty)
  }
  let e = kentries[n]
  let nwritten = match level_params.get(level_owner(n)) {
    Some(ls) => ls.length()
    None => 0
  }
  if written.length() > nwritten {
    c.fail(
      show_def(n) +
      " has " +
      nwritten.to_string() +
      " universe level(s), but " +
      written.length().to_string() +
      " are given",
    )
  }
  if e.levels.is_empty() {
    return (Global(n), globals[n].vty)
  }
  let ls = e.levels.mapi((k, _) => {
    if k < written.length() && !(written[k] is LAny) {
      written[k]
    } else {
      fresh_level()
    }
  })
  if e.plain {
    (Global(n), eval([], subst_levels(e.ty, e.levels, ls)))
  } else {
    let key = k_instance(n, ls)
    (Global(key), globals[key].vty)
  }
}

///|
/// A constructor or a projection has the levels of its datatype.
fn level_owner(n : String) -> String {
  if level_params.contains(n) {
    return n
  }
  // a path constructor as a path
  let n = match n.strip_prefix("%path:") {
    Some(c) => c.to_owned()
    None => n
  }
  match n.rev_find("::") {
    Some(i) => {
      let d = n.unsafe_substring(start=0, end=i)
      if elab_globals.get(d) is Some({ kind: GData(_), .. }) {
        d
      } else {
        n
      }
    }
    None => n
  }
}

///|
fn k_unify(c : Cxt, expected : Val, actual : Val) -> Unit raise ElabError {
  if !(is_any(expected) || is_any(actual)) {
    c.unify(expected, actual)
  }
}

///|
/// A variable of the type `ty` is only used below it.
fn k_strengthen(c : Cxt, inner : Cxt, ty : Val) -> Val raise ElabError {
  let k = inner.lvl - c.lvl
  let t = inner.quote(ty)
  for i in 0..<k {
    if var_exists(t, 0, ix => ix == i) {
      c.fail("the type of this expression depends on its local variables")
    }
  }
  c.eval(shift_tm(t, -k, 0))
}

///|
fn k_infer(c : Cxt, t : Tm) -> (Tm, Val) raise ElabError {
  match t {
    Var(ix) => {
      let l = c.lvl - 1 - ix
      if c.muts[l] {
        krun.val.unknown = true
        k_shares(l)
      }
      if checks.val.purity && is_resume(c, l) {
        c.fail(
          "`resume` can only be called, as what it returns may differ each time",
        )
      }
      (t, c.types[l])
    }
    Global("%raise") => (t, any_val())
    Global(n) => {
      k_no_partial_type(c, n, 0)
      let (t, ty) = k_use(c, n, [])
      k_note_use(c, n, [])
      k_partial_use(c, n, [], ty)
      (t, ty)
    }
    App(_, _, _) => k_infer_app(c, t)
    Pi(x, i, g, a, b) => {
      if a is Raises(_, _) {
        k_no_raises(c, a)
      }
      let (a, s1) = k_sort(c, a)
      let av = c.eval(a)
      if s1 is KPreType {
        c.fail(
          "`PreType` can only be the result of a function, not the type of a parameter",
        )
      }
      let (b, s2) = k_sort(c.bind(x, av), b)
      let s = match (s1, s2) {
        (KPreType, _) | (_, KPreType) => VU(LPreType)
        (KPre, _) if is_interval(av) => sort_val(s2)
        (KPre, _) | (_, KPre) => VU(LPre)
        (_, KProp) => VProp
        (KProp, KType(l)) => VU(l)
        (KType(l1), KType(l2)) => VU(l1.resolve().max(l2))
      }
      (Pi(x, i, g, a, b), s)
    }
    U(l) => {
      let l = if l is LAny || !checks.val.universes { fresh_level() } else { l }
      (U(l), VU(l.succ(1)))
    }
    // In cubical type theory `Prop` is not a small set of truth values: with
    // `Prop : Type`, the loops of a higher inductive type in `Type` could be
    // as many as the propositions, and they are in `Prop` (doc/mbtpp/safe.md).
    PropU =>
      (t, VU(if cubical_level.val == 1 { LMax(1, []) } else { level_zero }))
    Lit(l) => (t, lit_type(l))
    Raises(a, e) => {
      let (a, s1) = k_sort(c, a)
      let (e, s2) = k_sort(c, e)
      let s = match (s1, s2) {
        (KType(l1), KType(l2)) => VU(l1.max(l2))
        _ => sort_val(s1)
      }
      (Raises(a, e), s)
    }
    Match(ss, cls) => k_match(c, ss, cls, None)
    Let(_, _, _, _)
    | LetMut(_, _, _, _)
    | Seq(_, _)
    | Defer(_, _)
    | Try(_, _) => k_block(c, t, None)
    ArrayLit([x, ..]) => {
      let (_, a) = k_infer(c, x)
      let ty = VData("Array", [(a, Impl)])
      (k_check(c, t, ty), ty)
    }
    ArrayLit(_) | Lam(_, _, _, _) =>
      c.fail(
        "internal error: the kernel cannot infer the type of " +
        show_tm(c.names, t),
      )
    Assign(ix, e) => {
      k_shares(c.lvl - 1 - ix)
      (Assign(ix, k_check(c, e, c.types[c.lvl - 1 - ix])), VData("Unit", []))
    }
    While(a, b, s) => {
      // (`break` in the condition or the update leaves the loop around it)
      let a = k_check(c, a, VData("Bool", []))
      let (b, _) = k_handling(l => unless(l.what == leaves_break(), l), () => {
        k_infer(c, b)
      })
      let (s, _) = k_infer(c, s)
      (While(a, b, s), VData("Unit", []))
    }
    Break | Continue => {
      k_note_leaf(Leaf::new(leaves_break()))
      (t, any_val())
    }
    Return(e) =>
      match c.ret_ty {
        Some(r) => (Return(k_check(c, e, r)), any_val())
        None => (Return(k_infer(c, e).0), any_val())
      }
    Raise(e) => {
      let (e, ty) = k_infer(c, e)
      k_note_row(c, exn_item(ty))
      (Raise(e), any_val())
    }
    Meta(_) | InsertedMeta(_, _) | Native(_) =>
      c.fail(
        "internal error: a term that the kernel does not know: " +
        show_tm(c.names, t),
      )
  }
}

///|
/// `let x : a = v`: with its value in types, and the context of what follows.
fn k_let(
  c : Cxt,
  x : String,
  a : Tm,
  v : Tm,
) -> (Tm, Tm, Val, Cxt) raise ElabError {
  let ((a, v, ty), run) = k_running(() => {
    if a is Global("?") {
      if v is Raises(_, _) {
        k_no_raises(c, v)
      }
      let (v, ty) = k_infer(c, v)
      return (c.quote(ty), v, ty)
    }
    let (a, _) = k_sort(c, a)
    let ty = c.eval(a)
    (a, k_check(c, v, ty), ty) catch {
      // The type that the elaborator found may take a variable to be the call
      // that gives it, if it saw the call before the body of the function: for
      // the kernel, the variable is unknown.
      e if checks.val.purity => {
        let (v, ty) = k_infer(c, v) catch { _ => raise e }
        (c.quote(ty), v, ty)
      }
      e => raise e
    }
  })
  let value = k_value(c, v, ty, run)
  // (as the elaborator does, a match on it says what it is)
  let c2 = if only_runs(value) || raises(value) || is_unknown_value(value) {
    c.bind_loose(x, ty)
  } else {
    c.define_value(x, ty, value)
  }
  (a, v, value, c2)
}

///|
/// The pattern of an arm of a `catch`.
fn k_catch_pat(c : Cxt, cl : Clause) -> PatOut raise ElabError {
  let ety = match cl.pats[0] {
    CPCon(n, _) if con_info_any(n) is Some(ci) => VData(ci.data, [])
    _ => VData("Error", [])
  }
  if ety is VData(d, _) {
    ignore(k_use(c, d, []))
  }
  let out = k_pat(c, cl.pats[0], ety, true, None, false)
  { ..out, cxt: k_unknown_vars(out.cxt, c.lvl), }
}

///|
/// The type of the first arm of a `catch` that has one.
fn k_catch_type(c : Cxt, cls : Array[Clause]) -> Val raise ElabError {
  for cl in cls {
    let out = k_catch_pat(c, cl)
    let ty = k_infer(out.cxt, cl.body).1
    if !is_any(ty) {
      return k_strengthen(c, out.cxt, ty)
    }
  }
  any_val()
}

///|
/// Sequencing constructs, whose type is that of their last part: `goal`, or
/// inferred.
fn k_block(c : Cxt, t : Tm, goal : Val?) -> (Tm, Val) raise ElabError {
  let last = (c2 : Cxt, b : Tm) => {
    match goal {
      Some(g) => (k_check(c2, b, g), g)
      None => k_infer(c2, b)
    }
  }
  match t {
    Let(x, a, v, b) => {
      // the code of `ctl` operations is generated (see effects.mbt)
      if a is Global("%Any") {
        let (b, ty) = last(c.bind(x, any_val()), b)
        return (Let(x, a, v, b), ty)
      }
      let (a, v, value, c2) = k_let(c, x, a, v)
      let (b, r) = k_try(c, x, c.eval(a), b, () => last(c2, b))
      let r = if goal is None && c2.bound[c.lvl] {
        eval(push1(c.env, value), quote(c2.lvl, r))
      } else {
        r
      }
      (Let(x, a, v, b), r)
    }
    LetMut(x, a, v, b) => {
      let (a, s) = k_sort(c, a)
      k_no_pre(c, s, "the variable " + x)
      let ty = c.eval(a)
      let v = k_check(c, v, ty)
      let c2 = c.bind_mut(x, ty)
      let (b, r) = last(c2, b)
      (
        LetMut(x, a, v, b),
        if goal is None {
          k_strengthen(c, c2, r)
        } else {
          r
        },
      )
    }
    Seq(a, b) => {
      let (a, _) = k_infer(c, a)
      let (b, r) = last(c, b)
      (Seq(a, b), r)
    }
    Defer(a, b) => {
      let (a, _) = k_infer(c, a)
      let (b, r) = last(c, b)
      (Defer(a, b), r)
    }
    Try(b, cls) => {
      let (b, r) = k_handling(l => unless(catches(c, l, cls), l), () => {
        last(c, b)
      })
      let r = if goal is None && is_any(r) {
        // (the body only raises)
        k_catch_type(c, cls)
      } else {
        r
      }
      let cls = cls.map(cl => {
        let out = k_catch_pat(c, cl)
        check_prop_pats(out.cxt, [out.pat], r)
        check_catch_pat(c, out.pat)
        {
          pats: [out.pat],
          cond: cl.cond.map(g => k_check(out.cxt, g, VData("Bool", []))),
          body: k_check(out.cxt, cl.body, r),
        }
      })
      (Try(b, cls), r)
    }
    _ => last(c, t)
  }
}

///|
fn con_info_any(n : String) -> ConInfo? {
  match elab_globals.get(k_base(n)) {
    Some({ kind: GCon(ci), .. }) => Some(ci)
    _ => None
  }
}

///|
/// Is the variable `l` the `resume` of the arm of a handler? (Its type says
/// so: a program can have other variables with the name.)
fn is_resume(c : Cxt, l : Int32) -> Bool {
  c.names[l] == "resume" &&
  force(c.types[l]) is VPi(_, _, _, _, cl) &&
  force(inst(cl, v_var(c.lvl))) is VRaises(_, e) &&
  tm_mentions_any(quote(c.lvl + 1, e), { "%Resume": true })
}

///|
fn k_infer_app(c : Cxt, t : Tm) -> (Tm, Val) raise ElabError {
  let (h, args) = flatten_app(t)
  let rest = (k : Int32) => args[k:].to_owned()
  match (h, args) {
    (Global("%ann" | "%with"), [(a, _), (x, _), ..]) => {
      let (a, _) = k_sort(c, a)
      let ty = c.eval(a)
      let x = k_check(c, x, ty)
      k_apply(c, x, ty, rest(2))
    }
    (Global("%motive"), [(m, _), (x, _), ..]) => {
      let (x, ty) = k_motive(c, m, x)
      k_apply(c, x, ty, rest(2))
    }
    (Global("%match"), [(m, _), _, ..]) => {
      let (x, ty) = k_infer(c, m)
      k_apply(c, x, ty, rest(2))
    }
    // (`k_apply` marks the calls itself)
    (Global("%call"), [_, (f, _), a, ..]) =>
      k_infer_app(c, apps(App(f, a.0, a.1), rest(3)))
    // (with its arguments: it may be a lambda)
    (Global("%mcall" | "%mbody" | "%marm"), [_, (x, _), ..]) =>
      k_infer_app(c, apps(x, rest(2)))
    (Global("%levels"), _) => {
      let ls : Array[Level] = []
      let mut f = apps(h, args[:2].to_owned())
      while f is App(App(Global("%levels"), U(l), _), g, _) {
        ls.push(l)
        f = g
      }
      guard f is Global(n) else {
        c.fail("universe levels are given to what is not a definition")
      }
      let (f, ty) = k_use(c, n, ls)
      k_note_use(c, n, rest(2))
      let (t, ty) = k_apply(
        c,
        f,
        ty,
        rest(2),
        proof=is_proof_of(n, args.length() - 2),
      )
      k_partial_use(c, n, rest(2), ty)
      (t, ty)
    }
    (Global("%handle"), [(m, _), (d, _), (b, _), .. more]) => {
      let (b, ty) = k_infer(c, b)
      k_dispatch(c, m, d, ty)
      let t = apps(Global("%handle"), [
        (erase_levels(m), Expl),
        (erase_levels(d), Expl),
        (b, Expl),
      ])
      k_apply(c, t, ty, more.to_owned())
    }
    (Global("%raise"), [(e, i), ..]) => {
      let (e, ty) = k_infer(c, e)
      k_note_row(c, exn_item(ty))
      let more = rest(1).map(a => (k_infer(c, a.0).0, a.1))
      (apps(h, [(e, i), ..more]), any_val())
    }
    // a redex (`match` on an expression, see `with_motive`)
    (Lam(x, _, _, b), [(a, i), ..]) => {
      let ((a, ty), run) = k_running(() => k_infer(c, a))
      let (b, r) = k_infer_app(
        c.define_local(x, ty, k_value(c, a, ty, run)),
        apps(b, rest(1).map(y => (shift_tm(y.0, 1, 0), y.1))),
      )
      ignore(i)
      (Let(x, c.quote(ty), a, b), r)
    }
    // a function that a `match` gives (its arms do not say their types)
    (Match(ss, cls), [_, ..]) =>
      k_match(
        c,
        ss,
        cls.map(cl => {
          let n = pats_slots(cl.pats)
          let args = args.map(a => (shift_tm(a.0, n, 0), a.1))
          { ..cl, body: apps(cl.body, args), }
        }),
        None,
      )
    (Global(n), _) if is_cubical_prim(n) => k_cubical(c, n, args)
    (Global(n), _) => {
      k_no_partial_type(c, n, args.length())
      let (f, ty) = k_use(c, n, [])
      k_note_use(c, n, args)
      let is_op = is_operation(n)
      if checks.val.purity &&
        calls_open_instance(n, args, t => c.eval(t)) &&
        !is_proof_of(n, args.length()) {
        k_unknown_call(own=instances_state(args, t => c.eval(t)) is Own)
      }
      if is_op {
        krun.val.unknown = true
        // (`con_info`: the handler itself, made of the operations it is for)
        if con_info(n) is None &&
          k_base(n) is op &&
          op.rev_find("::") is Some(at) &&
          op.unsafe_substring(start=0, end=at) is eff &&
          may_not_resume(eff) {
          // (the first argument is the handler: its type is the effect)
          let item = match args.iter().find_first(a => a.1 == Expl) {
            Some((h, _)) => Some(k_running(() => k_infer(c, h), keep=false).0.1)
            None => None
          }
          k_note_leaf(item.bind(leaf_of).unwrap_or(Leaf::new("%var:?")))
        }
      }
      let (t, ty) = k_apply(
        c,
        f,
        ty,
        args,
        arms=takes_arms(n),
        proof=is_proof_of(n, args.length()),
      )
      k_partial_use(c, n, args, ty)
      (t, ty)
    }
    (Var(ix), _) if is_resume(c, c.lvl - 1 - ix) => {
      krun.val.unknown = true
      k_apply(c, h, c.types[c.lvl - 1 - ix], args)
    }
    _ => {
      let (f, ty) = k_infer(c, h)
      k_apply(c, f, ty, args)
    }
  }
}

///|
/// A type constructor is no function (see `is_type_con`): the elaborator makes
/// one of it.
fn k_no_partial_type(
  c : Cxt,
  n : String,
  nargs : Int32,
) -> Unit raise ElabError {
  if is_partial_type(n, nargs) {
    c.fail(
      "internal error: the type " + short_name(n) + " without its arguments",
    )
  }
}

///|
/// `Nat raise E` says what a call does; it is not a type of values. A type
/// variable that stands for it would hide the errors: a call of
/// `f : () -> R` does not raise for a proof that does not know `R`.
fn[T] k_no_raises(c : Cxt, t : Tm) -> T raise ElabError {
  c.fail(
    show_tm(c.names, t) +
    " can only be the result of a function, not a type of values",
  )
}

///|
/// The argument `x` number `k` of `f`, if `f` is a type constructor, may be an
/// error, like any index of a type. But the types of the indices after it were
/// checked for its values: `P(n, a) === P(n, true)` says nothing about `a` for
/// an error `n`. So it has to be a value where they mention it.
fn k_index_value(c : Cxt, f : Tm, k : Int32, x : Tm) -> Unit raise ElabError {
  guard f is Global(n) && data_info(n) is Some(_) else { return }
  let v = c.eval(x)
  guard may_raise(v) || c.maybe_error(v) else { return }
  let mut t = globals[n].ty
  let mut lvl = 0
  while t is Pi(_, _, _, a, b) {
    if lvl > k && tm_uses(a, lvl, l => l == k) {
      c.fail(
        "the types of the indices of " +
        short_name(n) +
        " depend on this one, so it has to be a value, but " +
        show_tm(c.names, x) +
        " may raise an error\nhint: give the value a name with `let` before; a function whose type has `!pure` does not raise",
      )
    }
    t = b
    lvl = lvl + 1
  }
}

///|
/// The argument `x` of `f`, of the type `dom`.
fn k_arg(c : Cxt, f : Tm, x : Tm, dom : Val) -> Tm raise ElabError {
  let check = () => k_check(c, x, dom)
  match flatten_app(f).0 {
    Global("Code" | "%quote" | "%splice" | "Code::run") if x is Raises(_, _) =>
      // (the type of code, which may raise when it runs: `Code[Nat raise E]`)
      k_infer(c, x).0
    Global("%quote") => k_quote(check)
    Global("%splice") => k_splice(check)
    _ => check()
  }
}

///|
/// Apply `f`, of type `fty`. `arms`: the arguments that are functions are the
/// arms of a handler, which only the operations of the effect call.
/// `proof`: the result is a proof, which says something about what its
/// arguments say, not about what they give when they run.
fn k_apply(
  c : Cxt,
  f : Tm,
  fty : Val,
  args : Array[(Tm, Icit)],
  arms~ : Bool = false,
  proof~ : Bool = false,
) -> (Tm, Val) raise ElabError {
  let mut t = f
  let mut ty = strip_raises(fty)
  let done : Array[(Tm, Icit)] = []
  let is_con = f is Global(n) && con_info(n) is Some(_)
  let is_type_head = f is Global(n) && data_info(n) is Some(_)
  let head = if args.is_empty() || f is Global(_) {
    InstState::Known
  } else {
    k_loose(c, f)
  }
  for k, a in args {
    match ty {
      VPi(_, _, _, dom, cl) => {
        // (types do not run, nor do their arguments)
        let is_type = is_type_head || force(dom) is (VU(_) | VProp)
        if !(head is Known) && !proof {
          k_unknown_call(own=head is Own)
        }
        // (`Refl[raise e]` and lemmas about equations are erased)
        let erased = is_type || (a.1 == Impl && takes_errors(t))
        let c2 = if proof || is_type { { ..c, in_type: true, } } else { c }
        let (x, run) = k_running(
          () => if arms { k_arm(c, a.0, dom) } else { k_arg(c2, t, a.0, dom) },
          keep=!(proof || erased),
        )
        if (is_type_head || erased) && run.captures {
          // (`k_sort` says that a type cannot have such a function)
          krun.val.captures = true
        }
        if a.1 == Impl {
          check_implicit_value(c, t, x)
        }
        if !erased {
          if a.1 == Impl {
            k_gives_value(c, "an implicit argument", run)
          }
          // (a proof has no value if what it is given has none)
          run.leaves.each(k_note_leaf)
        }
        k_index_value(c, f, k, x)
        t = App(t, x, a.1)
        done.push((x, a.1))
        let r = inst(cl, k_value(c2, x, dom, run))
        if performs(r) || runs_unknown_code(c, t) {
          krun.val.unknown = true
        }
        // (constructors do not call the closures that they are given)
        if !proof && !is_type && !is_con && !arms && holds_closure(dom) {
          let state = if run.captures || run.reads {
            InstState::Unknown
          } else {
            k_loose(c, x, performs=holds_performer(dom)).worse(
              if run.open {
                Own
              } else {
                Known
              },
            )
          }
          if !(state is Known) {
            k_unknown_call(own=state is Own)
          }
        }
        if force(r) is VRaises(_, _) {
          k_note_row(c, codomain_row(r), call=t)
        }
        let writes = k == args.length() - 1 &&
          !is_con &&
          gives_data(f, fty, done, x => c.eval(x))
        if writes && !proof {
          krun.val.unknown = true
        }
        if writes || force(r) is VRaises(_, _) {
          let row = with_writes(codomain_row(r), writes)
          t = mark_unknown(v => c.quote(v), t, row)
        }
        ty = strip_raises(r)
      }
      VData("%PathP", [(line, _), (x0, _), (x1, _)]) => {
        let (t2, ty2) = path_app(
          c,
          t,
          line,
          x0,
          x1,
          k_check(c, a.0, interval()),
        )
        t = t2
        ty = strip_raises(ty2)
      }
      VData("%Any", _) => t = App(t, k_infer(c, a.0).0, a.1)
      _ => c.fail("not a function: " + c.show(ty))
    }
  }
  (t, ty)
}

///|
fn k_check(c : Cxt, t : Tm, ty0 : Val) -> Tm raise ElabError {
  let ty = strip_raises(ty0)
  match t {
    App(App(Global("%ann" | "%mbody" | "%mcall" | "%marm"), _, _), x, _) =>
      k_check(c, x, ty)
    App(App(Global("%match"), m, _), _, _) => k_check(c, m, ty)
    App(_, _, _) if flatten_app(t)
      is (Global("%with"), [_, (f, _), (e, _), .. hyps]) &&
      k_with(c, f, e, hyps.length(), ty) is Some(t) => t
    App(App(App(Global("%handle"), m, _), d, _), b, _) => {
      k_dispatch(c, m, d, ty)
      let b = k_check(c, b, ty)
      apps(Global("%handle"), [
        (erase_levels(m), Expl),
        (erase_levels(d), Expl),
        (b, Expl),
      ])
    }
    Global("%nil") if ty is VPi(_, _, _, dom, _) => {
      k_covered(c, dom, i0())
      t
    }
    App(App(App(App(Global("%sys"), f, _), u, _), rest, _), o, i) => {
      let o = k_check(c, o, VData("%IsOne", [(c.eval(f), Expl)])) catch {
        _ => o
      }
      let dom = VData("%IsOne", [(i1(), Expl)])
      let pty = VPi("_", Expl, true, dom, native(_ => ty))
      App(k_system(c, f, u, rest, pty), o, i)
    }
    // the empty system applied to a proof of a face that is never true
    App(Global("%nil"), o, i) => {
      let (o, oty) = k_infer(c, o)
      guard force(oty) is VData("%IsOne", [(phi, _)]) && never_true(c, phi) else {
        c.fail("the system has no case for " + c.show(oty))
      }
      App(t, o, i)
    }
    App(App(App(Global("%sys"), f, _), u, _), rest, _) if ty
      is VPi(_, _, _, _, _) => k_system(c, f, u, rest, ty, covered=Some(i0()))
    App(Lam(x, _, _, b), a, _) => {
      let ((a, aty), run) = k_running(() => k_infer(c, a))
      let b = k_check(c.define_local(x, aty, k_value(c, a, aty, run)), b, ty)
      Let(x, c.quote(aty), a, b)
    }
    Lam(x, i, g, b) =>
      match ty {
        VPi(_, j, _, dom, cl) => {
          if i != j {
            c.fail("a function against " + c.show(ty))
          }
          let result = inst(cl, v_var(c.lvl))
          let r = strip_raises(result)
          let c2 = { ..c.bind(x, dom), ret_ty: Some(r), }
          // the parameters of the definition itself come first
          let b = k_function(c2, result, () => {
            if c.lvl < k_arity(kcurrent.val) {
              k_check(c2, b, r)
            } else {
              k_closure(c.lvl, () => k_check(c2, b, r))
            }
          })
          Lam(x, i, g, b)
        }
        VData("%Any", _) => t
        _ => c.fail("a function against " + c.show(ty))
      }
    // as a type that a variable can stand for, whose values would be errors
    Raises(_, _) => k_no_raises(c, t)
    Match(ss, cls) => k_match(c, ss, cls, Some(ty)).0
    Let(_, _, _, _)
    | LetMut(_, _, _, _)
    | Seq(_, _)
    | Defer(_, _)
    | Try(_, _) => k_block(c, t, Some(ty)).0
    ArrayLit(xs) if ty is VData("Array", [(a, _)]) =>
      ArrayLit(xs.map(x => k_check(c, x, a)))
    _ => {
      let (t, a) = k_infer(c, t)
      // a proposition is a type, in any universe
      if !(ty is VU(_) && force(a) is VProp) {
        k_unify(c, ty, a)
      }
      t
    }
  }
}

///|
/// A match on a variable that stands for `e` (`with_motive`): `f` is a
/// function of it, and of the hypotheses (`nhyps`) that mention `e`. The goal
/// is abstracted as the elaborator does: it may take more unfolding than the
/// unifier does to see `e` in it.
fn k_with(
  c : Cxt,
  f : Tm,
  e : Tm,
  nhyps : Int32,
  goal : Val,
) -> Tm? raise ElabError {
  let ((e, ety), run) = k_running(() => k_infer(c, e))
  guard with_motive(c, k_value(c, e, ety, run), goal) is Some((motive, hyps)) &&
    hyps.length() == nhyps &&
    f is Lam(w, _, _, b) else {
    return None
  }
  let mut c2 = c.bind(w, ety)
  let mut b = b
  for j = 0; j < nhyps; j = j + 1 {
    guard b is Lam(x, _, _, b2) else { return None }
    c2 = c2.bind(x, c2.eval(tm_shift(hyps[j].1, j, 0)))
    b = b2
  }
  let mut t = k_check(c2, b, c2.eval(tm_shift(motive, nhyps, 0)))
  for j = nhyps - 1; j >= 0; j = j - 1 {
    t = Lam(c.names[hyps[j].0], Expl, true, t)
  }
  t = App(Lam(w, Expl, true, t), e, Expl)
  for h in hyps {
    t = App(t, Var(c.lvl - 1 - h.0), Expl)
  }
  Some(t)
}

///|
/// The arm `t` of a handler: not a closure, as it can only be called by the
/// operations of the effect, whose calls are not pure.
fn k_arm(c : Cxt, t : Tm, ty : Val) -> Tm raise ElabError {
  match (t, strip_raises(ty)) {
    (Lam(x, i, g, b), VPi(_, _, _, dom, cl)) => {
      let result = inst(cl, v_var(c.lvl))
      let r = strip_raises(result)
      let c2 = k_unknown_vars({ ..c.bind(x, dom), ret_ty: Some(r), }, c.lvl)
      Lam(x, i, g, k_function(c2, result, () => k_arm(c2, b, r)))
    }
    (_, ty) => k_check(c, t, ty)
  }
}

///|
/// The arms in the dispatch function `d` of a handler of `ctl` operations
/// (`dispatch_tm`), of a `try` of the type `ans`. The handler is a variable,
/// that `m` is the marker of; its type says at which types and levels the
/// operations are performed.
fn k_dispatch(c : Cxt, m : Tm, d : Tm, ans : Val) -> Unit raise ElabError {
  guard m is App(f, Var(ix), _) &&
    flatten_app(f).0 is Global(marker) &&
    marker.rev_find("::") is Some(at) else {
    c.fail("internal error: a handler without its marker")
  }
  let eff = marker.unsafe_substring(start=0, end=at)
  let cap = c.lvl - 1 - ix
  guard force(c.subst(c.types[cap])) is VData(_, params) else {
    c.fail("internal error: a handler of " + eff)
  }
  let mut c2 = c
  let mut d = d
  while d is Lam(x, _, _, b) {
    c2 = c2.bind(x, any_val())
    d = b
  }
  guard d is Match(_, cls) else { return }
  let c2 = c2.bind("_", any_val())
  for cl in cls {
    guard cl.pats is [CPLit(LInt(k))] &&
      cl.body is App(App(_, App(App(Global("%ann"), _, _), f, _), _), _, _) else {
      continue
    }
    let op = effect_decls[eff][k]
    // the operation, as a field of the handler
    let ((_, fty), _) = k_running(
      () => {
        let args = params.map(p => (c2.quote(p.0), Impl))
        args.push((Var(c2.lvl - 1 - cap), Expl))
        k_infer(c2, apps(Global(eff + "::" + op), args))
      },
      keep=false,
    )
    k_outside_try(() => k_ctl_arm(c2.outside_try(cap), f, fty, ans))
  }
}

///|
/// The arm `f` of a `ctl` operation of the type `fty` (see `ctl_arm`): a
/// function of its arguments and of `resume`, which gives a result `ans` for
/// a result of the operation.
fn k_ctl_arm(c : Cxt, f : Tm, fty : Val, ans : Val) -> Unit raise ElabError {
  let mut c = c
  let mut f = f
  let mut t = force(fty)
  let mut n = 0
  while t is VPi(_, Expl, g, a, cl) && (n == 0 || !g) {
    guard f is Lam(x, _, _, b) else { break }
    t = strip_raises(inst(cl, v_var(c.lvl)))
    c = k_unknown_vars(c.bind(x, a), c.lvl)
    f = b
    n = n + 1
  }
  guard f is Lam(x, _, _, b) else {
    c.fail("internal error: a handler without `resume`")
  }
  // (its effect `%Resume[k]`: the rest of the code may raise an error, or
  // perform an operation, and give no value)
  guard b is App(App(Global("%marm"), row, _), _, _) &&
    row_flat(c.eval(row)) is ([item], VData("%RowNil", _)) &&
    leaf_of(item) is Some({ what: "%Resume", .. } as own) else {
    c.fail("internal error: a handler without the effect of `resume`")
  }
  for l in 0..<c.lvl {
    if is_resume(c, l) &&
      force(c.types[l]) is VPi(_, _, _, _, cl) &&
      row_flat(codomain_row(inst(cl, v_var(c.lvl)))).0 is [other] &&
      leaf_of(other) is Some(other) &&
      own.is_effect(c, other) {
      c.fail("internal error: two handlers with one effect of `resume`")
    }
  }
  let effs = VData("%Effs", [
    (row_cons(item, row_nil()), Impl),
    (VData("%NoRaise", []), Impl),
  ])
  let c = c.bind(x, VPi("v", Expl, true, t, native(_ => VRaises(ans, effs))))
  // (`return` leaves the function of the handler)
  ignore(
    k_handling(l => unless(l.is_effect(c, own), l), () => k_check(c, b, ans)),
  )
}

// ---------------------------------------------------------------------------
// Matches

///|
fn k_match(
  c : Cxt,
  ss : Array[Tm],
  cls : Array[Clause],
  goal : Val?,
) -> (Tm, Val) raise ElabError {
  if cls
    .iter()
    .any(cl => {
      cl.pats.iter().any(p => p is CPCon(n, _) && n.has_prefix("%Comp::"))
    }) {
    c.fail(
      "a type cannot contain a `try` that handles `ctl` operations\nhint: put it in a function, and use the function in the type",
    )
  }
  let svals : Array[Val] = []
  let sts = ss.map(s => {
    let ((s, ty), run) = k_running(() => k_infer(c, s))
    let v = k_value(c, s, ty, run)
    svals.push(
      if only_runs(v) {
        k_new_unknown(c, s, ty)
      } else {
        c.known_value(v)
      },
    )
    (s, ty)
  })
  let patterns = (cl : Clause) => {
    let mut cur = c
    let pats : Array[CPat] = []
    for i = 0; i < cl.pats.length(); i = i + 1 {
      let out = k_pat_of(cur, cl.pats[i], sts[i].1, svals[i], refine=true)
      cur = out.cxt
      pats.push(out.pat)
      if out.conflict {
        return (cur, pats, true)
      }
    }
    (cur, pats, false)
  }
  let goal = match goal {
    Some(g) => g
    // the type of the first branch that has one
    None => {
      let mut found = any_val()
      for cl in cls {
        let (cur, _, conflict) = patterns(cl)
        if !conflict {
          let ty = k_infer(cur, cl.body).1
          if !is_any(ty) {
            found = k_strengthen(c, cur, ty)
            break
          }
        }
      }
      found
    }
  }
  let out : Array[Clause] = []
  for cl in cls {
    let (cur, pats, conflict) = patterns(cl)
    if !conflict {
      let cond = cl.cond.map(g => k_check(cur, g, VData("Bool", [])))
      let body = k_check(cur, cl.body, cur.subst(goal))
      out.push({ pats, cond, body, })
    }
  }
  for cl in out {
    check_prop_pats(c, cl.pats, goal)
  }
  k_no_pre_match(c, out, () => k_sort(c, c.quote(goal)).1)
  let t = Match(sts.map(s => s.0), out)
  // as `elab_match` does
  let mut cc = c
  let problem : Array[Val] = []
  let scrs : Array[(Tm, Icit)] = []
  for i = 0; i < ss.length(); i = i + 1 {
    match force(c.subst(svals[i])) {
      VRigid(x, []) if c.bound[x] => problem.push(svals[i])
      VLit(_) | VCon(_, _) | VPrim("%raise", _, ..) as w => problem.push(w)
      _ => {
        problem.push(v_var(cc.lvl))
        cc = cc.bind("_", sts[i].1)
        scrs.push((sts[i].0, Expl))
      }
    }
  }
  coverage(cc, problem, out)
  (match_term(cc, c.lvl, problem, scrs, out, goal, t), goal)
}

///|
/// The elements of a higher inductive type are also compositions, and those
/// of a datatype with indices are also transported along them, so a function
/// of them has to have compositions and transport in its result.
fn k_no_pre_match(
  c : Cxt,
  cls : Array[Clause],
  sort : () -> KSort raise ElabError,
) -> Unit raise ElabError {
  if !cubical() {
    return
  }
  letrec moves = (p : CPat) => {
    match p {
      CPCon(con, ps) =>
        is_path_con(con) ||
        (con_data_info(con) is Some(di) && di.nindices > 0) ||
        ps.iter().any(moves)
      _ => false
    }
  }
  if cls.iter().any(cl => cl.pats.iter().any(moves)) {
    k_no_pre(
      c,
      sort(),
      "a match on a higher inductive type or on a type with indices",
    )
  }
}

///|
/// A match with a `return` clause: `m` is the motive, a function of the
/// indices and of the scrutinee.
fn k_motive(c : Cxt, m : Tm, t : Tm) -> (Tm, Val) raise ElabError {
  // (in cubical type theory, the match is translated)
  let t = if t is App(App(Global("%match"), t, _), _, _) { t } else { t }
  guard t is Match([s], cls) else { return k_infer(c, t) }
  let ((s, a), run) = k_running(() => k_infer(c, s))
  let sval = k_value(c, s, a, run)
  guard force(a) is VData(d, sp) && data_info(d) is Some(di) else {
    c.fail("cannot match on a value of type " + c.show(a))
  }
  let np = di.nparams
  let mut cm = c
  let mut dty = globals[d].vty
  let tsp : Spine = []
  let mut r = m
  for k = 0; k < np + di.nindices; k = k + 1 {
    guard force(dty) is VPi(_, i, _, dom, cl) else { break }
    if k < np {
      tsp.push((sp[k].0, i))
      dty = inst(cl, sp[k].0)
    } else {
      guard r is Lam(x, _, _, b) else { break }
      let v = v_var(cm.lvl)
      cm = cm.bind_index(x, dom, sp[k].0)
      tsp.push((v, i))
      dty = inst(cl, v)
      r = b
    }
  }
  guard r is Lam(x, _, _, b) else { c.fail("internal error: a bad motive") }
  let cc = cm.bind(x, VData(d, tsp))
  let (r, rs) = k_sort(cc, b)
  k_no_pre_match(c, cls, () => rs)
  let idx = sp[np:].to_owned().map(x => x.0)
  let res = eval([..c.env, ..idx, sval], r)
  if !cm.maybe.is_empty() {
    // (`r` was checked for the values of the variables)
    ignore(k_sort(c, c.quote(res)))
  }
  let out : Array[Clause] = []
  for cl in cls {
    let p = k_pat_of(c, cl.pats[0], a, sval, refine=false)
    if p.conflict {
      continue
    }
    let (idx, xv) = match p.ret_ty {
      Some(VData(_, rsp)) => (rsp[np:].to_owned().map(x => x.0), v_var(p.slot))
      _ => (idx, sval)
    }
    let g = p.cxt.subst(eval([..p.cxt.env[0:c.lvl].to_owned(), ..idx, xv], r))
    check_prop_pats(c, [p.pat], res)
    out.push({
      pats: [p.pat],
      cond: cl.cond.map(g => k_check(p.cxt, g, VData("Bool", []))),
      body: k_check(p.cxt, cl.body, g),
    })
  }
  coverage(cc, [v_var(cc.lvl - 1)], out)
  (
    match_term(
      cc,
      c.lvl,
      [v_var(cc.lvl - 1)],
      [..idx.map(v => (c.quote(v), Impl)), (s, Expl)],
      out,
      eval(cc.env, r),
      Match([s], out),
    ),
    res,
  )
}

///|
/// The pattern `p` against the value `v` of type `ty`. `refine`: the indices of
/// the type and `v` are what the pattern says (without a `return` clause).
fn k_pat_of(
  c : Cxt,
  p : CPat,
  ty : Val,
  v : Val,
  refine~ : Bool,
) -> PatOut raise ElabError {
  let out = k_pat(c, p, ty, refine, Some(v), refine)
  { ..out, cxt: k_loose_vars(out.cxt, c.lvl, v), }
}

///|
/// The pattern `p` against a value of type `ty0` (`check_pat` on core
/// patterns).
fn k_pat(
  cxt : Cxt,
  p : CPat,
  ty0 : Val,
  index_unify : Bool,
  scrut : Val?,
  refine_scrut : Bool,
) -> PatOut raise ElabError {
  let ty = force(cxt.subst(ty0))
  let simple = (x : String) => {
    let c2 = match scrut {
      Some(v) => cxt.define_value(x, ty, v)
      None => cxt.bind(x, ty)
    }
    { cxt: c2, pat: p, slot: cxt.lvl, conflict: false, ret_ty: None, }
  }
  let no = (c : Cxt) => {
    cxt: c,
    pat: CPWild,
    slot: cxt.lvl,
    conflict: true,
    ret_ty: None,
  }
  match p {
    CPVar(x) => simple(x)
    CPWild => simple("_")
    CPLit(l) => {
      k_unify(cxt, ty, lit_type(l))
      let out = simple("_")
      let v = match scrut {
        Some(v) if refine_scrut && is_unknown_value(v) => Some(v_var(out.slot))
        Some(v) if refine_scrut && !is_mut_var(out.cxt, v) => Some(v)
        Some(_) => None
        None => Some(v_var(out.slot))
      }
      match v {
        Some(v) if !is_float(l) =>
          match out.cxt.refine([(v, VLit(l))]) {
            ROk(c2) => { ..out, cxt: c2, }
            RConflict => no(out.cxt)
            RStuck(_) => out
          }
        _ => out
      }
    }
    CPCon(n, ps) => {
      guard ty is VData(d, sp) && data_info(d) is Some(di) else {
        cxt.fail("the constructor " + n + " against " + cxt.show(ty))
      }
      let con = match di.cons.iter().find_first(x => k_base(x) == k_base(n)) {
        Some(x) => x
        None => n
      }
      let (_, conty) = k_use(cxt, con, [])
      guard con_info(con) is Some(ci) else {
        cxt.fail(n + " is not a constructor")
      }
      if sp.length() < ci.nparams {
        cxt.fail("the constructor " + n + " against " + cxt.show(ty))
      }
      let s = cxt.lvl
      let mut cur = cxt.bind("_", ty)
      let mut cty = conty
      let args : Spine = []
      let levels = kentries.get(con) is Some(e) && !e.levels.is_empty()
      for k = 0; k < ci.nparams; k = k + 1 {
        guard force(cty) is VPi(_, i, _, dom, cl) else {
          cxt.fail("bad constructor type")
        }
        // the levels of the datatype are those of its parameters
        if levels {
          // (an index is in a type, which does not run)
          ignore(
            k_running(
              () => k_check({ ..cxt, in_type: true, }, cxt.quote(sp[k].0), dom),
              keep=false,
            ),
          )
        }
        args.push((sp[k].0, i))
        cty = inst(cl, sp[k].0)
      }
      let cps : Array[CPat] = []
      for k = 0; k < ci.nargs && k < ps.length(); k = k + 1 {
        guard force(cty) is VPi(_, i, _, a, cl) else {
          cxt.fail("bad constructor type")
        }
        let out = k_pat(cur, ps[k], a, true, None, false)
        if out.conflict {
          return no(out.cxt)
        }
        cur = out.cxt
        cps.push(out.pat)
        args.push((v_var(out.slot), i))
        cty = inst(cl, v_var(out.slot))
      }
      let ret = force(cur.subst(cty))
      let eqs = [(v_var(s), VCon(con, args))]
      if index_unify && ret is VData(_, rsp) {
        for k = ci.nparams; k < sp.length() && k < rsp.length(); k = k + 1 {
          eqs.push((sp[k].0, rsp[k].0))
        }
      }
      match cur.refine(eqs) {
        ROk(c2) => cur = c2
        RConflict => return no(cur)
        RStuck(msg) =>
          cxt.fail("cannot decide whether " + n + " matches (" + msg + ")")
      }
      if refine_scrut && scrut is Some(v) && !is_mut_var(cur, v) {
        match cur.refine([(v, v_var(s))]) {
          ROk(c2) => cur = c2
          RConflict => return no(cur)
          RStuck(_) => ()
        }
      }
      {
        cxt: cur,
        pat: CPCon(con, cps),
        slot: s,
        conflict: false,
        ret_ty: Some(ret),
      }
    }
  }
}

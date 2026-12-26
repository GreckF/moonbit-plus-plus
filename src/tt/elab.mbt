///|
/// Bidirectional elaboration of expressions.
priv struct ElabState {
  /// Constructor short name -> qualified names.
  cons_by_short : Map[String, Array[String]]
  /// Trait method name -> traits declaring it.
  trait_methods : Map[String, Array[String]]
  /// Trait -> instance globals.
  instances : Map[String, Array[String]]
  /// Trait -> head type names of its instances (syntactic).
  instance_heads : Map[String, Array[String]]
  /// Trait -> (self kind, supers, methods).
  traits : Map[String, TraitInfo]
  /// Traits of imported packages that are not known here: every type is
  /// taken to implement them.
  opaque_traits : Array[String]
  /// Deferred elaboration of declarations, by global name.
  thunks : Map[String, () -> Unit raise ElabError]
  /// Trait -> instance signature thunk names.
  impl_sigs : Map[String, Array[String]]
  /// Tagged parameters of top-level functions (one entry per explicit
  /// parameter).
  labels : Map[String, Array[LabelInfo]]
  running : Array[String]
  pending : Array[PendingInst]
  /// Metas standing for the types of unannotated implicit binders, with the
  /// number of variables they abstract over; defaulted to `Type`.
  type_defaults : Array[(Int32, Int32)]
  mut fresh : Int32
}

///|
/// How an explicit parameter of a top-level function is passed.
priv enum LabelInfo {
  LPos
  /// `x~ : T`
  LReq(String)
  /// `x~ : T = e`; the default is computed by the given helper function.
  LDefault(String, String)
  /// `x? : T`
  LOpt(String)
}

///|
priv struct TraitInfo {
  kind : Tm
  supers : Array[String]
  methods : Array[String]
}

///|
priv struct PendingInst {
  cxt : Cxt
  meta : Tm
  ty : Val
}

///|
let st : ElabState = @percheck.state(
  {
    cons_by_short: {},
    trait_methods: {},
    instances: @percheck.names(),
    instance_heads: @percheck.names(),
    traits: @percheck.names(),
    opaque_traits: [],
    thunks: @percheck.names(),
    impl_sigs: @percheck.names(),
    labels: @percheck.names(),
    running: [],
    pending: [],
    type_defaults: [],
    fresh: 0,
  },
  st => {
    st.cons_by_short.clear()
    st.trait_methods.clear()
    st.opaque_traits.clear()
    st.running.clear()
    st.pending.clear()
    st.type_defaults.clear()
    st.fresh = 0
  },
)

///|
fn fresh_name_gen(base : String) -> String {
  st.fresh = st.fresh + 1
  base + "$" + st.fresh.to_string()
}

///|
fn[K : Hash + Eq, V] map_push(m : Map[K, Array[V]], k : K, v : V) -> Unit {
  match m.get(k) {
    Some(a) => a.push(v)
    None => m.set(k, [v])
  }
}

///|
/// Run the deferred elaboration of `name` if there is one.
fn ensure(cxt : Cxt, name : String) -> Unit raise ElabError {
  if st.running.contains(name) {
    if !globals.contains(name) {
      cxt.fail("cyclic definition involving " + name)
    }
    return
  }
  match st.thunks.get(name) {
    Some(th) => {
      st.thunks.remove(name)
      st.running.push(name)
      defer ignore(st.running.pop())
      as_declaration(th)
    }
    None => ()
  }
}

///|
/// Elaborate a declaration inside of another one, where instances, effects and
/// types that are not known yet wait.
fn as_declaration(th : () -> Unit raise ElabError) -> Unit raise ElabError {
  let pending = take(st.pending)
  let defaults = take(st.type_defaults)
  let rows = take(open_rows)
  let props = take(prop_args)
  let runs = take(run_effects)
  let lambdas = take(lambda_effects)
  defer {
    st.pending.append(pending)
    st.type_defaults.append(defaults)
    open_rows.append(rows)
    prop_args.append(props)
    // (what it does is not done by the code around it)
    run_effects.clear()
    run_effects.append(runs)
    lambda_effects.clear()
    lambda_effects.append(lambdas)
  }
  th()
}

///|
/// The elements of `xs`, which is empty then.
fn[T] take(xs : Array[T]) -> Array[T] {
  let out = xs.copy()
  xs.clear()
  out
}

///|
fn global_entry(cxt : Cxt, name : String) -> GEntry raise ElabError {
  ensure(cxt, name)
  if unusable.get(name) is Some(why) {
    cxt.fail(name + cannot_import(why))
  }
  match globals.get(name) {
    Some(g) => g
    None => unknown_name(cxt, name)
  }
}

///|
/// What an error says of an item that is `unusable`, for the reason `why`.
fn cannot_import(why : String) -> String {
  " cannot be imported: the interface (.mbti) of its package does not say what it is (" +
  why +
  ")" +
  safe_hint("safe")
}

///|
/// The error for a name not found: `@pkg.f` of a package not imported says so.
fn[T] unknown_name(cxt : Cxt, x : String) -> T raise ElabError {
  if !cubical() &&
    (
      cubical_names.contains(x) ||
      x is ("Path" | "Partial" | "Equiv" | "IsProp" | "IsSet" | "Contr")
    ) {
    cxt.fail(
      "unknown name " +
      x +
      " (for cubical type theory, put `#extension(cubical)` at the top of the file)",
    )
  }
  if not_cubical.contains(x) {
    cxt.fail(
      x +
      " is not available in cubical type theory: its definition needs the K rule or proof irrelevance",
    )
  }
  if unusable.get(x) is Some(why) {
    cxt.fail(x + cannot_import(why))
  }
  if replaced_types.contains(x) {
    cxt.fail(
      x +
      " cannot be used here: it needs a type of the Prelude that this package replaces",
    )
  }
  if x.has_prefix("@") {
    match x.find(".") {
      Some(k) => {
        let pkg = x.unsafe_substring(start=0, end=k + 1)
        let known = globals.keys().any(n => n.has_prefix(pkg)) ||
          st.thunks.keys().any(n => n.has_prefix(pkg))
        if !known {
          cxt.fail(
            "unknown name " +
            x +
            ": package " +
            pkg.unsafe_substring(start=0, end=k) +
            " is not imported (list it in the import block of moon.pkg)",
          )
        }
      }
      None => ()
    }
  }
  cxt.fail("unknown name " + x)
}

///|
fn is_trait(cxt : Cxt, name : String) -> Bool raise ElabError {
  if st.traits.contains(name) {
    return true
  }
  if st.thunks.contains(name) {
    ensure(cxt, name)
  }
  st.traits.contains(name)
}

///|
fn head_name(ty : Val) -> String? {
  match force(ty) {
    VData(n, _) => Some(n)
    _ => None
  }
}

///|
/// Resolve a global name. Constructors may be referred to by their short
/// name; `expected` (the head of the expected type) disambiguates.
fn resolve_name(
  cxt : Cxt,
  x : String,
  prefer_type : Bool,
  expected : String?,
) -> String raise ElabError {
  // `@pkg.T::m` where `@pkg.T` is another type `U`: `U::m`
  let x = match x.find("::") {
    Some(k) if x.has_prefix("@") =>
      match import_type_aliases.get(x.unsafe_substring(start=0, end=k)) {
        Some(u) => u + x.unsafe_substring(start=k, end=x.length())
        None => x
      }
    _ => x
  }
  ensure(cxt, x)
  let exact = globals.contains(x)
  let cands = if x.has_prefix("@") && x.rev_find(".") is Some(k) {
    // `@pkg.Ctor` is a constructor of a type of package `pkg`
    let pkg = x.unsafe_substring(start=0, end=k + 1)
    st.cons_by_short
    .get(x.unsafe_substring(start=k + 1, end=x.length()))
    .unwrap_or([])
    .filter(c => c.has_prefix(pkg))
  } else {
    st.cons_by_short.get(x).unwrap_or([])
  }
  if cands.length() == 0 || (exact && prefer_type) {
    if exact {
      return x
    }
    unknown_name(cxt, x)
  }
  let chosen = match expected {
    Some(h) =>
      match cands.iter().find_first(c => c.has_prefix(h + "::")) {
        Some(c) => Some(c)
        None => None
      }
    None => None
  }
  let c = match chosen {
    Some(c) => c
    None =>
      if cands.length() == 1 {
        cands[0]
      } else if exact {
        return x
      } else {
        cxt.fail(
          "ambiguous constructor " +
          x +
          ": " +
          cands.join(", ") +
          " (add a type annotation or qualify it)",
        )
      }
  }
  ensure(cxt, c)
  c
}

// ---------------------------------------------------------------------------
// Implicit arguments

///|
fn add_pending(cxt : Cxt, m : Tm, ty : Val) -> Unit raise ElabError {
  let p : PendingInst = { cxt, meta: m, ty, }
  if !solve_instance(p, false) {
    st.pending.push(p)
  }
}

///|
/// What an attempt of the elaborator must leave as it was if it fails.
priv struct Attempt {
  metas : Int32
  pending : Array[PendingInst]
  type_defaults : Int32
  lifted : Int32
  later_checks : Int32
  run_effects : Int32
  lambda_effects : Int32
  prop_args : Int32
}

///|
fn start_attempt() -> Attempt {
  {
    metas: snapshot_metas(),
    pending: st.pending.copy(),
    type_defaults: st.type_defaults.length(),
    lifted: lifted.length(),
    later_checks: later_checks.length(),
    run_effects: run_effects.length(),
    lambda_effects: lambda_effects.length(),
    prop_args: prop_args.length(),
  }
}

///|
fn Attempt::undo(self : Attempt) -> Unit {
  restore_metas(self.metas)
  self.forget()
}

///|
/// Forget what the attempt did, but for the metavariables that it solved.
fn Attempt::forget(self : Attempt) -> Unit {
  st.pending.clear()
  st.pending.append(self.pending)
  st.type_defaults.truncate(self.type_defaults)
  lifted.truncate(self.lifted)
  later_checks.truncate(self.later_checks)
  run_effects.truncate(self.run_effects)
  lambda_effects.truncate(self.lambda_effects)
  prop_args.truncate(self.prop_args)
}

///|
/// Lemmas of the Prelude that only match on their proof argument: they hold
/// when the sides of the equation are errors.
let lax_lemmas : Array[String] = [
  "Id::sym", "Id::trans", "Id::cong", "Id::subst",
]

///|
/// Can the next implicit argument of `head` be an error? A lemma assumes that
/// its implicit arguments are values, and so does a match on a constructor
/// that takes one, and one on its other arguments, whose types mention the
/// parameters of the datatype. A datatype does not (see `is_type_con`), nor
/// `Refl`: a call that raises is equal to itself.
fn takes_errors(head : Tm) -> Bool {
  let (h, args) = flatten_app(head)
  match h {
    Global(n) =>
      match con_info(n) {
        Some(ci) => args.length() < ci.nparams && is_equation(ci.data)
        None =>
          data_info(n) is Some(_) ||
          (prelude_name(k_base(n)) is Some(m) && lax_lemmas.contains(m))
      }
    _ => false
  }
}

///|
/// The argument `t`, written or found, of `head`, which is implicit.
fn check_implicit_value(cxt : Cxt, head : Tm, t : Tm) -> Unit raise ElabError {
  // (a variable is a value: the program computes it before)
  if !(t is Var(_)) && !takes_errors(head) && may_raise(cxt.eval(t)) {
    cxt.fail(
      "an implicit argument is a value, but " +
      show_tm(cxt.names, t) +
      " may raise an error",
    )
  }
}

///|
/// A meta for an implicit argument of `head`.
fn implicit_meta(cxt : Cxt, head : Tm) -> Tm {
  let m = cxt.fresh_meta()
  if takes_errors(head) && m is InsertedMeta(k, _) {
    metas[k].lax = true
  }
  m
}

///|
/// Apply `t : ty` to fresh metas for its leading implicit arguments.
fn insert(cxt : Cxt, t : Tm, ty : Val) -> (Tm, Val) raise ElabError {
  let mut t = t
  let mut ty = ty
  while force(ty) is VPi(_, i, _, a, cl) && i != Expl {
    let m = implicit_meta(cxt, t)
    if i == Inst {
      add_pending(cxt, m, a)
    } else {
      note_row_arg(m, cl.body)
    }
    note_prop_arg(cxt, m, a)
    t = App(t, m, i)
    ty = inst(cl, cxt.eval(m))
  }
  (t, ty)
}

///|
fn infer_ins(cxt : Cxt, e : @parser.Expr) -> (Tm, Val) raise ElabError {
  let (t, ty) = infer(cxt, e)
  insert(cxt, t, ty)
}

// ---------------------------------------------------------------------------
// Types

///|
fn check_type(cxt : Cxt, e : @parser.Expr) -> Tm raise ElabError {
  check_type_sort(cxt, e).0
}

///|
/// Elaborate a type, returning whether it is a proposition.
fn check_type_sort(cxt : Cxt, e : @parser.Expr) -> (Tm, Bool) raise ElabError {
  let cxt = cxt.at(e.pos()).type_scope()
  // names in type position prefer types over constructors
  let (t, a) = match e {
    EVar(_, _) => {
      let (t, a, _) = infer_head(cxt, e, Some(VU(LAny)))
      insert(cxt, t, a)
    }
    EApp(_, f, i, x) => {
      let (t, a) = elab_app(cxt, f, i, x, Some(VU(LAny)))
      insert(cxt, t, a)
    }
    ELevels(_, EVar(_, _) as f, ls) => {
      let (t, a, _) = infer_head(cxt, f, Some(VU(LAny)))
      insert(cxt, with_levels(t, ls.map(level_of_expr)), a)
    }
    ETuple(_, es) => (tuple_type(cxt, es), VU(LAny))
    _ => infer_ins(cxt, e)
  }
  // the instances in it (`b.val() === 1`): the type is used to check terms
  // before the end of the declaration
  if !st.pending.is_empty() {
    solve_pending(false)
  }
  match force(a) {
    VU(_) => (t, false)
    VProp => (t, true)
    other => {
      cxt.unify(VU(LAny), other)
      (t, false)
    }
  }
}

///|
fn default_type_meta(cxt : Cxt) -> Tm {
  let m = cxt.fresh_meta()
  if m is InsertedMeta(id, mask) {
    st.type_defaults.push((id, mask.iter().filter(b => b).count()))
  }
  m
}

///|
/// Elaborate implicit binders `[x, y : A, M : Trait]`, returning the extended
/// context and the binders (name, icit, type).
fn elab_impl_binders(
  cxt : Cxt,
  bs : Array[@parser.Binder],
) -> (Cxt, Array[(String, Icit, Tm)]) raise ElabError {
  let mut c = cxt
  let out : Array[(String, Icit, Tm)] = []
  for b in bs {
    let c0 = c.at(b.pos)
    match b.ty {
      Some(t) if trait_bounds(c0, t) is Some(trs) => {
        // `T : Eq + Show`: T, then one instance argument per trait
        let info = st.traits.get(trs[0]).unwrap()
        out.push((b.name, Impl, info.kind))
        c = c.bind(b.name, c.eval(info.kind))
        for k = 0; k < trs.length(); k = k + 1 {
          let inst_ty = App(Global(trs[k]), Var(k), Expl)
          out.push((instance_prefix + b.name, Inst, inst_ty))
          c = c.bind(instance_prefix + b.name, c.eval(inst_ty))
        }
      }
      Some(t) => {
        let a = check_type(c0, t)
        out.push((b.name, Impl, a))
        c = c.bind(b.name, c.eval(a))
      }
      None => {
        let a = default_type_meta(c0)
        out.push((b.name, Impl, a))
        c = c.bind(b.name, c.eval(a))
      }
    }
  }
  (c, out)
}

///|
/// How the names of the instances that `[A : Tr]` takes begin. Constant (never
/// changed).
let instance_prefix : String = "_inst_"

///|
/// The name, in the body of a function, of the instance parameter `x` of its
/// type: operations find the handlers of a trait's method by their names.
fn instance_name_of(x : String) -> String {
  if x.has_prefix(cap_name("")) {
    x
  } else {
    instance_prefix + x
  }
}

///|
/// `Tr` or `Tr1 + Tr2 + ...` where every `Tr` is a trait.
fn trait_bounds(cxt : Cxt, e : @parser.Expr) -> Array[String]? raise ElabError {
  match e {
    // (a local name comes first)
    EVar(_, tr) =>
      if cxt.lookup(tr) is None && is_trait(cxt, tr) {
        Some([tr])
      } else {
        None
      }
    EBin(_, "+", a, b) =>
      match (trait_bounds(cxt, a), trait_bounds(cxt, b)) {
        (Some(x), Some(y)) => Some(concat(x, y))
        _ => None
      }
    _ => None
  }
}

///|
/// Elaborate explicit parameters `(x : A, B)`; `() ` is a single `Unit`
/// parameter.
fn elab_expl_binders(
  cxt : Cxt,
  bs : Array[@parser.Binder],
) -> (Cxt, Array[(String, Icit, Tm)]) raise ElabError {
  let mut c = cxt
  let out : Array[(String, Icit, Tm)] = []
  if bs.length() == 0 {
    out.push(("_", Expl, Global("Unit")))
    return (c.bind("_", VData("Unit", [])), out)
  }
  for b in bs {
    let c0 = c.at(b.pos)
    let a = match b.ty {
      Some(t) => check_type(c0, t)
      None => c0.fresh_meta()
    }
    let a = if b.kind is Optional {
      ensure(c0, "Option")
      App(Global("Option"), a, Impl)
    } else {
      a
    }
    out.push((b.name, Expl, a))
    c = c.bind(b.name, c.eval(a))
  }
  (c, out)
}

///|
fn pis(bs : Array[(String, Icit, Tm)], cod : Tm) -> Tm {
  let mut t = cod
  let mut first_expl = 0
  for k = 0; k < bs.length(); k = k + 1 {
    if bs[k].1 == Expl {
      first_expl = k
      break
    }
  }
  for k = bs.length() - 1; k >= 0; k = k - 1 {
    let (x, i, a) = bs[k]
    t = Pi(x, i, i == Expl && k == first_expl, a, t)
  }
  t
}

///|
fn lams(bs : Array[(String, Icit, Tm)], body : Tm) -> Tm {
  let mut t = body
  let mut first_expl = 0
  for k = 0; k < bs.length(); k = k + 1 {
    if bs[k].1 == Expl {
      first_expl = k
      break
    }
  }
  for k = bs.length() - 1; k >= 0; k = k - 1 {
    let (x, i, _) = bs[k]
    t = Lam(x, i, i == Expl && k == first_expl, t)
  }
  t
}

///|
fn infer_pi(
  cxt : Cxt,
  impls : Array[@parser.Binder],
  expl : Array[@parser.Binder]?,
  cod : @parser.Expr,
  raises : @parser.Expr?,
) -> (Tm, Val) raise ElabError {
  let (c1, bs1) = elab_impl_binders(cxt, impls)
  let (c2, bs2) = match expl {
    Some(bs) => elab_expl_binders(c1, bs)
    None => (c1, [])
  }
  let (ct, is_prop) = check_type_sort(c2, cod)
  let ct = raising_cod(c2, ct, is_prop, raises)
  (pis(concat(bs1, bs2), ct), if is_prop { VProp } else { VU(LAny) })
}

///|
/// Is the surface effect `r` no effect for a proof: no operations, no
/// errors, at most an effect variable?
fn pure_effects(r : @parser.Expr) -> Bool {
  match r {
    EApp(_, EVar(_, "%Effs"), Some([row, EVar(_, "%NoRaise")]), _) => {
      let (items, tail) = row_exprs(row)
      items.is_empty() &&
      (
        tail is EVar(_, "%RowNil") ||
        (tail is EVar(_, x) && x.get_char(0) is Some('a'..<='z'))
      )
    }
    _ => false
  }
}

///|
/// The codomain `ct` of a function type, with its errors. A proof cannot
/// raise: proofs are erased, and the error would be lost at run time.
fn raising_cod(
  cxt : Cxt,
  ct : Tm,
  is_prop : Bool,
  raises : @parser.Expr?,
) -> Tm raise ElabError {
  match raises {
    // a function returning a proof performs no effects: `!pure`, and the
    // effect variable added to a callback (effects.mbt), say nothing
    Some(r) if is_prop && pure_effects(r) => ct
    Some(r) => {
      if is_prop {
        let what = if r is EApp(_, EVar(_, "%Effs"), _, _) {
          "have effects"
        } else {
          "raise errors"
        }
        cxt
        .at(r.pos())
        .fail(
          "a function that returns a proof cannot " +
          what +
          " (proofs are erased at run time)",
        )
      }
      match check_type(cxt, r) {
        // `!pure` says nothing more
        App(App(Global("%Effs"), Global("%RowNil"), _), Global("%NoRaise"), _) =>
          ct
        r => Raises(ct, r)
      }
    }
    None => ct
  }
}

// ---------------------------------------------------------------------------
// Checking

///|
/// A `Nat` literal: `S(…S(Z))`, or `int_to_nat(n)` for a large one, which
/// is unfolded one `S` at a time, only as far as needed (`b > 1000000` does
/// not build a million constructors; at run time it is a `BigInt`).
fn nat_tm(n : Int32) -> Tm {
  if n > 64 && prelude_nat.val && globals.contains(prelude_fn("int_to_nat")) {
    return App(Global(prelude_fn("int_to_nat")), Lit(LInt(n)), Expl)
  }
  let mut t = Global("Nat::Z")
  for _ in 0..<n {
    t = App(Global("Nat::S"), t, Expl)
  }
  t
}

///|
pub fn check(cxt0 : Cxt, e : @parser.Expr, ty0 : Val) -> Tm raise ElabError {
  if sugar(e) is Some(e2) {
    return check(cxt0, e2, ty0)
  }
  let cxt = cxt0.at(e.pos())
  let ty = force(ty0)
  match (e, ty) {
    (ELam(_, impls, ps, ret, body), _) =>
      in_lambda(() => check_lam(cxt, impls, ps, ret, body, ty))
    (EHole(_), _) => cxt.fresh_meta()
    // cubical type theory (elab_cubical.mbt)
    (EBin(_, "&&" | "||" as op, a, b), VData("%I", _)) =>
      interval_bin(cxt, op, check(cxt, a, interval()), b).0
    (EUn(_, "!", a), VData("%I", _)) =>
      prim("%ineg", [check(cxt, a, interval())])
    (ESys(_, _) | EArray(_, []), VPi(_, Expl, _, dom, cl)) if force(dom)
      is VData("%IsOne", [(phi, _)]) =>
      check_partial(cxt, e, phi, o => inst(cl, o))
    (ESys(_, _), _) =>
      cxt.fail(
        "a system `[i = i0 => u, ..]` is a partial element, not an element of " +
        cxt.show(ty),
      )
    (
      EVar(_, _)
      | EApp(_, _, _, _)
      | EField(_, _, _)
      | EMethod(_, _, _, _, _),
      VPi(_, i, _, _, _),
    ) if i != Expl => {
      // A term whose type is itself implicitly quantified is used as is
      // (e.g. `Option` against `[T] -> Type`); otherwise insert implicit
      // lambdas around it.
      let (t, aty) = match e {
        EVar(_, _) => {
          let (t, aty, _) = infer_head(cxt, e, None)
          (as_function(cxt, t, aty), aty)
        }
        _ => infer(cxt, e)
      }
      match force(aty) {
        VPi(_, j, _, _, _) if j != Expl => fit(cxt, t, aty, ty)
        _ => {
          let mut c = cxt
          let mut cur = ty
          let wrap : Array[(String, Icit, Tm)] = []
          while force(cur) is VPi(x, i, _, a, cl) && i != Expl {
            let v = v_var(c.lvl)
            c = c.bind("?" + x, a)
            wrap.push((x, i, Global("?")))
            cur = inst(cl, v)
          }
          let (t2, aty2) = insert_until(
            c,
            tm_shift(t, wrap.length(), 0),
            aty,
            cur,
          )
          c.unify(cur, aty2)
          wrap_lams(wrap.map(w => (w.0, w.1, false)), t2)
        }
      }
    }
    (_, VPi(x, i, _, a, cl)) if i != Expl => {
      let v = v_var(cxt.lvl)
      let name = if i == Inst { instance_name_of(x) } else { "?" + x }
      let c2 = cxt.bind(name, a)
      Lam(x, i, false, check(c2, e, inst(cl, v)))
    }
    // `{}` where a map is expected: the empty map
    (EBlock(p, []), VData("Map" | "HashMap" as m, _)) =>
      check(cxt, EApp(p, EVar(p, m + "::new"), None, Some([])), ty)
    // `{ k: v }` where a `HashMap` is expected
    (EApp(p, EVar(q, "Map::from_array"), None, Some(xs)), VData("HashMap", _)) =>
      check(cxt, EApp(p, EVar(q, "HashMap::from_array"), None, Some(xs)), ty)
    (EBlock(_, stmts), _) => check_block(cxt, stmts, Some(ty)).0
    (EIf(_, c, t, el), _) => {
      let tc = check(cxt, c, bool_ty())
      let tt = check_under_slot(cxt, t, ty, bool_ty(), VLit(LBool(true)))
      let te = match el {
        Some(x) => check_under_slot(cxt, x, ty, bool_ty(), VLit(LBool(false)))
        None => {
          cxt.unify(ty, VData("Unit", []))
          Lit(LUnit)
        }
      }
      if_tm(tc, tt, te)
    }
    (EMatch(_, scr, ret, arms), _) =>
      elab_match(cxt, scr, ret, arms, Some(ty)).0
    (ELit(_, LInt(n)), VData("Nat", [])) =>
      if n < 0 {
        cxt.fail("negative natural number")
      } else {
        for c in ["Nat::Z", "Nat::S"] {
          ensure(cxt, c)
          let fields = if c == "Nat::Z" { 0 } else { 1 }
          if !(con_info(c) is Some({ nargs, .. }) && nargs == fields) {
            cxt.fail(
              "the number " +
              n.to_string() +
              " is made of the constructors Z and S, which the type Nat of this package does not have",
            )
          }
        }
        nat_tm(n)
      }
    (EStruct(_, fields), _) => elab_struct(cxt, fields, Some(ty)).0
    // `1 + 1 : Nat`: the expected type determines the left operand
    (EBin(_, "+" | "-" | "*" | "/" | "%" as op, a, b), VData(h, _)) if h !=
      "Int" &&
      a is ELit(_, LInt(_)) => {
      let ta = check(cxt, a, ty)
      let (t, aty) = elab_method(cxt, ta, ty, op_method(op), None, [AE(b)])
      fit(cxt, t, aty, ty)
    }
    (EArray(_, es), VData("Array", [(a, _)])) =>
      ArrayLit(es.map(x => check(cxt, x, a)))
    (ETuple(_, es), VU(_)) => tuple_type(cxt, es)
    (ETuple(_, es), _) => elab_tuple(cxt, es, Some(ty)).0
    (EApp(_, f, i, x), _) => {
      // against `&Tr`, the application has its own type (`Some(3)`)
      let to_dyn = ty is VData(d, []) && d.has_prefix("&")
      let (t, aty) = elab_app(
        cxt,
        f,
        i,
        x,
        if to_dyn {
          None
        } else {
          Some(ty)
        },
      )
      let (t, aty) = insert_until(cxt, t, aty, ty)
      match pack_dyn(cxt, t, aty, ty) {
        Some(packed) => packed
        None => fit(cxt, t, aty, ty)
      }
    }
    (EVar(_, _), _) => {
      let (t, aty, _) = infer_head(cxt, e, Some(ty))
      let (t, aty) = insert_until(cxt, t, aty, ty)
      match pack_dyn(cxt, t, aty, ty) {
        Some(packed) => packed
        None => fit(cxt, as_function(cxt, t, aty), aty, ty)
      }
    }
    (ERaise(_, x), _) => elab_raise(cxt, x)
    (EReturn(_, x), _) => elab_return(cxt, x)
    (EBreak(_, Some(l), _), _) | (EContinue(_, Some(l), _), _) if l !=
      leave_loop => cxt.fail("no enclosing loop has the label " + l + "~")
    (EBreak(_, None, Some(_)), _) =>
      cxt.fail("`break` with a value can only leave a `for`, `while` or `loop`")
    (EContinue(_, None, [_, ..]), _) =>
      cxt.fail(
        "`continue` with values can only be used in a `loop`, or in a `for` with as many variables",
      )
    (EBreak(_, _, _), _) | (EContinue(_, _, _), _) => {
      if !cxt.in_loop {
        cxt.fail("break/continue outside of a loop")
      }
      note_run_effect(cxt, Breaks)
      if e is EBreak(_, _, _) {
        Break
      } else {
        Continue
      }
    }
    (ELoop(p, label, args, arms), _) =>
      check(cxt, rewrite_loop_expr(p, label, args, arms), ty)
    (ETry(_, body, arms, _), _) => elab_try(cxt, body, arms, Some(ty)).0
    (EMonad(_, b), _) => check(cxt, desugar_monad(b), ty)
    (EProof(_, tacs), _) => run_tactics(cxt, tacs, ty)
    (EUnfold(_, names, b), _) =>
      with_extra_unfolding(cxt, names, () => (check(cxt, b, ty), ty)).0
    _ => {
      let (t, aty) = infer(cxt, e)
      let (t, aty) = insert_until(cxt, t, aty, ty)
      match pack_dyn(cxt, t, aty, ty) {
        Some(packed) => packed
        None => fit(cxt, t, aty, ty)
      }
    }
  }
}

///|
/// `t`, of the type `aty`, as an element of `ty`. The types have to be the
/// same, but a function that raises errors of one type can be used where any
/// error may be raised: `(x) => t(x)`.
fn fit(cxt : Cxt, t : Tm, aty : Val, ty : Val) -> Tm raise ElabError {
  let binders : Array[(String, Icit, Bool)] = []
  let mut a = force(aty)
  let mut b = force(ty)
  let mut lvl = cxt.lvl
  while a is VPi(_, Expl, _, _, c1) && b is VPi(x, Expl, g, _, c2) {
    binders.push((x, Expl, g))
    a = force(inst(c1, v_var(lvl)))
    b = force(inst(c2, v_var(lvl)))
    lvl = lvl + 1
  }
  guard !binders.is_empty() &&
    a is VRaises(_, e1) &&
    b is VRaises(_, e2) &&
    effect_of(e2).1 is Some(any) &&
    force(any) is VData("Error", _) &&
    force(e1) is VData(d, _) &&
    d != "Error" &&
    data_info(d) is Some({ is_error: true, .. }) else {
    cxt.unify(ty, aty)
    return t
  }
  fn widen(v : Val, n : Int32) -> Val {
    match force(v) {
      VPi(x, i, g, dom, cl) if n > 0 =>
        VPi(x, i, g, dom, native(u => widen(inst(cl, u), n - 1)))
      VRaises(r, _) => VRaises(r, VData("Error", []))
      v => v
    }
  }

  let n = binders.length()
  cxt.unify(ty, widen(aty, n))
  // (`t` is evaluated once)
  let atom = t is (Var(_) | Global(_))
  let mut body = if atom { tm_shift(t, n, 0) } else { Var(n) }
  for k in 0..<n {
    body = App(body, Var(n - 1 - k), Expl)
  }
  let f = wrap_lams(binders, body)
  if atom {
    f
  } else {
    Let("f", cxt.quote(aty), t, f)
  }
}

///|
fn check_lam(
  cxt0 : Cxt,
  impls : Array[@parser.Binder],
  ps : Array[@parser.Binder],
  ret : @parser.Expr?,
  body : @parser.Expr,
  ty0 : Val,
) -> Tm raise ElabError {
  reject_tagged(cxt0, ps)
  let mut cxt = cxt0
  let mut ty = force(ty0)
  if ty is VFlex(_, _) {
    let (_, lty) = infer_lam_type(cxt, impls, ps, ret)
    cxt.unify(ty, lty)
    ty = force(ty)
  }
  let wrap : Array[(String, Icit, Tm)] = []
  let mut k = 0
  while ty is VPi(x, i, _, a, cl) && i != Expl {
    let name = if i == Inst {
      instance_name_of(x)
    } else if k < impls.length() {
      let b = impls[k]
      k = k + 1
      match b.ty {
        Some(t) => cxt.unify(cxt.eval(check_type(cxt.at(b.pos), t)), a)
        None => ()
      }
      b.name
    } else {
      "?" + x
    }
    let v = v_var(cxt.lvl)
    cxt = cxt.bind(name, a)
    wrap.push((name, i, Global("?")))
    ty = force(inst(cl, v))
  }
  if k < impls.length() {
    cxt.fail("too many implicit parameters for " + cxt.show(ty0))
  }
  match ty {
    VData("%PathP", [(a, _), (x, _), (y, _)]) =>
      return lams(wrap, check_path_lam(cxt, ps, ret, body, a, x, y))
    // a partial element is checked where its face is true
    VPi(_, Expl, _, dom, cl) if ps.length() == 1 &&
      force(dom) is VData("%IsOne", [(phi, _)]) =>
      return lams(
        wrap,
        check_partial(cxt, ELam(cxt.pos, [], ps, ret, body), phi, o => {
          inst(cl, o)
        }),
      )
    _ => ()
  }
  let n = group_size(ty, cxt.lvl)
  let ps = if ps.length() == 0 {
    [
      ({ pos: cxt.pos, name: "_", ty: None, kind: Positional, } : @parser.Binder),
    ]
  } else {
    ps
  }
  if n != ps.length() {
    cxt.fail(
      "this function takes " +
      ps.length().to_string() +
      " parameter(s) but the expected type is " +
      cxt0.show(ty0),
    )
  }
  for p in ps {
    match ty {
      VPi(_, _, _, a, cl) => {
        match p.ty {
          Some(t) => cxt.unify(cxt.eval(check_type(cxt.at(p.pos), t)), a)
          None => ()
        }
        let v = v_var(cxt.lvl)
        cxt = cxt.bind(p.name, a)
        wrap.push((p.name, Expl, Global("?")))
        ty = force(inst(cl, v))
      }
      _ => cxt.fail("not a function type")
    }
  }
  match ret {
    Some(r) => cxt.unify(cxt.eval(check_type(cxt, r)), ty)
    None => ()
  }
  let (body_ty, err_ty, can_async) = body_effects(ty)
  let can_raise = err_ty is Some(_)
  // a handler arm performs its effects where the handler is (effects.mbt)
  let bc = if cxt.arm_lams {
    {
      ..cxt,
      can_raise,
      err_ty,
      raised: None,
      can_async,
      ret_ty: Some(body_ty),
      in_loop: false,
      arm_lams: false,
      in_fun: true,
      in_fun_arm: true,
      splice_note: "",
    }
  } else {
    {
      ..cxt,
      in_fun: true,
      can_raise,
      err_ty,
      raised: None,
      can_async,
      ret_ty: Some(body_ty),
      in_loop: false,
      eff_row: codomain_row(ty),
      handled: [],
      in_fun_arm: false,
      splice_note: "",
    }
  }
  let tb = check_body(bc, body, body_ty)
  // a body with `ctl` effects is translated (ctl.mbt)
  let tb = if cxt.arm_lams { tb } else { mark_body(bc, tb, codomain_row(ty)) }
  lams(wrap, tb)
}

///|
/// As in MoonBit, only top-level functions have tagged parameters.
fn reject_tagged(cxt : Cxt, ps : Array[@parser.Binder]) -> Unit raise ElabError {
  for p in ps {
    if !(p.kind is Positional) {
      cxt
      .at(p.pos)
      .fail("only top-level functions can have labelled parameters")
    }
  }
}

///|
fn infer_lam_type(
  cxt : Cxt,
  impls : Array[@parser.Binder],
  ps : Array[@parser.Binder],
  ret : @parser.Expr?,
  row~ : Tm? = None,
) -> (Tm, Val) raise ElabError {
  reject_tagged(cxt, ps)
  let (c1, bs1) = elab_impl_binders(cxt, impls)
  let (c2, bs2) = elab_expl_binders(c1, ps)
  let r = match ret {
    Some(r) => check_type(c2, r)
    None => c2.fresh_meta()
  }
  let r = match row {
    Some(m) if !(r is Raises(_, _)) =>
      Raises(
        r,
        App(
          App(
            Global("%Effs"),
            tm_shift(m, bs1.length() + bs2.length(), 0),
            Impl,
          ),
          Global("%NoRaise"),
          Impl,
        ),
      )
    _ => r
  }
  let t = pis(concat(bs1, bs2), r)
  (t, cxt.eval(t))
}

///|
/// The type of an inferred lambda once its body is checked: without its effect
/// row, if that is empty. (`row` is found then, unless the lambda says itself
/// which effects it has.)
fn infer_lam_type_again(
  cxt : Cxt,
  impls : Array[@parser.Binder],
  ps : Array[@parser.Binder],
  ty : Val,
  row : Tm,
) -> (Tm, Val) {
  ignore(impls)
  ignore(ps)
  let r = force(cxt.eval(row))
  if r is VFlex(_, _) {
    cxt.unify(r, VData("%RowNil", [])) catch {
      _ => ()
    }
  }
  let t = drop_empty_row(cxt.quote(ty))
  (t, cxt.eval(t))
}

///|
fn drop_empty_row(t : Tm) -> Tm {
  match t {
    Pi(x, i, g, a, b) => Pi(x, i, g, a, drop_empty_row(b))
    Raises(
      r,
      App(App(Global("%Effs"), Global("%RowNil"), _), Global("%NoRaise"), _)
    ) => r
    _ => t
  }
}

// ---------------------------------------------------------------------------
// Inference

///|
pub fn infer(cxt0 : Cxt, e : @parser.Expr) -> (Tm, Val) raise ElabError {
  let (t, ty) = infer_expr(cxt0, e)
  (k_annotate(cxt0, t, ty), ty)
}

///|
fn infer_expr(cxt0 : Cxt, e : @parser.Expr) -> (Tm, Val) raise ElabError {
  if sugar(e) is Some(e2) {
    return infer(cxt0, e2)
  }
  let cxt = cxt0.at(e.pos())
  match e {
    EVar(_, _) => {
      let (t, ty, _) = infer_head(cxt, e, None)
      (as_function(cxt, t, ty), ty)
    }
    EHole(_) => {
      let a = cxt.fresh_meta()
      (cxt.fresh_meta(), cxt.eval(a))
    }
    // (the Prelude is written without levels: they are inferred)
    EType(_) =>
      (
        U(
          if checking_prelude.val && !loading_imports.val {
            LAny
          } else {
            level_zero
          },
        ),
        VU(LAny),
      )
    ETypeAt(_, l) => (U(level_of_expr(l)), VU(LAny))
    ELevels(_, f, ls) => {
      let (t, a) = infer(cxt, f)
      (with_levels(t, ls.map(level_of_expr)), a)
    }
    EProp(_) => (PropU, VU(LAny))
    ELit(_, l) => (Lit(l), lit_type(l))
    EInterp(_, parts) => {
      let mut acc : @parser.Expr = ELit(cxt.pos, LStr(""))
      for p in parts {
        let x : @parser.Expr = match p {
          IStr(s) => ELit(cxt.pos, LStr(s))
          IExpr(x) => EMethod(x.pos(), x, "to_string", None, [])
        }
        acc = EBin(cxt.pos, "+", acc, x)
      }
      infer(cxt, acc)
    }
    EApp(_, f, i, x) => elab_app(cxt, f, i, x, None)
    EPi(_, impls, expl, cod, raises) => infer_pi(cxt, impls, expl, cod, raises)
    ELam(_, impls, ps, ret, _) => {
      // the effects of the body are found while checking it: a row meta,
      // left out of the type if the body has none (see effects.mbt)
      let row = cxt.fresh_meta()
      let (_, ty) = infer_lam_type(cxt, impls, ps, ret, row=Some(row))
      let t = check(cxt, e, ty)
      let (_, ty2) = infer_lam_type_again(cxt, impls, ps, ty, row)
      (t, ty2)
    }
    EBlock(_, stmts) => check_block(cxt, stmts, None)
    EIf(_, c, t, el) =>
      match el {
        Some(x) => {
          let tc = check(cxt, c, bool_ty())
          let (tt, ty) = infer_ins(
            cxt.define_local("_", bool_ty(), VLit(LBool(true))),
            t,
          )
          let te = check_under_slot(cxt, x, ty, bool_ty(), VLit(LBool(false)))
          (if_tm(tc, tt, te), ty)
        }
        None => {
          let unit = VData("Unit", [])
          (check(cxt, e, unit), unit)
        }
      }
    EMatch(_, scr, ret, arms) => elab_match(cxt, scr, ret, arms, None)
    EAnn(_, x, t) => {
      let a = cxt.eval(check_type(cxt, t))
      (check(cxt, x, a), a)
    }
    EField(p, x, f) => {
      let (t, ty) = infer_arg(cxt, x)
      elab_field(cxt, t, ty, f, at=p)
    }
    EMethod(p, x, m, i, args) => {
      let (t, ty) = infer_arg(cxt, x)
      elab_method(cxt, t, ty, m, i, args.map(x => AE(x)), at=p)
    }
    EBin(_, op, a, b) => infer_bin(cxt, op, a, b)
    EUn(p, "&", EVar(_, tr)) => {
      let c = cxt.at(p)
      ensure(c, tr)
      if !st.traits.contains(tr) {
        c.fail(tr + " is not a trait")
      }
      ensure_dyn(c, tr)
      (Global(dyn_name(tr)), VU(LAny))
    }
    EUn(_, "-", x) => {
      let (t, ty) = infer_arg(cxt, x)
      elab_method(cxt, t, ty, "op_neg", None, [])
    }
    EUn(_, "!", x) if cubical() => {
      let (t, ty) = infer_ins(cxt, x)
      if is_interval(ty) {
        (prim("%ineg", [t]), ty)
      } else {
        cxt.unify(bool_ty(), ty)
        (if_tm(t, Lit(LBool(false)), Lit(LBool(true))), ty)
      }
    }
    ESys(_, _) =>
      cxt.fail("a system `[i = i0 => u, ..]` needs a type annotation")
    EUn(_, _, x) => {
      let t = check(cxt, x, bool_ty())
      (if_tm(t, Lit(LBool(false)), Lit(LBool(true))), bool_ty())
    }
    ETuple(_, es) => elab_tuple(cxt, es, None)
    EArray(_, es) => {
      let a = if es.length() == 0 {
        cxt.eval(cxt.fresh_meta())
      } else {
        infer_ins(cxt, es[0]).1
      }
      let ts = es.map(x => check(cxt, x, a))
      (ArrayLit(ts), VData("Array", [(a, Impl)]))
    }
    EStruct(_, fields) => elab_struct(cxt, fields, None)
    ETry(_, body, arms, _) => elab_try(cxt, body, arms, None)
    ETryQ(_, x) => {
      let (t, ty) = infer_ins({ ..cxt, can_raise: true, raised: Some([]), }, x)
      let err = VData("Error", [])
      let res_ty = VData("Result", [(ty, Impl), (err, Impl)])
      ensure(cxt, "Result::Ok")
      let ok = apps(Global("Result::Ok"), [
        (cxt.quote(ty), Impl),
        (Global("Error"), Impl),
        (t, Expl),
      ])
      let errv = apps(Global("Result::Err"), [
        (quote(cxt.lvl + 1, ty), Impl),
        (Global("Error"), Impl),
        (Var(0), Expl),
      ])
      (Try(ok, [{ pats: [CPVar("e")], cond: None, body: errv, }]), res_ty)
    }
    EPerform(p, op, args) => elab_perform(cxt, p, op, args)
    ERaise(_, _)
    | EReturn(_, _)
    | EBreak(_, _, _)
    | EContinue(_, _, _)
    | EProof(_, _)
    | EMonad(_, _) => {
      let a = cxt.eval(cxt.fresh_meta())
      (check(cxt, e, a), a)
    }
    EUnfold(_, names, b) =>
      with_extra_unfolding(cxt, names, () => infer(cxt, b))
    EBind(_, _) => cxt.fail("`<-` can only be used inside a monad block")
    ETagged(_, x, _, _) =>
      cxt.fail("labelled argument " + x + "= can only appear in a call")
    ERange(_, _, _, _) => cxt.fail("a range can only be used in a for loop")
    // handled by `sugar`
    EIs(_, _, _) => cxt.fail("unexpected pattern test")
    ELoop(p, label, args, arms) =>
      infer(cxt, rewrite_loop_expr(p, label, args, arms))
    EEff(_, t, eff) =>
      (Raises(check_type(cxt, t), check_type(cxt, eff)), VU(LAny))
  }
}

///|
fn elab_raise(cxt : Cxt, x : @parser.Expr) -> Tm raise ElabError {
  let (t, ty) = infer_ins(cxt, x)
  match force(ty) {
    VData(d, _) if d == "Error" || (data_info(d) is Some(di) && di.is_error) =>
      ()
    _ => cxt.fail("only errors can be raised, not " + cxt.show(ty))
  }
  // a lambda whose type is inferred gets the errors in its row
  note_run_effect(cxt, Performs(exn_item(any_val()), false))
  if cxt.can_raise {
    if !cxt.errors_are_values() {
      note_error(cxt, ty)
    }
  } else {
    let (_, tail) = row_flat(cxt.eff_row)
    if tail is VFlex(_, _) {
      require_effect(cxt, exn_item(ty))
    } else if !cxt.errors_are_values() {
      cxt.fail("`raise` outside of a function declared with `raise`")
    }
  }
  // in a type: the error as a value (a `try` of the type catches it)
  if cxt.in_type {
    App(Global("%raise"), t, Expl)
  } else {
    Raise(t)
  }
}

///|
fn elab_return(cxt : Cxt, x : @parser.Expr?) -> Tm raise ElabError {
  match cxt.ret_ty {
    None => cxt.fail("`return` outside of a function")
    Some(_) if cxt.in_fun_arm =>
      cxt.fail(
        "the arm of a tail-resumptive operation ends with `resume`, it cannot `return`\nhint: declare the operation with `ctl`",
      )
    Some(r) => {
      if !is_prop_type(cxt.ltypes(), r) {
        note_run_effect(cxt, Returns)
      }
      match x {
        Some(x) => Return(check(cxt, x, r))
        None => {
          cxt.unify(r, VData("Unit", []))
          Return(Lit(LUnit))
        }
      }
    }
  }
}

///|
fn elab_field(
  cxt : Cxt,
  t : Tm,
  ty : Val,
  f : String,
  at? : Pos,
  raw~ : Bool = false,
) -> (Tm, Val) raise ElabError {
  match head_name(ty) {
    Some(d) =>
      match data_info(d) {
        Some({ fields: Some(fs), .. }) if fs.contains("_" + f) || fs.contains(f) => {
          let fname = if fs.contains(f) { f } else { "_" + f }
          let name = d + "::" + fname
          if at is Some(p) {
            record_global(p, f, name)
          }
          let g = global_entry(cxt, name)
          let (pt, pty) = app_core(
            cxt,
            Global(name),
            g.vty,
            0,
            None,
            Some([AV(t, ty)]),
          )
          // a mutable field: the content of its box
          if mut_fields.contains(name) && !raw {
            elab_method(cxt, pt, pty, "op_get", None, [
              AV(Lit(LInt(0)), VData("Int", [])),
            ])
          } else {
            (pt, pty)
          }
        }
        _ => cxt.fail("type " + cxt.show(ty) + " has no field " + f)
      }
    None => cxt.fail("cannot access field " + f + " of " + cxt.show(ty))
  }
}

///|
/// The tuple type `(A, B, ..)`.
fn tuple_type(cxt : Cxt, es : Array[@parser.Expr]) -> Tm raise ElabError {
  let name = "Tuple" + es.length().to_string()
  ensure(cxt, name)
  if !globals.contains(name) {
    cxt.fail("tuples of size " + es.length().to_string() + " are not supported")
  }
  apps(Global(name), es.map(e => (check_type(cxt, e), Impl)))
}

///|
fn elab_tuple(
  cxt : Cxt,
  es : Array[@parser.Expr],
  expected : Val?,
) -> (Tm, Val) raise ElabError {
  let name = "Tuple" + es.length().to_string()
  if !globals.contains(name) && !st.thunks.contains(name) {
    cxt.fail("tuples of size " + es.length().to_string() + " are not supported")
  }
  let (t, ty) = con_for(cxt, name + "::mk", expected)
  let (t, ty) = app_core(cxt, t, ty, 0, None, Some(es.map(x => AE(x))))
  match expected {
    Some(e) => cxt.unify(e, ty)
    None => ()
  }
  (t, ty)
}

///|
fn elab_struct(
  cxt : Cxt,
  fields : Array[(String, @parser.Expr)],
  expected : Val?,
) -> (Tm, Val) raise ElabError {
  // `{ ..base, x: e }`: the other fields are those of `base`
  match fields {
    [("..", base), .. given] => {
      let (tb, tyb) = infer_ins(cxt, base)
      let d = match head_name(tyb) {
        Some(d) if data_info(d) is Some({ fields: Some(_), .. }) => d
        _ => cxt.fail("`..` needs a struct, not " + cxt.show(tyb))
      }
      let fs = data_info(d).unwrap().fields.unwrap()
      let tmp = fresh_name_gen("__base")
      let c2 = cxt.define_local(tmp, tyb, cxt.eval(tb))
      let p = cxt.pos
      // (the given ones first, in their order)
      let all = given.to_owned()
      for f in fs {
        if !given.iter().any(x => x.0 == f) {
          all.push((f, @parser.EField(p, EVar(p, tmp), f)))
        }
      }
      let (t, ty) = elab_struct(c2, all, Some(tyb))
      match expected {
        Some(e) => cxt.unify(e, ty)
        None => ()
      }
      return (Let(tmp, cxt.quote(tyb), tb, t), ty)
    }
    _ => ()
  }
  let names = fields.map(f => f.0)
  let d = match expected.bind(head_name) {
    Some(d) if data_info(d) is Some({ fields: Some(_), .. }) => d
    _ => {
      let mut found : String? = None
      for name, g in globals {
        if g.kind is GData({ fields: Some(fs), is_trait: false, .. }) &&
          fs.length() == names.length() &&
          names.iter().all(n => fs.contains(n)) {
          found = Some(name)
        }
      }
      match found {
        Some(d) => d
        None => cxt.fail("no struct with fields " + names.join(", "))
      }
    }
  }
  let fs = data_info(d).unwrap().fields.unwrap()
  let args : Array[Arg] = []
  for f in fs {
    match fields.iter().find_first(x => x.0 == f) {
      // a mutable field gets a new box
      Some((_, e)) if mut_fields.contains(d + "::" + f) =>
        args.push(AE(EArray(e.pos(), [e])))
      Some((_, e)) => args.push(AE(e))
      None => cxt.fail("missing field " + f)
    }
  }
  for f in names {
    if !fs.contains(f) {
      cxt.fail("struct " + d + " has no field " + f)
    }
  }
  let con = d + "::mk"
  check_constructible(cxt, con)
  let (t, ty) = con_for(cxt, con, expected)
  // (the fields are computed as they are written)
  let order : Array[Int32] = []
  for f in names {
    match fs.search(f) {
      Some(k) if !order.contains(k) => order.push(k)
      _ => ()
    }
  }
  let (t, ty) = app_core(cxt, t, ty, 0, None, Some(args), order~)
  match expected {
    Some(e) => cxt.unify(e, ty)
    None => ()
  }
  (t, ty)
}

///|
/// The constructor `con`, applied to parameters (new metavariables), and its
/// type. The result type is unified with the expected type first, so that the
/// fields see the parameters.
fn con_for(
  cxt : Cxt,
  con : String,
  expected : Val?,
) -> (Tm, Val) raise ElabError {
  let g = global_entry(cxt, con)
  let np = nparams_of(con)
  let mut t = Global(con)
  let mut ty = g.vty
  for _ in 0..<np {
    match force(ty) {
      VPi(_, i, _, _, cl) => {
        let m = cxt.fresh_meta()
        t = App(t, m, i)
        ty = inst(cl, cxt.eval(m))
      }
      _ => ()
    }
  }
  match expected {
    // (nothing is known of it; an instance would be looked for too early)
    Some(e) if force(e) is VFlex(_, _) => ()
    Some(e) => {
      let mut res = ty
      let mut l = cxt.lvl
      while force(res) is VPi(_, _, _, _, cl) {
        res = inst(cl, v_var(l))
        l = l + 1
      }
      // only unify parameters when the field types do not depend on fields
      if l == cxt.lvl || !occurs_any(l, cxt.lvl, res) {
        ignore(cxt.try_unify(e, res))
      }
    }
    None => ()
  }
  (t, ty)
}

///|
/// Does `v` mention a variable at a level in `[lo, hi)`?
fn occurs_any(hi : Int32, lo : Int32, v : Val) -> Bool {
  for x = lo; x < hi; x = x + 1 {
    if occurs(hi, x, v) {
      return true
    }
  }
  false
}

///|
/// Implicit arguments that must be propositions (`[A : Prop]`), checked
/// once their metas are solved (unification alone could solve them with
/// any type).
let prop_args : Array[(Cxt, Tm)] = @percheck.array()

///|
fn note_prop_arg(cxt : Cxt, arg : Tm, dom : Val) -> Unit {
  if force(dom) is VProp {
    prop_args.push((cxt, arg))
  }
}

///|
fn check_prop_args() -> Unit raise ElabError {
  let todo = prop_args.copy()
  prop_args.clear()
  for x in todo {
    let (cxt, arg) = x
    let v = force(cxt.eval(arg))
    if !(v is VFlex(_, _)) && !is_prop_type(cxt.ltypes(), v) {
      cxt.fail("expected a proposition (a type in Prop), got " + cxt.show(v))
    }
  }
}

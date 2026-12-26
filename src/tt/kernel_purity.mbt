///|
/// Values that are only known when the program runs (doc/mbtpp/safe.md). A
/// `let mut` variable, `xs[i]`, a call that performs an effect give another
/// value each time, but the type checker computes with equations: a proof of
/// `x === x`, where the left `x` is read before an assignment and the right
/// one after it, becomes a proof of `0 === 1` when the function that makes it
/// is run. (Effects, substitution and dependent elimination are not
/// consistent together: Pédrot and Tabareau, "The fire triangle".)
///
/// With the check `purity`, types get such a value as an unknown constant, a
/// new one each time (`k_value`), as if each were bound by a `let` first: the
/// order in which a program runs is respected. What a type says about `x`
/// itself is then about no value that the program reads.
///
/// The type of a closure does not say that it reads or assigns variables, so
/// its calls look pure. A definition that makes such a closure is not
/// computed by the type checker (`Purity`); nor in a splice, if the closure
/// uses arrays (outside of splices, code with arrays is
/// never computed, see exec.mbt).

///|
/// What the term being checked does when it runs.
priv struct KRun {
  /// Its value is only known then.
  mut unknown : Bool
  /// It makes a closure that shares a `let mut` variable.
  mut captures : Bool
  /// It makes a closure that uses arrays or mutable fields.
  mut reads : Bool
  /// It makes a closure that calls the methods of an instance that the
  /// definition being checked is given.
  mut open : Bool
  /// What may leave it without a value (kernel_effects.mbt).
  mut leaves : Array[Leaf]
}

///|
fn KRun::none() -> KRun {
  { unknown: false, captures: false, reads: false, open: false, leaves: [], }
}

///|
/// Does it make a closure whose calls may give different values?
fn KRun::loose(self : KRun) -> Bool {
  self.captures || self.reads || self.open
}

///|
let krun : Ref[KRun] = @percheck.kernel.state(Ref(KRun::none()), r => {
  r.val = KRun::none()
})

///|
/// The level of the first variable of the closure being checked (-1 outside
/// of closures).
let kclosure : Ref[Int32] = @percheck.kernel.cell(-1)

///|
/// What the kernel found in the body of a definition.
priv struct Purity {
  /// It makes closures that share `let mut` variables.
  captures : Bool
  /// It makes closures that use arrays.
  reads : Bool
  /// It does if the methods of the instances that it is given use arrays:
  /// that depends on the call.
  open : Bool
  /// It is a constant whose value is only known when the program runs.
  unknown : Bool
} derive(Eq)

///|
let pure : Purity = {
  captures: false,
  reads: false,
  open: false,
  unknown: false,
}

///|
/// The definitions whose bodies are checked, and what is in them.
let kpurity : Map[String, Purity] = @percheck.kernel.map()

///|
/// The definitions in whose checks each definition was asked about: they
/// depend on what is known of it.
let kusers : Map[String, Map[String, Bool]] = @percheck.kernel.map()

///|
/// The definitions to be checked again, as one that they use turned out to do
/// more than was known.
let kstale : Map[String, Bool] = @percheck.kernel.map()

///|
/// What is known of the definition `n`: it is pure until its body is checked.
fn purity_of(n : String) -> Purity {
  let n = k_base(n)
  if kernel_on.val &&
    elab_globals.get(n) is Some({ kind: GFunc(Some(_), _, _), .. }) {
    match kusers.get(n) {
      Some(users) => users.set(kcurrent.val, true)
      None => kusers.set(n, Map([(kcurrent.val, true)]))
    }
  }
  known_purity(n)
}

///|
fn known_purity(n : String) -> Purity {
  kpurity
  .get(n)
  .unwrap_or({
    ..pure,
    open: foreign.get(n) is Some({ effects: { open: true, .. }, .. }),
  })
}

///|
/// The body of `n` was checked, and does `run`. What is known of it only
/// grows, so that `k_recheck` ends.
fn set_purity(n : String, run : KRun) -> Unit {
  let old = known_purity(n)
  let p : Purity = {
    captures: old.captures || run.captures,
    reads: old.reads || run.reads,
    open: old.open || run.open,
    unknown: old.unknown || (run.unknown && k_arity(n) == 0),
  }
  if p != old {
    kstate.clear()
    for user in kusers.get(n).unwrap_or(Map([])).keys() {
      kstale.set(user, true)
    }
    kusers.remove(n)
  }
  kpurity.set(n, p)
}

///|
/// Check the bodies again that used a definition before all was known of it.
fn k_recheck() -> Unit raise ElabError {
  while kstale.keys().next() is Some(n) {
    kstale.remove(n)
    if kentries.get(n) is Some({ body: Some(_), .. } as e) {
      e.body = None
      k_body(n)
    }
  }
}

///|
/// The unknown constants, and what they stand for.
let kunknown : Map[String, String] = @percheck.kernel.map()

///|
/// The unknown constants that may contain closures: each call of these may
/// give another value.
let kloose : Map[String, Bool] = @percheck.kernel.map()

///|
/// Is `v` an unknown constant for a value without closures? A variable with
/// this value is like any other.
fn is_unknown_value(v : Val) -> Bool {
  v is VGlobal(n, [], ..) && kunknown.contains(n) && !kloose.contains(n)
}

///|
/// Does the value of `t` mention a closure whose calls may give different
/// values? `Own`: not where the instances that the definition being checked is
/// given are known. `performs`: the type of `t` says that it may perform
/// operations (`holds_performer`), so the closures that `t` mentions do.
fn k_loose(c : Cxt, t : Tm, performs~ : Bool = false) -> InstState {
  if !checks.val.purity {
    return Known
  }
  let mut state = InstState::Known
  letrec go = (t : Tm, d : Int32) => {
    let (h, args) = flatten_app(t)
    if performs &&
      h is Var(ix) &&
      ix >= d &&
      holds_closure(c.types[c.lvl - 1 - (ix - d)]) {
      state = Unknown
      return true
    }
    guard h is Global(n) else { return tm_any(t, d, types=true, go) }
    let p = purity_of(n)
    if kloose.contains(n) || ((p.captures || p.reads) && gives_closure(n)) {
      state = Unknown
    } else if p.open && gives_closure(n) {
      state = state.worse(open_state(c, d, n, args))
    }
    state = state.worse(kept_instances(n, args, values_under(c, d)))
    args.iter().each(a => ignore(go(a.0, d)))
    // (nothing worse can be found)
    state is Unknown
  }
  ignore(go(c.quote(c.eval(t)), 0))
  state
}

///|
/// What is known of the instances that `n`, whose closures use their methods,
/// is given among `args`, under `d` binders in `c`?
fn open_state(
  c : Cxt,
  d : Int32,
  n : String,
  args : Array[(Tm, Icit)],
) -> InstState {
  if args.length() < k_arity(n) {
    return Unknown
  }
  instances_state(args, values_under(c, d))
}

///|
/// The result of the call being checked is only known when it runs. `own`: that
/// comes from the instances that the definition being checked is given.
fn k_unknown_call(own~ : Bool = false) -> Unit {
  krun.val.unknown = true
  // so are the calls of a closure around it
  if kclosure.val >= 0 {
    if own {
      krun.val.open = true
    } else {
      krun.val.reads = true
    }
  }
}

///|
/// The variables of a pattern, from level `from` on, whose scrutinee is
/// `scrut`: the closures in it are as unknown as it is.
fn k_loose_vars(c : Cxt, from : Int32, scrut : Val) -> Cxt {
  if !(k_loose(c, c.quote(scrut)) is Known) {
    k_unknown_vars(c, from)
  } else {
    c
  }
}

///|
/// The variables from level `from` on stand for what comes from elsewhere (an
/// error, the argument of an operation): the closures in it are unknown.
fn k_unknown_vars(c : Cxt, from : Int32) -> Cxt {
  if !checks.val.purity {
    return c
  }
  let mut c = c
  for l = from; l < c.lvl; l = l + 1 {
    if c.bound[l] && holds_closure(c.types[l]) {
      let v = k_value(c, Var(c.lvl - 1 - l), c.types[l], {
        ..KRun::none(),
        unknown: true,
      })
      c = c.define_var(l, v)
    }
  }
  c
}

///|
/// `th`, and what the term that it checks does; `keep`: so does the term it
/// is in.
fn[T] k_running(
  th : () -> T raise ElabError,
  keep~ : Bool = true,
) -> (T, KRun) raise ElabError {
  let before = krun.val
  let own = KRun::none()
  krun.val = own
  defer {
    if keep {
      before.unknown = before.unknown || own.unknown
      before.captures = before.captures || own.captures
      before.reads = before.reads || own.reads
      before.open = before.open || own.open
      own.leaves.each(l => before.note(l))
    }
    krun.val = before
  }
  (th(), own)
}

///|
/// The value of `t` (of type `ty`), which does `r`, in types.
fn k_value(c : Cxt, t : Tm, ty : Val, r : KRun) -> Val {
  // (a type does not run: a call in it is what types say of it)
  if !checks.val.purity ||
    !(r.unknown || r.loose()) ||
    (c.in_type && !r.captures) ||
    force(ty) is VData("Unit", _) {
    return c.eval(t)
  }
  if r.unknown {
    k_new_unknown(c, t, ty)
  } else {
    k_hide_closures(c, t, c.eval(t), ty)
  }
}

///|
/// The value `v` of `t`, of the type `ty`, with unknown constants for the
/// closures in it. (Which constructor it has is known.)
fn k_hide_closures(c : Cxt, t : Tm, v : Val, ty : Val) -> Val {
  if force(v) is VCon(con, sp) &&
    !is_path_con(con) &&
    con_info(con) is Some(ci) &&
    globals.get(con) is Some(g) &&
    ci.nparams + ci.nargs == sp.length() {
    if !holds_closure(ty) {
      return v
    }
    let args : Spine = []
    let mut cty = force(g.vty)
    for k, a in sp {
      guard cty is VPi(_, _, _, dom, cl) else { return k_new_unknown(c, t, ty) }
      let x = if k < ci.nparams || !holds_closure(dom) {
        a.0
      } else {
        k_hide_closures(c, c.quote(a.0), a.0, dom)
      }
      args.push((x, a.1))
      cty = force(inst(cl, x))
    }
    VCon(con, args)
  } else {
    k_new_unknown(c, t, ty)
  }
}

///|
/// An unknown constant for the value of `t`.
fn k_new_unknown(c : Cxt, t : Tm, ty : Val) -> Val {
  let n = "%unknown:" + kunknown.length().to_string()
  kunknown.set(n, show_tm(c.names, t))
  globals.set(n, {
    name: n,
    ty: c.quote(ty),
    vty: ty,
    kind: GFunc(None, false, 0),
  })
  if holds_closure(ty) {
    kloose.set(n, true)
  }
  v_global(n, [])
}

///|
/// The variable at level `l` is used in the closure being checked: does it
/// share it?
fn k_shares(l : Int32) -> Unit {
  if l < kclosure.val {
    krun.val.captures = true
  }
}

///|
/// `th` checks the body of a closure whose variables start at level `lvl`.
/// Making the closure reads nothing.
fn[T] k_closure(lvl : Int32, th : () -> T raise ElabError) -> T raise ElabError {
  let before = kclosure.val
  kclosure.val = lvl
  defer {
    kclosure.val = before
  }
  let (r, run) = k_running(th, keep=false)
  // (`k_function` looks at these)
  run.leaves.each(k_note_leaf)
  krun.val.captures = krun.val.captures || run.captures
  krun.val.reads = krun.val.reads || run.reads
  krun.val.open = krun.val.open || run.open
  r
}

///|
/// `n`, applied to `args` here, is used.
fn k_note_use(c : Cxt, n : String, args : Array[(Tm, Icit)]) -> Unit {
  if !checks.val.purity {
    return
  }
  let nargs = args.length()
  // a closure that reads, or a function that gives one: its calls read
  let p = purity_of(n)
  if p.reads {
    krun.val.reads = true
  }
  if p.open {
    // (where the instances are known, they are used too)
    match open_state(c, 0, n, args) {
      Unknown => krun.val.reads = true
      Own => krun.val.open = true
      Known => ()
    }
  }
  match kept_instances(n, args, t => c.eval(t)) {
    Unknown => krun.val.reads = true
    Own => krun.val.open = true
    Known => ()
  }
  // a function that gives a closure sharing a variable
  if p.captures && gives_closure(n) {
    krun.val.captures = true
  }
  if !reads_state(n) {
    return
  }
  // (a constant is not called by its name)
  if nargs >= k_arity(n) && nargs > 0 {
    krun.val.unknown = true
    if kclosure.val >= 0 {
      krun.val.reads = true
    }
  } else {
    // as a function
    krun.val.reads = true
  }
}

///|
/// Can the kernel compute calls of `n`?
fn k_can_run(n : String) -> Bool {
  let p = purity_of(base_function(n))
  !p.captures && !p.unknown && !(unfold_everything.val && (p.reads || p.open))
}

///|
/// Is what `n` gives, applied to `nargs` arguments, a proof that no value
/// depends on? (`Refl` only mentions its arguments.)
fn is_proof_of(n : String, nargs : Int32) -> Bool {
  if con_info(n) is Some(ci) && is_equation(ci.data) {
    return true
  }
  guard elab_globals.get(k_base(n)) is Some(g) else { return false }
  guard tm_result(g.ty, nargs) is Some(t) else { return false }
  match flatten_app(t).0 {
    Global(d) => says_nothing(d)
    _ => false
  }
}

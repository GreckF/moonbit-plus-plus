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
/// computed by the type checker (`kcaptures`); nor in a splice, if the
/// closure uses arrays (`kreads`; outside of splices, code with arrays is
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
}

///|
let krun : Ref[KRun] = @percheck.cell({
  unknown: false,
  captures: false,
  reads: false,
})

///|
/// The level of the first variable of the closure being checked (-1 outside
/// of closures).
let kclosure : Ref[Int32] = @percheck.cell(-1)

///|
/// The definitions that make closures sharing `let mut` variables.
let kcaptures : Map[String, Bool] = @percheck.map()

///|
/// The definitions that make closures using arrays.
let kreads : Map[String, Bool] = @percheck.map()

///|
/// The unknown constants, and what they stand for.
let kunknown : Map[String, String] = @percheck.map()

///|
/// The unknown constants that may contain closures: each call of these may
/// give another value.
let kloose : Map[String, Bool] = @percheck.map()

///|
/// May a value of the type `ty` contain a function whose calls give different
/// values? The results of the calls of the others are types, proofs or
/// `()`. (What has an abstract type is only used by the functions that come
/// with it.)
fn holds_closure(ty : Val) -> Bool {
  let seen : Map[String, Bool] = Map([])
  // (no variable is at these levels)
  let mut lvl = 1000000
  letrec go = (ty : Val) => {
    match force(strip_raises(ty)) {
      VPi(_, _, _, _, cl) => {
        lvl = lvl + 1
        gives_value(inst(cl, v_var(lvl - 1)))
      }
      VData("%PathP", [(line, _), ..]) => go(ap(line, i0()))
      VData(d, sp) as t => {
        if data_info(d) is Some({ is_prop: true, .. }) {
          return false
        }
        let key = show_tm([], quote(lvl, t))
        if seen.contains(key) {
          return false
        }
        // (a type whose parameters grow)
        if seen.length() > 60 {
          return true
        }
        seen.set(key, true)
        if sp.iter().any(a => go(a.0)) {
          return true
        }
        guard data_info(d) is Some(di) else { return false }
        for c in di.cons {
          guard globals.get(c) is Some(g) else { continue }
          let mut cty = force(g.vty)
          let mut k = 0
          while cty is VPi(_, _, _, a, cl) {
            if k < di.nparams && k < sp.length() {
              cty = force(inst(cl, sp[k].0))
            } else {
              if go(a) {
                return true
              }
              lvl = lvl + 1
              cty = force(inst(cl, v_var(lvl - 1)))
            }
            k = k + 1
          }
        }
        false
      }
      // (an equation may say that a type variable is a type of functions)
      VRigid(_, _)
      | VFlex(_, _)
      | VPrim(_, _, ..)
      | VGlobal(_, _, ..)
      | VStuck(_, _, _) => true
      _ => false
    }
  }
  and gives_value = (ty : Val) => {
    match force(strip_raises(ty)) {
      VPi(_, _, _, _, cl) => {
        lvl = lvl + 1
        gives_value(inst(cl, v_var(lvl - 1)))
      }
      VU(_) | VProp | VData("Unit", _) => false
      VData(d, _) => !(data_info(d) is Some({ is_prop: true, .. }))
      _ => true
    }
  }
  go(ty)
}

///|
/// Is the last result of the function `n` something that may contain a
/// closure?
fn gives_closure(n : String) -> Bool {
  guard globals.get(n) is Some(g) else { return true }
  let mut ty = force(strip_raises(g.vty))
  let mut lvl = 2000000
  for _ in 0..<k_arity(n) {
    guard ty is VPi(_, _, _, _, cl) else { break }
    ty = force(strip_raises(inst(cl, v_var(lvl))))
    lvl = lvl + 1
  }
  holds_closure(ty)
}

///|
/// Does the value of `t` mention a closure whose calls may give different
/// values?
fn k_loose(c : Cxt, t : Tm) -> Bool {
  if !checks.val.purity ||
    (kloose.is_empty() && kcaptures.is_empty() && kreads.is_empty()) {
    return false
  }
  let used : Map[String, Bool] = Map([])
  collect_globals(c.quote(c.eval(t)), used)
  used
  .keys()
  .any(n => {
    kloose.contains(n) ||
    (
      (kcaptures.contains(k_base(n)) || kreads.contains(k_base(n))) &&
      gives_closure(n)
    )
  })
}

///|
/// The result of the call being checked is only known when it runs.
fn k_unknown_call() -> Unit {
  krun.val.unknown = true
  // so are the calls of a closure around it
  if kclosure.val >= 0 {
    krun.val.reads = true
  }
}

///|
/// The variables of a pattern, from level `from` on, whose scrutinee is
/// `scrut`: the closures in it are as unknown as it is.
fn k_loose_vars(c : Cxt, from : Int32, scrut : Val) -> Cxt {
  if k_loose(c, c.quote(scrut)) {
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
        unknown: true,
        captures: false,
        reads: false,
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
  let own : KRun = { unknown: false, captures: false, reads: false, }
  krun.val = own
  defer {
    if keep {
      before.unknown = before.unknown || own.unknown
      before.captures = before.captures || own.captures
      before.reads = before.reads || own.reads
    }
    krun.val = before
  }
  (th(), own)
}

///|
/// The value of `t` (of type `ty`), which does `r`, in types.
fn k_value(c : Cxt, t : Tm, ty : Val, r : KRun) -> Val {
  if !checks.val.purity ||
    !(r.unknown || r.captures || r.reads) ||
    force(ty) is VData("Unit", _) {
    return c.eval(t)
  }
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
  krun.val.captures = krun.val.captures || run.captures
  krun.val.reads = krun.val.reads || run.reads
  r
}

///|
/// `n`, of `nargs` arguments here, is used.
fn k_note_use(n : String, nargs : Int32) -> Unit {
  if !checks.val.purity {
    return
  }
  // a closure that reads, or a function that gives one: its calls read
  if kreads.contains(k_base(n)) {
    krun.val.reads = true
  }
  // a function that gives a closure sharing a variable
  if kcaptures.contains(k_base(n)) && gives_closure(n) {
    krun.val.captures = true
  }
  if !reads_state(n) {
    return
  }
  if nargs >= k_arity(n) {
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
fn k_arity(n : String) -> Int32 {
  if !kernel_on.val {
    return run_arity(n)
  }
  match elab_globals.get(k_base(n)) {
    Some({ kind: GFunc(_, _, k) | GPrim(_, k), .. }) => k
    _ => 1
  }
}

///|
/// Is `n` an operation of an effect (or the constructor of its handlers)?
fn is_operation(n : String) -> Bool {
  n.rev_find("::") is Some(i) && is_effect(n.unsafe_substring(start=0, end=i))
}

///|
/// Does the row of the type `ty` of a call have effects (other than
/// errors)?
fn performs(ty : Val) -> Bool {
  match force(ty) {
    VRaises(_, _) as t => {
      let (items, rest) = row_flat(codomain_row(t))
      !(rest is VData("%RowNil", _)) ||
      items.iter().any(i => !(force(i) is VData("%Exn", _)))
    }
    _ => false
  }
}

///|
/// The functions known to use mutable data that they did not make, or not
/// to.
let kstate : Map[String, Bool] = @percheck.map()

///|
/// May a call of `n` give different values? It is so if it uses arrays,
/// mutable fields, or foreign functions.
fn reads_state(n : String) -> Bool {
  let n = k_base(n)
  match kstate.get(n) {
    Some(b) => return b
    None => ()
  }
  let table = if kernel_on.val { elab_globals } else { globals }
  let seen : Map[String, Bool] = Map([(n, true)])
  let todo = [n]
  let mut found = false
  // (a function that is not defined yet has no body)
  let mut known = true
  while !found && todo.pop() is Some(m) {
    if mut_fields.contains(m) || foreign_muts.contains(m) {
      found = true
      break
    }
    match table.get(m) {
      Some({ kind: GPrim(p, _), .. }) =>
        found = p
          is ("%array_get"
          | "%array_length"
          | "%physical_equal"
          | "%ptr_deq"
          | "%error_to_string") ||
          (p.has_prefix("@mbt:") && !(global_files.get(m) is Some("<prelude>")))
      // a constant that has a closure with its own `let mut` variable
      Some({ kind: GFunc(_, _, 0), .. }) if (
          kcaptures.contains(m) || shares_variable(m)
        ) &&
        gives_closure(m) => found = true
      // (another constant is computed once, but the closures in it read when
      // they are called)
      Some({ kind: GFunc(Some(b), _, k), .. }) if k > 0 || gives_closure(m) => {
        let used : Map[String, Bool] = Map([])
        collect_globals(b, used)
        for k in used.keys() {
          if !seen.contains(k) {
            seen.set(k, true)
            todo.push(k)
          }
        }
      }
      Some({ kind: GFunc(None, _, _), .. }) => known = false
      _ => ()
    }
  }
  if found || known || kernel_on.val {
    kstate.set(n, found)
  }
  found
}

///|
/// Is `t` a splice `${ c }` or a `c.run()` whose code is not known? The code
/// may read arrays, so each one may give another value.
fn runs_unknown_code(c : Cxt, t : Tm) -> Bool {
  if !checks.val.purity ||
    !(flatten_app(t).0 is Global(n) && splice_arity(n) is Some(_)) {
    return false
  }
  // also a part of it: the code may have splices of unknown code
  letrec unknown = (t : Tm, k : Int32) => {
    guard flatten_app(t).0 is Global(n) && splice_arity(n) is Some(_) else {
      return tm_any(t, k, unknown)
    }
    let env = c.env.copy()
    for l in 0..<k {
      env.push(v_var(c.lvl + l))
    }
    let v = force(eval(env, t))
    // (blocked, if it has all its arguments)
    if v is VPrim(n, sp, ..) && splice_arity(n) is Some(arity) {
      return sp.length() >= arity
    }
    unknown(quote(c.lvl + k, v), k)
  }
  unknown(t, 0)
}

///|
/// Is the instance `v` not known: a trait bound of the function being
/// checked, or that of a trait object? Its methods may read arrays, or share
/// variables. (In the elaborator, an instance still to be found is taken to
/// be known: the kernel looks again.)
fn open_instance(v : Val) -> Bool {
  // (the instances of a trait object use the one inside)
  if force_meta(v) is VGlobal(n, _, ..) && n.contains("$&") {
    return true
  }
  match force(v) {
    VRigid(_, _) | VMatch(_, _, _, _, ..) | VStuck(_, _, _) => true
    VGlobal(n, sp, ..) =>
      n.has_suffix("::%inst") ||
      sp.iter().any(a => a.1 == Inst && open_instance(a.0))
    VCon(_, sp) => sp.iter().any(a => a.1 == Inst && open_instance(a.0))
    _ => false
  }
}

///|
/// Is it a call, of something that runs, that uses the methods of an unknown
/// instance? `value` gives the values of the arguments.
fn calls_open_instance(
  n : String,
  args : Array[(Tm, Icit)],
  value : (Tm) -> Val,
) -> Bool {
  let mut open = false
  let mut call = false
  for a in args {
    match a.1 {
      Inst => open = open || open_instance(value(a.0))
      Expl => call = call || open
      Impl => ()
    }
  }
  // (types and constructors do not call them)
  call &&
  globals.get(n) is Some({ kind: GFunc(_, _, _), .. } as g) &&
  ({
    let mut ty = force(strip_raises(g.vty))
    let mut lvl = 2000000
    while ty is VPi(_, _, _, _, cl) {
      ty = force(strip_raises(inst(cl, v_var(lvl))))
      lvl = lvl + 1
    }
    !(ty is (VU(_) | VProp))
  })
}

///|
/// Is the value of `t` only known when it runs? What the elaborator can say
/// of it: `let x = t` does not define `x` then.
fn runs_unknown(cxt : Cxt, t : Tm) -> Bool {
  if !checks.val.purity {
    return false
  }
  // the values of the terms under `d` more binders
  let under = (d : Int32) => {
    let env = cxt.env.copy()
    for k in 0..<d {
      env.push(v_var(cxt.lvl + k))
    }
    t => eval(env, t)
  }
  // a call of a closure whose calls may give different values, or a call
  // that gets one
  let loose_call = (h : Tm, args : Array[(Tm, Icit)], d : Int32) => {
    loose_term(cxt, h, d) ||
    args.iter().any(a => a.1 == Expl && loose_term(cxt, a.0, d))
  }
  letrec go = (t : Tm, d : Int32) => {
    match t {
      Var(ix) => ix >= d && cxt.muts[cxt.lvl - 1 - (ix - d)]
      App(_, _, _) => {
        let (h, args) = flatten_app(t)
        let head = match h {
          Global(n) =>
            args.length() >= run_arity(n) &&
            (
              is_operation(n) ||
              reads_state(n) ||
              calls_open_instance(n, args, under(d)) ||
              calls_effect(globals.get(n).map(g => g.vty), args, under(d)) ||
              makes_loose(n)
            )
          Var(ix) if ix >= d =>
            calls_effect(
              Some(cxt.types[cxt.lvl - 1 - (ix - d)]),
              args,
              under(d),
            )
          _ => false
        }
        head ||
        (!(h is Global(n) && con_info(n) is Some(_)) && loose_call(h, args, d)) ||
        (d == 0 && runs_unknown_code(cxt, t)) ||
        go(h, d) ||
        args.iter().any(a => go(a.0, d))
      }
      Let(_, _, v, b) | LetMut(_, _, v, b) => go(v, d) || go(b, d + 1)
      Seq(a, b) | Defer(a, b) => go(a, d) || go(b, d)
      Match(ss, cls) => ss.iter().any(s => go(s, d)) || clauses(cls, d)
      Try(b, cls) => go(b, d) || clauses(cls, d)
      While(a, b, s) => go(a, d) || go(b, d) || go(s, d)
      Assign(_, v) | Return(v) => go(v, d)
      ArrayLit(es) => es.iter().any(e => go(e, d))
      _ => false
    }
  }
  and clauses = (cls : Array[Clause], d : Int32) => {
    cls
    .iter()
    .any(cl => {
      let d = d + pats_slots(cl.pats)
      go(cl.body, d) || (cl.cond is Some(g) && go(g, d))
    })
  }
  go(t, 0)
}

///|
/// Does `t`, under `d` binders in `cxt`, mention a variable whose value is a
/// closure that shares a `let mut` variable or reads arrays (or is one)?
fn loose_term(cxt : Cxt, t : Tm, d : Int32) -> Bool {
  let seen : Map[Int32, Bool] = Map([])
  letrec level = (l : Int32) => {
    if l >= cxt.lvl || seen.contains(l) {
      return false
    }
    seen.set(l, true)
    if !holds_closure(cxt.types[l]) {
      return false
    }
    if cxt.loose.contains(l) || cxt.muts[l] {
      return true
    }
    !cxt.bound[l] && stateful(cxt.quote(cxt.env[l]), 0)
  }
  // in the value of a variable
  and stateful = (t : Tm, d : Int32) => {
    match t {
      Var(ix) if ix >= d => {
        let l = cxt.lvl - 1 - (ix - d)
        l >= 0 && l < cxt.lvl && (cxt.muts[l] || level(l))
      }
      Assign(ix, _) if ix >= d => true
      Global(n) => con_info(n) is None && (reads_state(n) || makes_loose(n))
      _ => tm_any(t, d, stateful)
    }
  }
  letrec go = (t : Tm, d : Int32) => {
    match t {
      Var(ix) => ix >= d && level(cxt.lvl - 1 - (ix - d))
      _ => tm_any(t, d, go)
    }
  }
  go(t, d)
}

///|
/// Is one of the parts of `t`, which is under `d` binders, so?
fn tm_any(t : Tm, d : Int32, f : (Tm, Int32) -> Bool) -> Bool {
  let clauses = (cls : Array[Clause]) => {
    cls
    .iter()
    .any(cl => {
      let d = d + pats_slots(cl.pats)
      f(cl.body, d) || (cl.cond is Some(g) && f(g, d))
    })
  }
  match t {
    Lam(_, _, _, b) => f(b, d + 1)
    // (types do not run)
    Pi(_, _, _, _, _) | Raises(_, _) => false
    App(a, b, _) | Seq(a, b) | Defer(a, b) => f(a, d) || f(b, d)
    Let(_, _, v, b) | LetMut(_, _, v, b) => f(v, d) || f(b, d + 1)
    Match(ss, cls) => ss.iter().any(s => f(s, d)) || clauses(cls)
    Try(b, cls) => f(b, d) || clauses(cls)
    While(a, b, s) => f(a, d) || f(b, d) || f(s, d)
    Assign(_, v) | Return(v) | Raise(v) => f(v, d)
    ArrayLit(es) => es.iter().any(e => f(e, d))
    _ => false
  }
}

///|
/// The functions known to make closures that share a `let mut` variable, or
/// not to.
let ksharing : Map[String, Bool] = @percheck.map()

///|
/// Does the function `n` make closures that share a `let mut` variable, or
/// use one that gives such a closure? (For the elaborator, which does not
/// compute it then; the kernel finds it as it checks, see `kcaptures`.)
fn shares_variable(n : String) -> Bool {
  match ksharing.get(n) {
    Some(b) => return b
    None => ()
  }
  guard globals.get(n) is Some({ kind: GFunc(Some(body), _, _), .. }) else {
    return false
  }
  // (while it is being decided)
  ksharing.set(n, false)
  let params = k_arity(n)
  // `t` is under `d` binders; `muts`: the levels of the variables, and
  // `own`: that of the first one bound in the closure around it
  letrec go = (t : Tm, d : Int32, muts : Array[Int32], own : Int32) => {
    let shared = (ix : Int32) => d - 1 - ix < own && muts.contains(d - 1 - ix)
    match t {
      Var(ix) => shared(ix)
      Assign(ix, v) => shared(ix) || go(v, d, muts, own)
      LetMut(_, _, v, b) =>
        go(v, d, muts, own) || go(b, d + 1, push1(muts, d), own)
      Lam(_, _, _, b) => go(b, d + 1, muts, if d < params { own } else { d })
      // the arms of a handler are not closures
      App(_, _, _) if flatten_app(t) is (Global(c), args) &&
        (is_operation(c) || c == "%handle") =>
        args.iter().any(a => arm(a.0, d, muts, own))
      Global(m) => shares_variable(m) && gives_closure(m)
      _ => tm_any(t, d, (t, d) => go(t, d, muts, own))
    }
  }
  and arm = (t : Tm, d : Int32, muts : Array[Int32], own : Int32) => {
    match t {
      Lam(_, _, _, b) => arm(b, d + 1, muts, own)
      App(App(Global("%ann"), _, _), b, _) => arm(b, d, muts, own)
      _ => go(t, d, muts, own)
    }
  }
  let found = go(raw_body(n).unwrap_or(body), 0, [], 0)
  ksharing.set(n, found)
  found
}

///|
/// Does the function `n` give a closure whose calls may give different
/// values? (For the elaborator.)
fn makes_loose(n : String) -> Bool {
  globals.get(n) is Some({ kind: GFunc(_, _, _), .. }) &&
  (reads_state(n) || shares_variable(n)) &&
  gives_closure(n)
}

///|
fn run_arity(n : String) -> Int32 {
  match globals.get(n) {
    Some({ kind: GFunc(_, _, k) | GPrim(_, k), .. }) => k
    _ => 1
  }
}

///|
/// Does a function of the type `ty` perform effects when it gets `args`,
/// whose values `value` gives?
fn calls_effect(
  ty : Val?,
  args : Array[(Tm, Icit)],
  value : (Tm) -> Val,
) -> Bool {
  guard ty is Some(ty) else { return false }
  let mut ty = force(ty)
  for a in args {
    match ty {
      VPi(_, _, _, _, cl) => {
        ty = force(inst(cl, value(a.0)))
        if performs(ty) {
          return true
        }
        ty = strip_raises(ty)
      }
      _ => return false
    }
  }
  false
}

///|
/// Can the kernel compute calls of `n`?
fn k_can_run(n : String) -> Bool {
  let n = k_base(
    if n.has_suffix("$m") {
      n.unsafe_substring(start=0, end=n.length() - 2)
    } else {
      n
    },
  )
  !kcaptures.contains(n) && !(unfold_everything.val && kreads.contains(n))
}

///|
/// Is what `n` gives, applied to `nargs` arguments, a proof: of an equation,
/// or of a proposition?
fn is_proof_of(n : String, nargs : Int32) -> Bool {
  guard elab_globals.get(k_base(n)) is Some(g) else { return false }
  let mut t = g.ty
  for _ in 0..<nargs {
    guard t is Pi(_, _, _, _, b) else { return false }
    t = b
  }
  match flatten_app(t).0 {
    Global(d) => data_info(d) is Some({ is_prop: true, .. })
    _ => false
  }
}

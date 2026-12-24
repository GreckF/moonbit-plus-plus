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
  while !found && todo.pop() is Some(m) {
    if mut_fields.contains(m) || foreign_muts.contains(m) {
      found = true
      break
    }
    match table.get(m) {
      Some({ kind: GPrim(p, _), .. }) =>
        found = p
          is ("%array_get" | "%array_length" | "%physical_equal" | "%ptr_deq") ||
          (p.has_prefix("@mbt:") && !(global_files.get(m) is Some("<prelude>")))
      // (a constant is computed once)
      Some({ kind: GFunc(Some(b), _, k), .. }) if k > 0 => {
        let used : Map[String, Bool] = Map([])
        collect_globals(b, used)
        for k in used.keys() {
          if !seen.contains(k) {
            seen.set(k, true)
            todo.push(k)
          }
        }
      }
      _ => ()
    }
  }
  // (a recursive function that is being defined has no body yet)
  if !(table.get(n) is Some({ kind: GFunc(None, _, _), .. })) {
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
  spliced_code(force(c.eval(t))) is Some(_)
}

///|
/// Is the value of `t` only known when it runs? What the elaborator can say
/// of it: `let x = t` does not define `x` then.
fn runs_unknown(cxt : Cxt, t : Tm) -> Bool {
  if !checks.val.purity {
    return false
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
              calls_effect(globals.get(n).map(g => g.vty), args)
            )
          Var(ix) if ix >= d =>
            calls_effect(Some(cxt.types[cxt.lvl - 1 - (ix - d)]), args)
          _ => false
        }
        head ||
        (d == 0 && runs_unknown_code(cxt, t)) ||
        go(h, d) ||
        args.iter().any(a => go(a.0, d))
      }
      Let(_, _, v, b) | LetMut(_, _, v, b) => go(v, d) || go(b, d + 1)
      Seq(a, b) | Defer(a, b) => go(a, d) || go(b, d)
      Match(ss, cls) =>
        ss.iter().any(s => go(s, d)) ||
        cls.iter().any(cl => go(cl.body, d + pats_slots(cl.pats)))
      Try(b, cls) =>
        go(b, d) || cls.iter().any(cl => go(cl.body, d + pats_slots(cl.pats)))
      ArrayLit(es) => es.iter().any(e => go(e, d))
      _ => false
    }
  }
  go(t, 0)
}

///|
fn run_arity(n : String) -> Int32 {
  match globals.get(n) {
    Some({ kind: GFunc(_, _, k) | GPrim(_, k), .. }) => k
    _ => 1
  }
}

///|
/// Does a function of the type `ty` perform effects when it gets `args`?
fn calls_effect(ty : Val?, args : Array[(Tm, Icit)]) -> Bool {
  guard ty is Some(ty) else { return false }
  let mut ty = force(ty)
  let mut lvl = 1000000
  for _ in args {
    match ty {
      VPi(_, _, _, _, cl) => {
        ty = force(inst(cl, v_var(lvl)))
        lvl = lvl + 1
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

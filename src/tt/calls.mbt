///|
/// Calls that may not give a value, of a function that is not known: a
/// variable, a field of a struct, a method of a trait, the result of another
/// call. The value `u(x)` does not say so (values have no types), and
/// `try { let _ = u(x); 1 } catch { _ => 0 }` is not `1`: it is `0` when `u`
/// raises. So such a call is marked with its effects:
/// `%call[row](u, x)` is `u(x)` once `u` is a function that says itself
/// what it does, or once the row says that it gives a value; until then it is
/// not known to have one (raise.mbt). `ctl` operations are like errors here:
/// their handler may not resume. A call with other operations gives a value,
/// but it must stay where it is, too: `{ let _ = u(x); 1 }` is not `1`, as the
/// handler may count the calls, or keep what it is given.
///
/// An unknown function that gets data which it can write (an array, a struct with
/// `mut` fields) may do it, which its type does not say. In `safe` mode, its
/// calls are marked with the effect `%WriteE`, which is only in these marks.
/// (It is not so for the data that a variable of a type parameter, or an error,
/// may contain: no equation with `x == y` would compute.)
///
/// The type checker needs the marks, the kernel puts its own ones
/// (kernel_check.mbt), and programs do not have them (`drop_call_marks`).

///|
/// Could a call with the effects `row` do more than give a value: give none, or
/// change what its handler knows? An effect variable (or a meta) may stand for
/// any effect.
fn row_may_raise(row : Val) -> Bool {
  row_has(row, is_operating)
}

///|
/// Can a call with the effect `eff` do more than give a value?
fn is_operating(eff : String) -> Bool {
  eff != "%AsyncE"
}

///|
/// Does the row have an effect that `p` says yes to, or a variable?
fn row_has(row : Val, p : (String) -> Bool) -> Bool {
  let (items, tail) = row_flat(row)
  !(tail is VData("%RowNil", _)) ||
  items
  .iter()
  .any(it => {
    match force(it) {
      VData(n, _) => p(n)
      _ => true
    }
  })
}

///|
/// Could an effect of the name `n` leave a call without a value? Errors do,
/// and the operations of a handler that does not resume; the handler of an
/// operation that is not `ctl` always ends with `resume`, and cannot raise.
fn may_not_resume(n : String) -> Bool {
  n == "%Exn" || is_ctl_effect(k_base(n))
}

///|
/// Does the row `row` (a term) have an effect, other than its variable, that `p`
/// says yes to?
fn tm_row_items(row : Tm, p : (String) -> Bool) -> Bool {
  match row {
    App(App(Global("%Row"), item, _), rest, _) =>
      (match flatten_app(item).0 {
        Global(n) => p(n)
        _ => true
      }) ||
      tm_row_items(rest, p)
    _ => false
  }
}

///|
/// `row_has` of a row that is a term under `depth` binders of `env`.
fn tm_row_has(row : Tm, env : Env, depth : Int32, p : (String) -> Bool) -> Bool {
  match row {
    App(App(Global("%Row"), _, _), rest, _) =>
      tm_row_items(row, p) || tm_row_has(rest, env, depth, p)
    Global("%RowNil") => false
    Var(ix) if ix >= depth && ix - depth < env.length() =>
      row_has(env[env.length() - 1 - (ix - depth)], p)
    _ => true
  }
}

///|
/// Is a call of `n` with `nargs` arguments an operation of an effect, whose
/// handler is not known? One that is not a `ctl` operation has a value, but
/// `let _ = perform Op(); 1` is not `1`: a handler may count its calls.
fn is_performed(n : String, nargs : Int32) -> Bool {
  let b = k_base(n)
  guard is_operation(b) && con_info(b) is None && b.rev_find("::") is Some(i) else {
    return false
  }
  let op = b.unsafe_substring(start=i + 2, end=b.length())
  match (effect_ops.get(op), globals.get(n)) {
    (Some(op), Some({ kind: GFunc(_, _, arity), .. })) =>
      nargs >= arity + (if op.nparams == 0 { 1 } else { op.nparams })
    _ => false
  }
}

///|
/// Mark `t`, a call whose effects are `row`, if it may raise and its function
/// does not say so.
fn mark_unknown(quote : (Val) -> Tm, t : Tm, row : Val) -> Tm {
  match t {
    App(f, a, Expl) if row_may_raise(row) && !is_known_call(t) =>
      App(App(App(Global("%call"), quote(row), Impl), f, Expl), a, Expl)
    _ => t
  }
}

///|
/// Does the call of `f`, of the type `ty`, with the arguments `args` give a
/// function that is not known data that it can write?
fn gives_data(
  f : Tm,
  ty : Val,
  args : Array[(Tm, Icit)],
  value : (Tm) -> Val,
) -> Bool {
  guard checks.val.purity && args.iter().any(a => a.1 == Expl) else {
    return false
  }
  let (h, before) = flatten_app(f)
  let nargs = before.length() + args.length()
  match h {
    Global(n) if says_itself(n, nargs) => return false
    // (`let f = ..`)
    Var(_) =>
      match force_meta(value(h)) {
        VLam(_, _, _, _) => return false
        VGlobal(n, sp, ..) if says_itself(n, sp.length() + nargs) =>
          return false
        _ => ()
      }
    _ => ()
  }
  let mut ty = force(strip_raises(ty))
  for a in args {
    guard ty is VPi(_, _, _, dom, cl) else { return false }
    if a.1 == Expl &&
      type_holds(dom, _ => false, can_write, param=false, unknown=false, hides=_ => {
        false
      }) {
      return true
    }
    ty = force(strip_raises(inst(cl, value(a.0))))
  }
  false
}

///|
/// Is a call of `n` with `nargs` arguments one that `writes` looks at?
fn says_itself(n : String, nargs : Int32) -> Bool {
  con_info(n) is Some(_) ||
  is_type_con(n) ||
  n.has_prefix("%") ||
  calls_known(n, nargs) ||
  // (a local function)
  lifted_params.get_or_default(k_base(n), 0) >= nargs
}

///|
/// The effects `row` of a call, for its mark: `writes` is what `gives_data` says.
fn with_writes(row : Val, writes : Bool) -> Val {
  if writes {
    row_cons(VData("%WriteE", []), row)
  } else {
    row
  }
}

///|
/// Is `t` a call of a global function whose type says that this call raises
/// (`may_raise` looks at it)?
fn is_known_call(t : Tm) -> Bool {
  let (h, args) = flatten_app(t)
  h is Global(n) && calls_known(n, args.length())
}

///|
fn calls_known(n : String, nargs : Int32) -> Bool {
  match globals.get(n) {
    Some({ kind: GFunc(_, _, arity), .. }) => nargs == arity
    // (a function of another package)
    Some({ kind: GPrim(_, arity), .. }) if !is_splice_prim(n) => nargs == arity
    _ => is_splice_prim(n) || n == "%raise"
  }
}

///|
/// `%call[row](f, a)`: the call, or `None` while `f` is not known.
fn known_call(row : Val, f : Val, a : Val) -> Val? {
  if !row_may_raise(row) {
    return Some(app_val(f, a, Expl))
  }
  match force(f) {
    VLam(_, _, _, _) as f => Some(app_val(f, a, Expl))
    VPrim("%raise", _, ..) as f => Some(f)
    // (a primitive gives a value when a program runs, unless it is a function
    // of another package: `may_raise` looks at the calls of these with all
    // their arguments, not at those of the functions that they give)
    VPrim(n, sp, ..) as f => {
      let r = app_val(f, a, Expl)
      if r is VPrim(m, _, ..) &&
        m == n &&
        !is_splice_prim(n) &&
        !(foreign.contains(n) && sp.length() < global_arity(n)) {
        None
      } else {
        Some(r)
      }
    }
    VCon(_, _) | VData(_, _) as f => Some(app_val(f, a, Expl))
    VGlobal(n, sp, ..) as f =>
      match globals.get(n) {
        Some({ kind: GFunc(_, _, arity), .. }) if sp.length() < arity =>
          Some(app_val(f, a, Expl))
        _ => None
      }
    _ => None
  }
}

///|
/// `f(a)`, of the type `r`: marked as a call that may raise, while `f` is not
/// known.
fn call_val(r : Val, f : Val, a : Val, i : Icit) -> Val {
  if i == Expl && force(r) is (VRaises(_, _) as r) {
    let row = codomain_row(r)
    known_call(row, f, a).unwrap_or(
      v_global("%call", [(row, Impl), (f, Expl), (a, Expl)]),
    )
  } else {
    app_val(f, a, i)
  }
}

///|
/// `call_val`, in a rule: a program makes the call here, once, though the
/// result may be used later, or often. (Without effects, it is computed when it
/// is used: the results of the rules may be large.)
fn run_call(r : Val, f : Val, a : Val, i : Icit) -> Val {
  let v = call_val(r, f, a, i)
  if unfold_everything.val && carries_effect(f, made=false) {
    force(v)
  } else {
    v
  }
}

///|
/// A function made by a rule, which calls the functions `fs`.
fn calling(fs : Array[Val], run : (Val) -> Val) -> Closure {
  let acts = unfold_everything.val &&
    fs.iter().any(f => carries_effect(f, made=false))
  { env: [], body: Native({ run, acts, }), }
}

///|
/// `t` without the marks of calls.
fn unmark_calls(t : Tm) -> Tm {
  match t {
    App(App(App(Global("%call"), _, _), f, _), a, i) =>
      App(unmark_calls(f), unmark_calls(a), i)
    Var(_) | Global(_) | Lit(_) => t
    _ => tm_map(t, unmark_calls)
  }
}

///|
/// The program that was checked, without the marks of calls.
fn drop_call_marks() -> Unit {
  let mark : Map[String, Bool] = { "%call": true }
  for n in globals.keys().collect() {
    let g = globals[n]
    if g.kind is GFunc(Some(b), imperative, arity) && tm_mentions_any(b, mark) {
      set_global(n, {
        ..g,
        kind: GFunc(Some(unmark_calls(b)), imperative, arity),
      })
    }
  }
}

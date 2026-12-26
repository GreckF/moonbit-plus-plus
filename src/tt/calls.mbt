///|
/// Calls that may not give a value, of a function that is not known: a
/// variable, a field of a struct, a method of a trait, the result of another
/// call. The value `u(x)` does not say so (values have no types), and
/// `try { let _ = u(x); 1 } catch { _ => 0 }` is not `1`: it is `0` when `u`
/// raises. So such a call is marked with its effects:
/// `%call[row](u, x)` is `u(x)` once `u` is a function that says itself
/// what it does, or once the row says that it gives a value; until then it is
/// not known to have one (raise.mbt). `ctl` operations are like errors here:
/// their handler may not resume. The other operations always give a value: a
/// function that performs them has their handler, which ends with `resume`.
///
/// The type checker needs the marks, the kernel puts its own ones
/// (kernel_check.mbt), and programs do not have them (`drop_call_marks`).

///|
/// Could a call with the effects `row` not give a value? An effect variable
/// (or a meta) may stand for any effect.
fn row_may_raise(row : Val) -> Bool {
  let (items, tail) = row_flat(row)
  !(tail is VData("%RowNil", _)) ||
  items
  .iter()
  .any(it => {
    match force(it) {
      VData(n, _) => may_not_resume(n)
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
/// Does the row `row` (a term) have such an effect, other than its variable?
fn tm_row_items(row : Tm) -> Bool {
  match row {
    App(App(Global("%Row"), item, _), rest, _) =>
      (match flatten_app(item).0 {
        Global(n) => may_not_resume(n)
        _ => true
      }) ||
      tm_row_items(rest)
    _ => false
  }
}

///|
/// `row_may_raise` of a row that is a term under `depth` binders of `env`.
fn tm_row_may_raise(row : Tm, env : Env, depth : Int32) -> Bool {
  match row {
    App(App(Global("%Row"), _, _), rest, _) =>
      tm_row_items(row) || tm_row_may_raise(rest, env, depth)
    Global("%RowNil") => false
    Var(ix) if ix >= depth && ix - depth < env.length() =>
      row_may_raise(env[env.length() - 1 - (ix - depth)])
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
/// Is `t` a call of a global function whose type says that this call raises
/// (`may_raise` looks at it)?
fn is_known_call(t : Tm) -> Bool {
  let (h, args) = flatten_app(t)
  match h {
    Global(n) =>
      match globals.get(n) {
        Some({ kind: GFunc(_, _, arity), .. }) => args.length() == arity
        // (a function of another package)
        Some({ kind: GPrim(_, arity), .. }) if !is_splice_prim(n) =>
          args.length() == arity
        _ => is_splice_prim(n) || n == "%raise"
      }
    _ => false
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

///|
/// Calls that may raise an error of a function that is not known: a
/// variable, a field of a struct, a method of a trait, the result of another
/// call. The value `u(x)` does not say so (values have no types), and
/// `try { let _ = u(x); 1 } catch { _ => 0 }` is not `1`: it is `0` when `u`
/// raises. So such a call is marked with its effects:
/// `%call[row](u, x)` is `u(x)` once `u` is a function that says itself
/// whether it raises, or once the row has no errors; until then it is an
/// error that is not computed yet (raise.mbt).
///
/// The type checker needs the marks, the kernel puts its own ones
/// (kernel_check.mbt), and programs do not have them (`drop_call_marks`).

///|
/// Could a function with the effects `row` raise an error? An effect
/// variable (or a meta) may stand for errors.
fn row_may_raise(row : Val) -> Bool {
  let (items, tail) = row_flat(row)
  !(tail is VData("%RowNil", _)) ||
  items
  .iter()
  .any(it => {
    match force(it) {
      VData(n, _) => n == "%Exn"
      _ => true
    }
  })
}

///|
/// `row_may_raise` of a row that is a term under `depth` binders of `env`.
fn tm_row_may_raise(row : Tm, env : Env, depth : Int32) -> Bool {
  match row {
    App(App(Global("%Row"), item, _), rest, _) => {
      let raises = match flatten_app(item).0 {
        Global(n) => n == "%Exn"
        _ => true
      }
      raises || tm_row_may_raise(rest, env, depth)
    }
    Global("%RowNil") => false
    Var(ix) if ix >= depth && ix - depth < env.length() =>
      row_may_raise(env[env.length() - 1 - (ix - depth)])
    _ => true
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
        _ => is_splice_prim(n) || is_cubical_prim(n) || n == "%raise"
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
    // (a primitive gives a value when a program runs)
    VPrim(n, _, ..) as f => {
      let r = app_val(f, a, Expl)
      if r is VPrim(m, _, ..) &&
        m == n &&
        !(is_cubical_prim(n) || is_splice_prim(n)) {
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

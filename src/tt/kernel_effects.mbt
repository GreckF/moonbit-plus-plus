///|
/// What may leave a term without a value (doc/mbtpp/safe.md, 错误). To the
/// kernel, `raise e` has every type, and so does the call of a function that
/// raises: that is right in code whose type says so, as `T raise E` is not a
/// type of values. So while the kernel checks a term, it notes the errors that
/// may leave it, the `ctl` operations that it performs, and the `break`s; and a
/// function can only do what its type says.

///|
/// One of these, as it is noted: `%Exn:E` for the error `E`, the name of an
/// effect, `%var:l` for the effect variable at the level `l`, `%break`.
type Leaves = Map[String, Bool]

///|
fn leaves_break() -> String {
  "%break"
}

///|
/// How the item `it` of a row, or the variable at its end, is noted. `None`: a
/// call with this effect gives a value.
fn leaves_of(it : Val) -> String? {
  match force(it) {
    VData("%RowNil", _) => None
    VData("%Exn", [(e, _), ..]) =>
      match force(e) {
        VData(d, _) => Some("%Exn:" + k_base(d))
        VRigid(l, _) => Some("%Exn:%var:" + l.to_string())
        _ => Some("%Exn:?")
      }
    VData(n, _) => if may_not_resume(n) { Some(k_base(n)) } else { None }
    VRigid(l, _) => Some("%var:" + l.to_string())
    _ => Some("%var:?")
  }
}

///|
fn k_note_leaves(what : String) -> Unit {
  krun.val.leaves.set(what, true)
}

///|
/// The term being checked has a call whose type has the row `row`.
fn k_note_row(row : Val) -> Unit {
  let (items, tail) = row_flat(row)
  for it in [..items, tail] {
    if leaves_of(it) is Some(l) {
      k_note_leaves(l)
    }
  }
}

///|
/// `th()`, whose effects are what `pass` makes of them outside of it (`None`:
/// they are handled here).
fn[T] k_handling(
  pass : (String) -> String? raise ElabError,
  th : () -> T raise ElabError,
) -> T raise ElabError {
  let before = krun.val.leaves
  let own : Leaves = Map([])
  krun.val.leaves = own
  defer {
    krun.val.leaves = before
  }
  let r = th()
  for l in own.keys() {
    if pass(l) is Some(l) {
      before.set(l, true)
    }
  }
  r
}

///|
/// `l`, unless it is one of those that `handled` says yes to.
fn unless(handled : Bool, l : String) -> String? {
  if handled {
    None
  } else {
    Some(l)
  }
}

///|
/// `th` checks the arms of a handler of `ctl` operations. They are where the
/// handlers of their `try` are bound, but what they perform is for the
/// handlers around the `try`.
fn[T] k_outside_try(th : () -> T raise ElabError) -> T raise ElabError {
  k_handling(l => Some(if l.has_prefix("^") { l } else { "^" + l }), th)
}

///|
/// `th` checks what follows `let x = (a handler of the effect of x)`: the body
/// of the `try`, or the handler of its next effect (`cap_name`).
fn[T] k_try(x : String, th : () -> T raise ElabError) -> T raise ElabError {
  if x.strip_prefix(next_cap_name("")) is Some(eff) {
    k_handling(l => unless(l == k_base(eff.to_owned()), l), th)
  } else if x.strip_prefix(cap_name("")) is Some(eff) {
    k_handling(
      l => {
        match l.strip_prefix("^") {
          Some(l) => Some(l.to_owned())
          None => unless(l == k_base(eff.to_owned()), l)
        }
      },
      th,
    )
  } else {
    th()
  }
}

///|
/// `th` checks the argument of a splice: it runs when the code around it is
/// made, not when that code runs.
fn[T] k_splice(th : () -> T raise ElabError) -> T raise ElabError {
  k_handling(l => Some("$" + l), th)
}

///|
/// `th` checks quoted code. What its splices do is done here.
fn[T] k_quote(th : () -> T raise ElabError) -> T raise ElabError {
  k_handling(l => Some(l.strip_prefix("$").unwrap_or(l).to_owned()), th)
}

///|
/// `th` checks the body of a function whose codomain is `ty`.
fn[T] k_function(
  c : Cxt,
  ty : Val,
  th : () -> T raise ElabError,
) -> T raise ElabError {
  let allowed : Leaves = Map([])
  let (items, tail) = row_flat(codomain_row(ty))
  for it in [..items, tail] {
    if leaves_of(it) is Some(l) {
      allowed.set(l, true)
    }
  }
  k_handling(
    l => {
      if l.has_prefix("$") {
        return Some(l)
      }
      if !(allowed.contains(l) ||
        (l.has_prefix("%Exn:") && allowed.contains("%Exn:Error"))) {
        c.fail(
          "a function " +
          show_leaves(l) +
          (if l == leaves_break() {
            ""
          } else {
            ", but its type does not say so"
          }),
        )
      }
      None
    },
    th,
  )
}

///|
/// The term `what`, which does `run`, has to give a value.
fn k_gives_value(c : Cxt, what : String, run : KRun) -> Unit raise ElabError {
  // (a splice that raises an error when the program is checked is an error)
  if run.leaves.keys().find_first(l => !l.has_prefix("$")) is Some(l) {
    c.fail(what + " has to be a value, but it " + show_leaves(l))
  }
}

///|
fn show_leaves(l : String) -> String {
  if l == leaves_break() {
    "leaves a loop that it is not in"
  } else if l.strip_prefix("%Exn:") is Some(e) {
    if e.has_prefix("%") || e == "?" {
      "may raise an error"
    } else {
      "may raise an error of type " + short_name(e.to_owned())
    }
  } else if l == "%Resume" {
    "calls `resume`"
  } else if l.has_prefix("%var:") {
    "may have the effects of a function that it calls"
  } else {
    "performs " + short_name(l)
  }
}

///|
/// What may leave a term without a value (doc/mbtpp/safe.md, 错误). To the
/// kernel, `raise e` has every type, and so does the call of a function that
/// raises: that is right in code whose type says so, as `T raise E` is not a
/// type of values. So while the kernel checks a term, it notes the errors that
/// may leave it, the `ctl` operations that it performs, and the `break`s; and a
/// function can only do what its type says.

///|
/// One of these. `what`: `%Exn:E` for the error `E`, the name of an effect,
/// `%var:l` for the effect variable at the level `l`, `%break`; `item`: the
/// effect, with its type arguments (`Yield[Int]` is not `Yield[Bool]`);
/// `loose`: maybe it is not for the innermost handler (`is_loose_call`).
priv struct Leaf {
  what : String
  item : Val?
  loose : Bool
}

///|
fn Leaf::new(what : String, item? : Val) -> Leaf {
  { what, item, loose: false, }
}

///|
fn Leaf::with_what(self : Leaf, what : String) -> Leaf {
  { ..self, what, }
}

///|
/// Is `self` the effect `other`, of a row or of a handler in the scope of `c`?
fn Leaf::is_effect(self : Leaf, c : Cxt, other : Leaf) -> Bool {
  if self.what != other.what {
    return false
  }
  match (self.item, other.item) {
    (Some(a), Some(b)) => {
      let goals = level_goals.length()
      let same = same_effect(c, b, a)
      if !same {
        level_goals.truncate(goals)
      }
      same
    }
    _ => true
  }
}

///|
fn leaves_break() -> String {
  "%break"
}

///|
/// How the item `it` of a row, or the variable at its end, is noted. `None`: a
/// call with this effect gives a value.
fn leaf_of(it : Val) -> Leaf? {
  let it = force(it)
  match it {
    VData("%RowNil", _) => None
    VData("%Exn", [(e, _), ..]) => {
      let e = match force(e) {
        VData(d, _) => k_base(d)
        VRigid(l, _) => "%var:" + l.to_string()
        _ => "?"
      }
      Some(Leaf::new("%Exn:" + e))
    }
    VData(n, args) =>
      if may_not_resume(n) {
        Some(
          if args.is_empty() {
            Leaf::new(k_base(n))
          } else {
            Leaf::new(k_base(n), item=it)
          },
        )
      } else {
        None
      }
    VRigid(l, _) => Some(Leaf::new("%var:" + l.to_string()))
    _ => Some(Leaf::new("%var:?"))
  }
}

///|
fn KRun::note(self : KRun, l : Leaf) -> Unit {
  let known = self.leaves
    .iter()
    .any(k => {
      k.what == l.what &&
      k.loose == l.loose &&
      (match (k.item, l.item) {
        (Some(a), Some(b)) => physical_equal(a, b)
        (a, b) => a is None && b is None
      })
    })
  if !known {
    self.leaves.push(l)
  }
}

///|
fn k_note_leaf(l : Leaf) -> Unit {
  krun.val.note(l)
}

///|
/// The term being checked raises an error, or has the call `call`, whose type
/// has the row `row`.
fn k_note_row(c : Cxt, row : Val, call? : Tm) -> Unit {
  let (items, tail) = row_flat(row)
  for it in [..items, tail] {
    if leaf_of(it) is Some(l) {
      let loose = item_effect(it) is Some(_) &&
        call is Some(t) &&
        is_loose_call(c, t, l.what)
      k_note_leaf({ ..l, loose, })
    }
  }
}

///|
/// `th()`, whose effects are what `pass` makes of them outside of it (`None`:
/// they are handled here).
fn[T] k_handling(
  pass : (Leaf) -> Leaf? raise ElabError,
  th : () -> T raise ElabError,
) -> T raise ElabError {
  let before = krun.val.leaves
  let own : Array[Leaf] = []
  krun.val.leaves = own
  defer {
    krun.val.leaves = before
  }
  let r = th()
  let out = own.filter_map(pass)
  krun.val.leaves = before
  out.each(k_note_leaf)
  r
}

///|
/// `l`, unless it is one of those that `handled` says yes to.
fn unless(handled : Bool, l : Leaf) -> Leaf? {
  if handled {
    None
  } else {
    Some(l)
  }
}

///|
/// The context of the arms of a handler, whose capability is at the level
/// `cap`: `has_cap` does not see the capabilities of the `try`.
fn Cxt::outside_try(self : Cxt, cap : Int32) -> Cxt {
  let names = self.names.copy()
  let mut l = cap
  while true {
    let first = names[l].has_prefix(cap_name(""))
    names[l] = "_"
    if first || l == 0 {
      break
    }
    l = l - 1
  }
  { ..self, names, }
}

///|
/// `th` checks the arms of a handler of `ctl` operations. They are where the
/// handlers of their `try` are bound, but what they perform is for the
/// handlers around the `try`.
fn[T] k_outside_try(th : () -> T raise ElabError) -> T raise ElabError {
  k_handling(
    l => {
      Some(if l.what.has_prefix("^") { l } else { l.with_what("^" + l.what) })
    },
    th,
  )
}

///|
/// `th` checks what follows `let x = (a handler of the effect ty)`: the body
/// `body` of the `try`, or the handler of its next effect (`cap_name`).
fn[T] k_try(
  c : Cxt,
  x : String,
  ty : Val,
  body : Tm,
  th : () -> T raise ElabError,
) -> T raise ElabError {
  let first = x.has_prefix(cap_name(""))
  guard (first || x.has_prefix(next_cap_name(""))) && leaf_of(ty) is Some(eff) else {
    return th()
  }
  k_handling(
    l => {
      match l.what.strip_prefix("^") {
        Some(what) if first => Some(l.with_what(what.to_owned()))
        _ => {
          guard l.is_effect(c, eff) else { return Some(l) }
          if l.loose {
            if has_cap(c, c.lvl, ty) {
              return Some(l)
            }
            check_performed_here(c, body, 1, ty)
          }
          None
        }
      }
    },
    th,
  )
}

///|
/// `th` checks the argument of a splice: it runs when the code around it is
/// made, not when that code runs.
fn[T] k_splice(th : () -> T raise ElabError) -> T raise ElabError {
  k_handling(l => Some(l.with_what("$" + l.what)), th)
}

///|
/// `th` checks quoted code. What its splices do is done here.
fn[T] k_quote(th : () -> T raise ElabError) -> T raise ElabError {
  k_handling(
    l => {
      Some(l.with_what(l.what.strip_prefix("$").unwrap_or(l.what).to_owned()))
    },
    th,
  )
}

///|
/// `th` checks the body of a function whose codomain is `ty`.
fn[T] k_function(
  c : Cxt,
  ty : Val,
  th : () -> T raise ElabError,
) -> T raise ElabError {
  let (items, tail) = row_flat(codomain_row(ty))
  let allowed = [..items, tail].filter_map(leaf_of)
  k_handling(
    l => {
      if l.what.has_prefix("$") {
        return Some(l)
      }
      if !allowed
        .iter()
        .any(a => {
          l.is_effect(c, a) ||
          (a.what == "%Exn:Error" && l.what.has_prefix("%Exn:"))
        }) {
        c.fail(
          "a function " +
          show_leaves(l.what) +
          (if l.what == leaves_break() {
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
  if run.leaves.iter().find_first(l => !l.what.has_prefix("$")) is Some(l) {
    c.fail(what + " has to be a value, but it " + show_leaves(l.what))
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

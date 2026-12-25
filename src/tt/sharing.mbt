///|
/// Sharing of computations: evaluation is call by need. A value that can
/// compute (a folded call, a primitive, a blocked match) remembers what
/// `force` found, so a value that is used many times is computed once.
/// Without this, what a program does with the result of a transport (each
/// match on it, each side of a composition) computes the transport again, and
/// nested transports take exponential time.
///
/// What was found depends on state that changes while a program is checked:
/// the solutions of metas, which functions may be unfolded, the bodies of the
/// globals. So a memo has the time when it was made, and
///
/// - `reduces_more` is called when more values compute than before (a meta is
///   solved, a function gets its body): a value that was stuck may not be;
/// - `reduces_less` is called when values may compute to less than before, or
///   to something else (a solution is taken back, other functions may be
///   unfolded, splices start or stop running): all memos are forgotten.
pub(all) enum Memo {
  Unknown
  /// The weak head normal form (when it was found: it may compute further).
  Whnf(Val, Int32)
  /// The value is its own weak head normal form.
  Stuck(Int32)
}

///|
/// The time of the last `reduces_less`. A new check moves it on, rather than
/// setting it back: no memo of an earlier check is valid.
let less_time : Ref[Int32] = @percheck.state(Ref(0), r => r.val = r.val + 1)

///|
/// The time of the last `reduces_more` or `reduces_less` (moved on by a new
/// check too).
let more_time : Ref[Int32] = @percheck.state(Ref(0), r => r.val = r.val + 1)

///|
fn reduces_more() -> Unit {
  more_time.val = more_time.val + 1
}

///|
fn reduces_less() -> Unit {
  reduces_more()
  less_time.val = less_time.val + 1
}

///|
pub fn v_global(n : String, sp : Spine) -> Val {
  VGlobal(n, sp, memo=Unknown)
}

///|
pub fn v_prim(n : String, sp : Spine) -> Val {
  VPrim(n, sp, memo=Unknown)
}

///|
pub fn v_match(
  env : Env,
  vs : Array[Val],
  cls : Array[Clause],
  sp : Spine,
) -> Val {
  VMatch(env, vs, cls, sp, memo=Unknown)
}

///|
fn memo_of(v : Val) -> Memo {
  match v {
    VGlobal(_, _, memo~) | VPrim(_, _, memo~) | VMatch(_, _, _, _, memo~) =>
      memo
    _ => Unknown
  }
}

///|
fn set_memo(v : Val, memo : Memo) -> Unit {
  match v {
    VGlobal(_, _, ..) as x => x.memo = memo
    VPrim(_, _, ..) as x => x.memo = memo
    VMatch(_, _, _, _, ..) as x => x.memo = memo
    _ => ()
  }
}

///|
/// Weak head normal form, as far as metas and folded applications allow.
pub fn force(v : Val) -> Val {
  match memo_of(v) {
    Whnf(w, time) if time == less_time.val => force(w)
    Stuck(time) if time == more_time.val => v
    _ =>
      match compute(v) {
        Some(w) => {
          // (out of time, `w` may be cut short: see timelimit.mbt)
          if timed_out.val is None {
            set_memo(v, Whnf(w, less_time.val))
          }
          w
        }
        None => {
          if timed_out.val is None {
            set_memo(v, Stuck(more_time.val))
          }
          v
        }
      }
  }
}

///|
/// The values of the global constants, with the time when they were computed.
let constants : Map[String, (Val, Int32)] = @percheck.names()

///|
/// The value of the global constant `n`, whose definition is `body`. It is
/// computed once, as the interpreter and the compiled code do: an array that
/// is a constant is one array. `None` if it cannot be run (exec.mbt).
fn constant_val(n : String, body : Tm, imperative : Bool) -> Val? {
  if constants.get(n) is Some((v, time)) && time == less_time.val {
    return Some(v)
  }
  last_unfolded.val = Some(n)
  let v = if imperative {
    exec_call(n, body, 0, [])
  } else {
    Some(eval([], body))
  }
  if v is Some(v) && timed_out.val is None {
    constants.set(n, (v, less_time.val))
  }
  v
}

///|
/// Give the global `g` another definition.
fn GEntry::set_kind(self : GEntry, kind : GKind) -> Unit {
  // (a body, where there was none, makes more values compute)
  let first = self.kind is GFunc(None, _, _)
  self.kind = kind
  if first {
    reduces_more()
  } else {
    reduces_less()
  }
}

///|
fn set_global(name : String, g : GEntry) -> Unit {
  let first = !globals.contains(name)
  globals.set(name, g)
  if first {
    reduces_more()
  } else {
    reduces_less()
  }
}

///|
/// Run splices or a program (`unfold_everything`), or stop.
fn set_running(running : Bool) -> Unit {
  unfold_everything.val = running
  reduces_less()
}

///|
/// Solve the meta `m`.
fn solve_meta(m : Int32, v : Val) -> Unit {
  metas[m].sol = Some(v)
  reduces_more()
}

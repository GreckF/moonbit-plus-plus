///|
/// Running functions with mutable state during type checking. A call of a
/// function whose body has `let mut`, loops, `return`, `raise`, ... is run
/// like the interpreter would run it. The call becomes the value it returns
/// only if the run finishes: a decision on an unknown value (a variable),
/// an error that escapes, an array, an imported MoonBit function or an
/// async function keep the whole call folded, as before. The result depends
/// on the arguments only, so it may stand for the call. `print` is skipped:
/// output does not change the result.

///|
priv suberror ExecStop {
  /// The run cannot go on: the call stays folded.
  XStuck
  Brk
  Cont
  Ret(Val)
  Thrown(Val)
}

///|
/// The variables of a run: their current values, and whether they are
/// `let mut`.
priv struct XEnv {
  vals : Array[Ref[Val]]
  muts : Array[Bool]
}

///|
fn XEnv::push(self : XEnv, v : Val, is_mut : Bool) -> XEnv {
  let vals = self.vals.copy()
  vals.push(Ref(v))
  let muts = self.muts.copy()
  muts.push(is_mut)
  { vals, muts, }
}

///|
fn XEnv::snapshot(self : XEnv) -> Env {
  self.vals.map(r => r.val)
}

///|
fn XEnv::slot(self : XEnv, ix : Int32) -> Int32 {
  self.vals.length() - 1 - ix
}

///|
/// Primitives with effects or on mutable data: a run that uses them stays
/// folded (`%print` is skipped where its result is not used).
fn effectful_prim(p : String) -> Bool {
  p.has_prefix("@mbt:") ||
  p.has_prefix("%array") ||
  p == "%print" ||
  p == "%panic" ||
  p == "%abort"
}

///|
/// Does running the global `n` use an effectful primitive? (Known for the
/// globals asked about.)
let effect_globals : Map[String, Bool] = @percheck.names()

///|
fn reaches_effect(n : String) -> Bool {
  reaches_prim(n, effect_globals, (_, p) => effectful_prim(p))
}

///|
/// Does running the global `n` use a primitive `is_one` of? `known`: the
/// answers until now.
fn reaches_prim(
  n : String,
  known : Map[String, Bool],
  is_one : (String, String) -> Bool,
) -> Bool {
  match known.get(n) {
    Some(b) => return b
    None => ()
  }
  // a function that is being defined may do more
  let mut complete = true
  let seen : Map[String, Bool] = Map([(n, true)])
  let todo = [n]
  let mut found = false
  while !found && todo.pop() is Some(m) {
    match globals.get(m) {
      Some({ kind: GPrim(p, _), .. }) => found = is_one(m, p)
      Some({ kind: GFunc(None, _, _), .. }) => complete = false
      // (a local function that is not registered yet, see localfn.mbt)
      None if !m.has_prefix("%") => complete = false
      Some({ kind: GFunc(Some(b), _, _), .. }) => {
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
  if found || complete {
    known.set(n, found)
  }
  found
}

///|
/// May using the value `v` as a function (or a record of functions) have
/// effects? `made`: the answer for the functions that the rules of transport
/// made, which are not looked into.
fn carries_effect(v : Val, made~ : Bool = true) -> Bool {
  let spine_carries = (sp : Spine) => {
    sp.iter().any(a => carries_effect(a.0, made~))
  }
  match v {
    VLam(_, _, _, { body: Native(n), .. }) => made || n.acts
    VLam(_, _, _, cl) => {
      let used : Map[String, Bool] = Map([])
      collect_globals(cl.body, used)
      used.keys().any(reaches_effect) ||
      applies_local(cl.body) ||
      // what it captures, which it may give to another function
      captures(cl, x => carries_effect(x, made~))
    }
    VGlobal(n, sp, ..) => reaches_effect(n) || spine_carries(sp)
    VCon(_, sp) => spine_carries(sp)
    VPrim(n, sp, ..) =>
      (!is_cubical_prim(n) && reaches_effect(n)) || spine_carries(sp)
    VArrLit(vs) => vs.iter().any(x => carries_effect(x, made~))
    // (what it does depends on what is not known)
    VMatch(_, _, _, _, ..) | VStuck(_, _, _) => true
    _ => false
  }
}

///|
/// Does `t` call a local variable (which may be a function with effects)?
fn applies_local(t : Tm) -> Bool {
  tm_has(t, types=false, x => {
    if x is App(_, _, _) && flatten_app(x).0 is Var(_) {
      Some(true)
    } else {
      None
    }
  })
}

///|
/// The value of a statement or an argument: a program that runs (a splice, or
/// see cubical_run.mbt) computes it once, whether or not it is used. What has
/// no effects is computed when it is used.
fn run_now(v : Val) -> Val {
  match v {
    VGlobal(_, _, ..) | VPrim(_, _, ..) if unfold_everything.val &&
      !only_mentioned.val &&
      carries_effect(v) => force(v)
    _ => v
  }
}

///|
/// The values of `ts`, from left to right, up to the first one that is an
/// error, if a program runs: what comes after it is not computed.
fn run_all(env : Env, ts : Array[Tm]) -> Array[Val] {
  let out : Array[Val] = []
  for t in ts {
    let v = run_now(eval(env, t))
    out.push(v)
    if is_raised(v) {
      break
    }
  }
  out
}

///|
/// Is `v` an error that a running program has raised?
fn is_raised(v : Val) -> Bool {
  unfold_everything.val && !only_mentioned.val && is_raise(v)
}

///|
/// The error that an argument of the call `f` has raised, in a program that
/// runs: the arguments after it are not computed.
fn raised_arg(f : Val) -> Val? {
  guard unfold_everything.val && !only_mentioned.val else { return None }
  let args = match f {
    VPrim("%raise", [_, ..], ..) => return Some(f)
    VGlobal(_, sp, ..) => sp
    VPrim(n, sp, ..) => computed_args(n, sp)
    _ => return None
  }
  match args.iter().find_first(a => a.1 != Impl && is_raise(a.0)) {
    Some((r, _)) => Some(r)
    None => None
  }
}

///|
/// A call with effects that the run could not make (see `run_now`): the
/// program cannot go on without it.
fn is_left(v : Val) -> Bool {
  match v {
    VGlobal(n, sp, ..) if unfold_everything.val =>
      match globals.get(n) {
        Some({ kind: GFunc(_, _, arity), .. }) =>
          sp.length() >= arity && carries_effect(v)
        _ => false
      }
    VPrim(n, sp, ..) if unfold_everything.val =>
      match globals.get(n) {
        Some({ kind: GPrim(p, arity), .. }) =>
          sp.length() >= arity &&
          effectful_prim(p) &&
          // (what the host could not call is reported at the end)
          (cubical() || !p.has_prefix("@mbt:"))
        _ => false
      }
    // (a call of a function that transport made, whose body cannot be run)
    VStuck(_, _, _) | VMatch(_, _, _, _, ..) =>
      unfold_everything.val && !only_mentioned.val
    _ => false
  }
}

///|
/// Does a value use an effectful primitive (or a mutable array)? With
/// `print_ok`, a pending `print` is allowed (a discarded result).
fn has_effect(v : Val, print_ok : Bool) -> Bool {
  let sp_eff = (sp : Spine) => sp.iter().any(a => has_effect(a.0, false))
  match v {
    // quoted code is not run by what makes it (staging.mbt)
    VPrim("%quote", [_, (s, _), (f, _)], ..) => quoted_effect(s, f)
    VPrim(n, sp, ..) =>
      match globals.get(n) {
        Some({ kind: GPrim(p, _), .. }) =>
          if p == "%print" && print_ok {
            false
          } else {
            effectful_prim(p) || sp_eff(sp)
          }
        _ => sp_eff(sp)
      }
    VRigid(_, sp)
    | VFlex(_, sp)
    | VGlobal(_, sp, ..)
    | VData(_, sp)
    | VCon(_, sp) => sp_eff(sp)
    VMatch(env, vs, _, sp, ..) =>
      env.iter().any(x => has_effect(x, false)) ||
      vs.iter().any(x => has_effect(x, false)) ||
      sp_eff(sp)
    // a function that only a run can run (with mutable state) is only run
    // when called (`app_val` does in a program that runs)
    VLam(_, _, _, cl) =>
      !unfold_everything.val &&
      (needs_run(cl.body) || captures(cl, x => has_effect(x, false)))
    VPi(_, _, _, a, cl) =>
      has_effect(a, false) || captures(cl, x => has_effect(x, false))
    VRaises(a, e) => has_effect(a, false) || has_effect(e, false)
    // an array is a value when a splice runs (staging.mbt)
    VArrLit(vs) if unfold_everything.val =>
      vs.iter().any(x => has_effect(x, false))
    VStuck(_, _, _) | VArrLit(_) => true
    VU(_) | VProp | VLit(_) => false
  }
}

///|
/// Does the function `cl` mention a variable outside it whose value satisfies
/// `p`? (Each one is asked once.)
fn captures(cl : Closure, p : (Val) -> Bool) -> Bool {
  let n = cl.env.length()
  let asked = Array::make(n, false)
  var_exists(cl.body, 1, ix => {
    let k = n - 1 - ix
    if k < 0 || asked[k] {
      return false
    }
    asked[k] = true
    p(cl.env[k])
  })
}

///|
/// Does `t` contain a lambda that uses a `let mut` variable of the run? Its
/// value would be captured, not shared, so such a run stays folded.
fn captures_mut(t : Tm, xe : XEnv, depth : Int32, in_lam : Bool) -> Bool {
  let at = (ix : Int32) => {
    in_lam && ix >= depth && xe.muts.get(xe.slot(ix - depth)).unwrap_or(false)
  }
  match t {
    Var(ix) => at(ix)
    Lam(_, _, _, b) => captures_mut(b, xe, depth + 1, true)
    // assigning a variable of the run also shares it
    Assign(ix, v) => at(ix) || captures_mut(v, xe, depth, in_lam)
    _ => tm_any(t, depth, (x, d) => captures_mut(x, xe, d, in_lam))
  }
}

///|
/// Run a call of the function `n` (body `body`, `arity` parameters) on the
/// spine `sp`; `None` if it does not finish (the call stays folded).
fn exec_call(n : String, body : Tm, arity : Int32, sp : Spine) -> Val? {
  if is_async_global(n) || time_up() {
    return None
  }
  last_unfolded.val = Some(n)
  if exec_depth.val == 0 {
    xclosures.clear()
  }
  let mut xe : XEnv = { vals: [], muts: [], }
  let mut b = body
  for k = 0; k < arity; k = k + 1 {
    match b {
      Lam(_, _, _, rest) => {
        xe = xe.push(sp[k].0, false)
        b = rest
      }
      _ => return None
    }
  }
  exec_depth.val = exec_depth.val + 1
  let res = exec(xe, b) catch {
    Ret(v) => v
    // an error that escapes: the call is that error
    Thrown(err) => {
      exec_depth.val = exec_depth.val - 1
      return Some(raise_val(err))
    }
    _ => {
      exec_depth.val = exec_depth.val - 1
      return None
    }
  }
  exec_depth.val = exec_depth.val - 1
  if has_effect(res, false) {
    return None
  }
  Some(app_spine(res, sp[arity:].to_owned()))
}

///|
fn unit_val() -> Val {
  VLit(LUnit)
}

///|
/// Run `t`.
fn exec(xe : XEnv, t : Tm) -> Val raise ExecStop {
  let r = run_now(exec_term(xe, t))
  // a splice runs as the program does: an error that a call gives is
  // thrown, and caught by a `try` of the run (staging.mbt)
  if unfold_everything.val {
    match r {
      VPrim("%raise", [(e, _), ..], ..) => raise Thrown(e)
      _ => ()
    }
  }
  match t {
    App(_, _, _)
    | Match(_, _)
    | Try(_, _)
    | Let(_, _, _, _)
    | LetMut(_, _, _, _)
    | Seq(_, _) =>
      match strict(r) {
        Some(VPrim("%raise", [(e, _), ..], ..)) => raise Thrown(e)
        Some(_) => r
        // the run cannot go on: it may be an error
        None => raise XStuck
      }
    _ => r
  }
}

///|
fn exec_term(xe : XEnv, t : Tm) -> Val raise ExecStop {
  if time_up() {
    raise XStuck
  }
  if !contains_imperative(t) &&
    !calls_run(t) &&
    !captures_mut(t, xe, 0, false) &&
    !(xclosures.length() > 0 && xe.vals.iter().any(r => has_xclo(r.val))) {
    // a pure term: evaluate it with the current values of the variables
    return eval(xe.snapshot(), t)
  }
  match t {
    Var(ix) => xe.vals[xe.slot(ix)].val
    // a function that may be a closure of the run (calls.mbt)
    App(App(App(Global("%call"), row, _), f, _), a, i) => {
      let row = eval(xe.snapshot(), row)
      let f = exec(xe, f)
      let a = exec(xe, a)
      if xclo_index(f) is Some(_) {
        return xapply(f, a, i)
      }
      if known_call(row, f, a) is None {
        raise XStuck
      }
      xapply(force(f), a, i)
    }
    LetMut(_, _, v, b) => exec(xe.push(exec(xe, v), true), b)
    Let(_, _, v, b) => {
      let x = exec(xe, v)
      // the run stops at an `abort`
      if is_abort(x) || is_left(x) {
        raise XStuck
      }
      exec(xe.push(x, false), b)
    }
    Assign(ix, v) => {
      let x = exec(xe, v)
      xe.vals[xe.slot(ix)].val = x
      unit_val()
    }
    // the deferred expression runs however the body is left
    Defer(d, b) => {
      let r = {
        errdefer ignore(exec(xe, d))
        exec(xe, b)
      }
      ignore(exec(xe, d))
      r
    }
    Seq(a, b) => {
      let x = exec(xe, a)
      if has_effect(x, true) || is_left(x) {
        raise XStuck
      }
      exec(xe, b)
    }
    While(c, body, step) => {
      while true {
        if time_up() {
          raise XStuck
        }
        match force(exec(xe, c)) {
          VLit(LBool(true)) => ()
          VLit(LBool(false)) => break
          _ => raise XStuck
        }
        let go_on = try {
          let x = exec(xe, body)
          if is_abort(x) || is_left(x) {
            raise XStuck
          }
          true
        } catch {
          Brk => false
          Cont => true
          e => raise e
        }
        if !go_on {
          break
        }
        ignore(exec(xe, step))
      }
      unit_val()
    }
    Break => raise Brk
    Continue => raise Cont
    Return(v) => raise Ret(exec(xe, v))
    Raise(v) => raise Thrown(exec(xe, v))
    Try(b, cls) =>
      exec(xe, b) catch {
        Thrown(err) =>
          match exec_clauses(xe, [err], cls) {
            Some(v) => v
            None => raise Thrown(err)
          }
        e => raise e
      }
    Match(ss, cls) => {
      let vs = ss.map(s => exec(xe, s))
      match exec_clauses(xe, vs, cls) {
        Some(v) => v
        None => raise XStuck
      }
    }
    // a call of a function that is run (it has mutable state or raises):
    // its errors reach the `try`s of this run
    App(_, _, _) if run_head(t) is Some((n, body, arity)) => {
      let (_, args) = flatten_app(t)
      let vals = args.map(a => (exec(xe, a.0), a.1))
      if time_up() {
        raise XStuck
      }
      last_unfolded.val = Some(n)
      let mut ce : XEnv = { vals: [], muts: [], }
      let mut b = body
      for k = 0; k < arity; k = k + 1 {
        match b {
          Lam(_, _, _, rest) => {
            ce = ce.push(vals[k].0, false)
            b = rest
          }
          _ => raise XStuck
        }
      }
      let r = exec(ce, b) catch {
        Ret(v) => v
        Brk | Cont => raise XStuck
        e => raise e
      }
      xapply_spine(r, vals[arity:].to_owned())
    }
    // a call that may get a closure of the run (the arguments are run
    // first: a lambda argument may be the first such closure)
    App(_, _, _) if global_call(t) is Some((n, body, arity)) => {
      let (_, args) = flatten_app(t)
      let vals = args.map(a => (exec(xe, a.0), a.1))
      if !vals.iter().any(v => has_xclo(v.0)) {
        return app_spine(global_val(n), vals)
      }
      last_unfolded.val = Some(n)
      let mut ce : XEnv = { vals: [], muts: [], }
      let mut b = body
      for k = 0; k < arity; k = k + 1 {
        match b {
          Lam(_, _, _, rest) => {
            ce = ce.push(vals[k].0, false)
            b = rest
          }
          _ => raise XStuck
        }
      }
      let r = exec(ce, b) catch {
        Ret(v) => v
        Brk | Cont => raise XStuck
        e => raise e
      }
      xapply_spine(r, vals[arity:].to_owned())
    }
    // the marker of a handler of `ctl` operations: fresh in the run
    App(Global("%effect_marker"), _, _) => {
      exec_markers.val = exec_markers.val + 1
      VLit(LInt(exec_markers.val))
    }
    App(f, a, i) => {
      let f = exec(xe, f)
      let a = match mentioned_arg(f, xe.snapshot(), a) {
        Some(a) => a
        None => exec(xe, a)
      }
      xapply(f, a, i)
    }
    // a lambda that uses a `let mut` variable shares it: a closure of the
    // run, which cannot leave it (a handler updating a variable)
    Lam(_, _, _, _) =>
      if captures_mut(t, xe, 0, false) {
        xclosures.push((xe, t))
        xclo_val(xclosures.length() - 1)
      } else {
        eval(xe.snapshot(), t)
      }
    // arrays are mutable: not run, except by a splice (staging.mbt), where
    // each evaluation makes an array
    ArrayLit(es) =>
      if unfold_everything.val {
        VArrLit(es.map(e => exec(xe, e)))
      } else {
        raise XStuck
      }
    Global(_) | Lit(_) | U(_) | PropU | Pi(_, _, _, _, _) | Raises(_, _) =>
      eval(xe.snapshot(), t)
    _ => raise XStuck
  }
}

///|
/// Run the first clause that matches `vs`; `None` if none does.
fn exec_clauses(
  xe : XEnv,
  vs : Array[Val],
  cls : Array[Clause],
) -> Val? raise ExecStop {
  for cl in cls {
    let out : Array[Val] = []
    let mut ok = true
    for k = 0; k < cl.pats.length(); k = k + 1 {
      match match_pat(cl.pats[k], vs[k], out) {
        Matched => ()
        Failed => {
          ok = false
          break
        }
        Stuck => raise XStuck
      }
    }
    if !ok {
      continue
    }
    let mut xe2 = xe
    for v in out {
      xe2 = xe2.push(v, false)
    }
    match cl.cond {
      Some(g) =>
        match force(exec(xe2, g)) {
          VLit(LBool(true)) => ()
          VLit(LBool(false)) => continue
          _ => raise XStuck
        }
      None => ()
    }
    return Some(exec(xe2, cl.body))
  }
  None
}

///|
/// A saturated call of a function that a run runs itself (with mutable state,
/// or raising errors): its name, body and arity.
fn run_head(t : Tm) -> (String, Tm, Int32)? {
  let (h, args) = flatten_app(t)
  match h {
    Global(n) =>
      match globals.get(n) {
        Some({ kind: GFunc(Some(body), imp, arity), .. }) if args.length() >=
          arity &&
          arity > 0 &&
          (imp || fn_raises(n, arity) || n.has_prefix("%eff_")) &&
          !is_async_global(n) &&
          can_unfold(n) => Some((n, body, arity))
        _ => None
      }
    _ => None
  }
}

///|
/// Does the function `n` (of `arity` parameters) raise errors?
fn fn_raises(n : String, arity : Int32) -> Bool {
  match globals.get(n) {
    Some(g) => {
      let mut t = g.ty
      for _ in 0..<arity {
        match t {
          Pi(_, _, _, _, b) => t = b
          _ => return false
        }
      }
      t is Raises(_, e) && tm_effect(e).1 is Some(_)
    }
    None => false
  }
}

///|
/// Does `t` call (outside of lambdas) a function that a run runs itself?
fn calls_run(t : Tm) -> Bool {
  match t {
    App(f, a, _) => run_head(t) is Some(_) || calls_run(f) || calls_run(a)
    Let(_, _, v, b) => calls_run(v) || calls_run(b)
    Match(ss, cls) =>
      ss.iter().any(calls_run) ||
      cls
      .iter()
      .any(cl => cl.cond.map(calls_run).unwrap_or(false) || calls_run(cl.body))
    _ => false
  }
}

///|
/// Closures of the current run that share its `let mut` variables: their
/// environment and lambda. They are values `%xclo(k)`, which keep the run
/// from finishing if they are in its result.
/// Not reset by `setup`: cleared when a run starts (at `exec_depth` 0).
let xclosures : Array[(XEnv, Tm)] = []

///|
/// The nesting of runs (the closures are dropped when a run starts at 0).
let exec_depth : Ref[Int32] = @percheck.cell(0)

///|
/// The markers given to the handlers of `ctl` operations in the current run.
/// Not reset by `setup`: set to 0 when a run starts (at `exec_depth` 0).
let exec_markers : Ref[Int32] = Ref(0)

///|
fn xclo_val(k : Int32) -> Val {
  VStuck([], App(Global("%xclo"), Lit(LInt(k)), Expl), [])
}

///|
fn xclo_index(v : Val) -> Int32? {
  match v {
    VStuck(_, App(Global("%xclo"), Lit(LInt(k)), _), []) => Some(k)
    _ => None
  }
}

///|
/// Does a value hold a closure of the run? (Closures share their environments:
/// each is looked at once.) `called`: a call of one, that has not been made.
fn has_xclo(v : Val, called~ : Bool = false) -> Bool {
  let seen : Array[Env] = []
  letrec in_env = (env : Env) => {
    if seen.iter().any(e => physical_equal(e, env)) {
      return false
    }
    seen.push(env)
    env.iter().any(go)
  }
  and in_spine = (sp : Spine) => sp.iter().any(a => go(a.0))
  and go = (v : Val) => {
    match v {
      VStuck(_, App(Global("%xclo"), _, _), sp) => !called || !sp.is_empty()
      VStuck(env, _, sp) => in_env(env) || in_spine(sp)
      VCon(_, sp)
      | VData(_, sp)
      | VRigid(_, sp)
      | VFlex(_, sp)
      | VGlobal(_, sp, ..)
      | VPrim(_, sp, ..) => in_spine(sp)
      VLam(_, _, _, cl) => in_env(cl.env)
      VMatch(env, vs, _, sp, ..) =>
        in_env(env) || vs.iter().any(go) || in_spine(sp)
      VArrLit(vs) => vs.iter().any(go)
      _ => false
    }
  }
  go(v)
}

///|
/// A saturated call of a global function with a body: its name, body and
/// arity.
fn global_call(t : Tm) -> (String, Tm, Int32)? {
  let (h, args) = flatten_app(t)
  match h {
    Global(n) => called_body(n, args.length()).map(b => (n, b.0, b.1))
    _ => None
  }
}

///|
/// The body and the arity of the global `n`, if a call of it with `nargs`
/// arguments can be run.
fn called_body(n : String, nargs : Int32) -> (Tm, Int32)? {
  match globals.get(n) {
    Some({ kind: GFunc(Some(body), _, arity), .. }) if nargs >= arity &&
      arity > 0 &&
      !is_async_global(n) &&
      can_unfold(n) => Some((body, arity))
    _ => None
  }
}

///|
/// Apply a value to arguments, running the closures of the run.
fn xapply_spine(f : Val, sp : Spine) -> Val raise ExecStop {
  let mut v = f
  for a in sp {
    v = xapply(v, a.0, a.1)
  }
  v
}

///|
/// Apply a value to an argument in a run: closures of the run, and lambdas
/// that get or hold them or have mutable state, are run. The evaluator cannot
/// call them: what it gives a closure to (a variable, a function that a rule
/// made) stops the run, unless it only keeps it.
fn xapply(fv : Val, av : Val, i : Icit) -> Val raise ExecStop {
  let run_body = (ce : XEnv, body : Tm) => {
    exec(ce.push(av, false), body) catch {
      Ret(v) => v
      Brk | Cont => raise XStuck
      e => raise e
    }
  }
  let lam_env = (cl : Closure) => {
    let ce : XEnv = {
      vals: cl.env.map(v => Ref(v)),
      muts: cl.env.map(_ => false),
    }
    ce
  }
  match force(fv) {
    // a closure sharing the state of the run
    VStuck(_, _, []) as c if xclo_index(c) is Some(k) => {
      let (ce, lam) = xclosures[k]
      match lam {
        Lam(_, _, _, body) => run_body(ce, body)
        _ => raise XStuck
      }
    }
    // a lambda that gets or holds such a closure: run its body
    VLam(_, _, _, cl) if xclosures.length() > 0 &&
      (has_xclo(av) || cl.env.iter().any(v => has_xclo(v))) =>
      run_body(lam_env(cl), cl.body)
    // a lambda with mutable state: run its body
    VLam(_, _, _, cl) if contains_imperative(cl.body) =>
      run_body(lam_env(cl), cl.body)
    // (a function that gets its last argument)
    VGlobal(n, sp, ..) if xclosures.length() > 0 &&
      (has_xclo(av) || sp.iter().any(a => has_xclo(a.0))) &&
      called_body(n, sp.length() + 1) is Some((body, arity)) &&
      arity == sp.length() + 1 => {
      let mut b = body
      let mut ce : XEnv = { vals: [], muts: [], }
      for a in [..sp, (av, i)] {
        guard b is Lam(_, _, _, rest) else { raise XStuck }
        ce = ce.push(a.0, false)
        b = rest
      }
      run_body(ce, b)
    }
    f if xclosures.length() > 0 => {
      let r = app_val(f, av, i)
      if has_xclo(r, called=true) || (gives_away(f) && has_xclo(av)) {
        raise XStuck
      }
      r
    }
    f => app_val(f, av, i)
  }
}

///|
/// Is `f` a function that is not known, which may call what it is given?
fn gives_away(f : Val) -> Bool {
  match f {
    VCon(_, _) | VData(_, _) | VLam(_, _, _, _) => false
    // (without all its arguments)
    VGlobal(n, sp, ..) | VPrim(n, sp, ..) => sp.length() + 1 >= global_arity(n)
    _ => true
  }
}

///|
/// Does `t` have constructs that evaluation cannot handle, only a run (like
/// `contains_imperative`, but `a; b`, `try` and `raise` are evaluated)?
fn needs_run(t : Tm) -> Bool {
  has_statements(t, evaluated=true)
}

///|
/// Is `v` the value of code that the type checker cannot compute, as it has a
/// `let mut`, a loop or a `return`? Nothing is known of it, not even that it is
/// equal to itself: a variable for it stands for itself.
fn only_runs(v : Val) -> Bool {
  let go = (sp : Spine) => sp.iter().any(a => only_runs(a.0))
  match v {
    VStuck(_, _, _) => true
    VMatch(_, vs, cls, sp, ..) =>
      vs.iter().any(only_runs) ||
      go(sp) ||
      cls
      .iter()
      .any(cl => {
        tm_has(cl.body, types=false, x => {
          match x {
            Lam(_, _, _, _) => Some(false)
            _ => if is_statement(x) { Some(true) } else { None }
          }
        })
      })
    VGlobal(_, sp, ..) | VPrim(_, sp, ..) | VRigid(_, sp) | VFlex(_, sp) =>
      go(sp)
    VCon(_, sp) => go(sp)
    _ => false
  }
}

///|
/// Run the function `f` of a splice on arguments, as the program would (it
/// may have mutable state): its value, an error as `%raise`, or `None` if it
/// cannot be run to the end. Used when MoonBit calls it back (ffi.mbt).
fn run_callback(f : Val, args : Array[Val]) -> Val? {
  let mut v = f
  try {
    for a in args {
      v = xapply(v, a, Expl)
    }
    Some(force(v))
  } catch {
    Thrown(e) => Some(raise_val(e))
    _ => None
  }
}

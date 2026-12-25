///|
/// Running programs of cubical type theory. The interpreter and the compiled
/// code erase types, but transport and composition compute on types
/// (`transp((i) => ua(e)(i), i0, x)` applies `e`). So a program that uses
/// them is run by the evaluator of the type checker, as splices are
/// (staging.mbt); the others are run by the interpreter, which knows what is
/// left: eliminators (cubical_match.mbt), paths and the ends of the interval.

///|
/// The primitives that need types to compute, or make values that do.
fn is_kan_prim(n : String) -> Bool {
  match n {
    "%i0"
    | "%i1"
    | "%imin"
    | "%imax"
    | "%ineg"
    | "%one"
    | "%plam"
    | "%papp"
    | "%I"
    | "%IsOne"
    | "%PathP"
    | "%Sub" => false
    _ => is_cubical_prim(n) && !case_infos.contains(n)
  }
}

///|
/// Does running the global `name` need the evaluator?
pub fn needs_evaluator(name : String) -> Bool {
  if !cubical() {
    return false
  }
  let seen : Map[String, Bool] = Map([(name, true)])
  let todo = [name]
  while todo.pop() is Some(n) {
    if is_kan_prim(n) || is_path_con(n) {
      return true
    }
    if globals.get(n) is Some({ kind: GFunc(Some(b), _, _), .. }) {
      let used : Map[String, Bool] = Map([])
      collect_globals(b, used)
      for m in used.keys() {
        if !seen.contains(m) {
          seen.set(m, true)
          todo.push(m)
        }
      }
    }
  }
  false
}

///|
/// Run the global `name` with the evaluator. Returns the error that stopped
/// it, if any.
pub fn run_with_evaluator(name : String, write : (String) -> Unit) -> String? {
  let echo = staging_echo.val
  staging_echo.val = false
  staging_output.clear()
  aborted.val = None
  set_running(true)
  let r = match force(global_val(name)) {
    VPrim("%raise", [(e, _), ..], ..) => raise_val(computed(e))
    r => r
  }
  set_running(false)
  staging_echo.val = echo
  for s in staging_output {
    write(s)
  }
  staging_output.clear()
  match r {
    VPrim("%raise", [(e, _), ..], ..) =>
      Some("uncaught error: " + show_tm([], quote(0, e)))
    VGlobal(_, _, ..)
    | VStuck(_, _, _)
    | VMatch(_, _, _, _, ..)
    | VPrim(_, _, ..) =>
      Some(
        match aborted.val {
          Some(msg) => "runtime error: " + msg
          None =>
            "cannot run " +
            name +
            ": it uses transport or composition, so it is run by the type checker, which cannot run this (`moonpp run --compiled` can)"
        },
      )
    _ => None
  }
}

///|
/// `v` with its data computed (values are lazy).
fn computed(v : Val) -> Val {
  match force(v) {
    VCon(n, sp) => VCon(n, sp.map(a => (computed(a.0), a.1)))
    w => w
  }
}

///|
/// The message of the `abort` that stopped the run.
let aborted : Ref[String?] = @percheck.cell(None)

///|
/// How the arguments of the eliminator `n` are laid out: the number of the
/// arguments before the branches, the constructors of the branches and the
/// number of the indices between those and the scrutinee, which are implicit.
pub fn eliminator_layout(n : String) -> (Int32, Array[String], Int32)? {
  match case_infos.get(n) {
    Some(ci) => Some((1 + ci.ndeps, ci.cons, ci.nvars))
    None => None
  }
}

///|
/// Entry points of the online playground (built with `--target js`).
/// Each takes the source of a single file `main.mbtpp`.
let file : String = "main.mbtpp"

///|
/// Type check; returns "ok" or the first error.
pub fn check(src : String) -> String {
  @tt.check_program(file, src) catch {
    @tt.CheckError(msg) => return msg
  }
  "ok"
}

///|
/// Type check and run with the interpreter; returns the output (and the
/// error, if any).
pub fn run(src : String) -> String {
  @tt.check_program(file, src) catch {
    @tt.CheckError(msg) => return msg
  }
  let buf = StringBuilder()
  @interp.run_main(s => buf.write_string(s)) catch {
    @interp.RunError(msg) => buf.write_string(msg)
  }
  buf.to_string()
}

///|
/// Type check and compile to MoonBit; returns the generated files (one
/// `// ==== name ====` section each), or
/// an error starting with "error".
pub fn compile(src : String) -> String {
  @tt.check_program(file, src) catch {
    @tt.CheckError(msg) => return "error: " + msg
  }
  @codegen.generate([]) catch {
    @codegen.CodegenError(msg) => "error: cannot compile: " + msg
  }
}

///|
/// The runtime support file of compiled programs (`mbtpp_runtime.mbt`).
pub fn runtime() -> String {
  @codegen.runtime_code()
}

///|
/// The type of the name at a position (from 1) of the last checked program,
/// as `x : T`; "" when there is none.
pub fn type_at(line : Int32, col : Int32) -> String {
  for n in @tt.name_infos {
    let (k, l) = @tt.split_pos(n.pos)
    if k == 0 &&
      l == line &&
      n.pos.col <= col &&
      col < n.pos.col + n.name.length() {
      return (n.show)()
    }
  }
  ""
}

///|
fn show_goals(goals : Array[@tt.GoalInfo]) -> String {
  goals
  .map(g => {
    let lines = g.hyps.copy()
    lines.push("⊢ " + g.goal)
    lines.join("\n")
  })
  .join("\n\n")
}

///|
/// The goals of the tactic proof around a line (from 1) of the last checked
/// program: after the last tactic up to that line. "" when the line is in no
/// proof, "done" when no goals are left, and "failed" followed by the goals
/// before it when the tactic failed.
pub fn goals_at(line : Int32) -> String {
  // the last proof that starts at or before the line
  let mut found : (Int32, @tt.ProofInfo)? = None
  for p in @tt.proof_infos {
    let (k, l) = @tt.split_pos(p.pos)
    if k == 0 &&
      l <= line &&
      (found is None || (found is Some((b, _)) && l >= b)) {
      found = Some((l, p))
    }
  }
  guard found is Some((_, proof)) else { return "" }
  let mut goals = proof.start
  let mut last = 0
  for t in proof.tactics {
    let (_, l) = @tt.split_pos(t.0)
    last = l
    if l > line {
      break
    }
    match t.1 {
      Some(gs) => goals = gs
      None => return "failed\n" + show_goals(goals)
    }
  }
  // (the closing brace belongs to the proof)
  if line > last + 1 {
    return ""
  }
  if goals.is_empty() {
    "done"
  } else {
    show_goals(goals)
  }
}

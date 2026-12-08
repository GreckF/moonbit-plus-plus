///|
/// The entries of a field of the report, each shown with the given keys.
fn ide_field(report : Json, field : String, keys : Array[String]) -> String {
  guard report is Object(m) && m.get(field) is Some(Array(xs)) else {
    return "no " + field
  }
  xs
  .map(x => {
    guard x is Object(o) else { return x.stringify() }
    keys
    .map(k => {
      match o.get(k) {
        Some(String(s)) => s
        Some(v) => v.stringify()
        None => "-"
      }
    })
    .join(" | ")
  })
  .join("\n")
}

///|
test "ide: symbols, hover types and definitions" {
  let r = ide_report(
    "a.mbtpp",
    [
      (
        "a.mbtpp",
        (
          #|fn double(x : Int) -> Int { x + x }
          #|
          #|fn main { println(double(2)) }
        ),
      ),
    ],
    [],
  )
  inspect(ide_field(r, "diagnostics", ["severity", "message"]), content="")
  inspect(
    ide_field(r, "symbols", ["name", "kind", "line", "col"]),
    content=(
      #|double | fn | 1 | 1
      #|main | fn | 3 | 1
    ),
  )
  // `double` in `main`: its type, and where it is defined
  let uses = ide_field(r, "names", ["line", "col", "len", "type", "def"])
    .split("\n")
    .filter(l => l.has_prefix("3 | "))
    .map(l => l.to_owned())
    .collect()
  debug_inspect(
    uses,
    content=(
      #|[
      #|  "3 | 11 | 7 | println : [T : Type, _inst_T : Show(T)](x : T) -> Unit | -",
      #|  "3 | 19 | 6 | double : (x : Int) -> Int | {\"file\":\"a.mbtpp\",\"line\":1,\"col\":1}",
      #|]
    ),
  )
}

///|
test "ide: a type error is a diagnostic at its position" {
  let r = ide_report(
    "a.mbtpp",
    [("a.mbtpp", "fn f() -> Int {\n  \"one\"\n}")],
    [],
  )
  inspect(
    ide_field(r, "diagnostics", ["file", "line", "col", "severity"]),
    content="a.mbtpp | 2 | 3 | error",
  )
}

///|
test "ide: errors are reported in the file they are in" {
  let r = ide_report(
    "b.mbtpp",
    [
      ("a.mbtpp", "fn one() -> Int { 1 }"),
      ("b.mbtpp", "fn two() -> Int { one() + true }"),
    ],
    [],
  )
  inspect(
    ide_field(r, "diagnostics", ["file", "line", "severity"]),
    content="b.mbtpp | 1 | error",
  )
  inspect(ide_field(r, "files", []), content="\"a.mbtpp\"\n\"b.mbtpp\"")
}

///|
test "ide: imports that cannot be loaded" {
  let r = ide_report(
    "a.mbtpp",
    [("a.mbtpp", "fn main { () }")],
    [],
    import_error="no such package: u/missing",
  )
  inspect(
    ide_field(r, "diagnostics", ["line", "col", "severity", "message"]),
    content="1 | 1 | error | no such package: u/missing",
  )
}

///|
test "ide: the goals of a tactic proof" {
  let r = ide_report(
    "a.mbtpp",
    [
      (
        "a.mbtpp",
        (
          #|lemma zero_add : forall n : Nat, Z + n === n = proof {
          #|  intros n
          #|  rfl
          #|}
        ),
      ),
    ],
    [],
  )
  inspect(ide_field(r, "diagnostics", ["message"]), content="")
  inspect(
    ide_field(r, "proofs", ["line", "start", "tactics"]),
    content=(
      #|1 | [{"hyps":[],"goal":"(n : Nat) -> (0 + n) === n"}] | [{"line":2,"col":3,"goals":[{"hyps":["n : Nat"],"goal":"(0 + n) === n"}]},{"line":3,"col":3,"goals":[]}]
    ),
  )
}

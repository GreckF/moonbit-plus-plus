///|
/// Safe mode (doc/mbtpp/safe.md): the extension `safe` makes MoonBit++ a
/// consistent theory. It switches on the checks below, which can also be
/// switched on one by one:
///
/// - `positivity`: datatypes are strictly positive (positivity.mbt);
/// - `termination`: recursion is structural, except in `#partial` functions,
///   and what may not return a value has an inhabited type
///   (termination.mbt, kernel_partial.mbt);
/// - `purity`: types do not depend on what is only known when the program
///   runs (kernel_purity.mbt);
/// - `type-in-type(off)`: universes have levels (kernel.mbt);
/// - `axioms(off)`: no `= "%axiom"` nor other primitives outside of the
///   Prelude.

///|
/// The checks of a package. All are off by default.
priv struct Checks {
  positivity : Bool
  termination : Bool
  purity : Bool
  universes : Bool
  no_axioms : Bool
}

///|
let checks : Ref[Checks] = @percheck.cell({
  positivity: false,
  termination: false,
  purity: false,
  universes: false,
  no_axioms: false,
})

///|
/// Is `safe` on (or are all its checks)?
fn Checks::all(self : Checks) -> Bool {
  self.positivity &&
  self.termination &&
  self.purity &&
  self.universes &&
  self.no_axioms
}

///|
/// The switches of the checks of `safe`, each with the position that is
/// safe.
let safe_switches : Array[(String, Bool)] = [
  ("positivity", true),
  ("termination", true),
  ("purity", true),
  ("type-in-type", false),
  ("axioms", false),
]

///|
fn show_switch(name : String, on : Bool) -> String {
  name + (if on { "(on)" } else { "(off)" })
}

///|
/// What the extensions `names` (with their positions, switched on or off)
/// say: the level of cubical type theory (see `cubical_level`), and the
/// checks.
fn read_extensions(
  names : Array[(Pos, String, Bool)],
) -> (Int32, Checks) raise ElabError {
  let set : Map[String, Bool] = Map([])
  let mut level = 0
  for x in names {
    let (p, n, on) = x
    let is_switch = safe_switches.iter().any(s => s.0 == n)
    if !is_switch && !["cubical", "set-level-cubical", "safe"].contains(n) {
      raise ElabError(
        p,
        "unknown extension " +
        n +
        " (the extensions are cubical, set-level-cubical, safe and its checks: " +
        safe_switches.map(s => s.0).join(", ") +
        ")",
      )
    }
    if set.get(n) is Some(before) && before != on {
      raise ElabError(p, "the extension " + n + " is switched both on and off")
    }
    set.set(n, on)
    let l = match n {
      "cubical" if on => 1
      "set-level-cubical" if on => 2
      _ => continue
    }
    if level != 0 && level != l {
      raise ElabError(
        p, "the extensions cubical and set-level-cubical cannot be used together",
      )
    }
    level = l
  }
  let safe = set.get("safe") is Some(true)
  if safe {
    for x in names {
      for s in safe_switches {
        if x.1 == s.0 && x.2 != s.1 {
          raise ElabError(
            x.0,
            show_switch(x.1, x.2) +
            " cannot be used with safe, which needs " +
            show_switch(s.0, s.1) +
            " (without safe, each check can be switched on alone)",
          )
        }
      }
    }
  }
  let strict = (n : String, on : Bool) => safe || set.get(n) == Some(on)
  (
    level,
    {
      positivity: strict("positivity", true),
      termination: strict("termination", true),
      purity: strict("purity", true),
      universes: strict("type-in-type", false),
      no_axioms: strict("axioms", false),
    },
  )
}

///|
/// The checks that `self` has and `other` does not, as switches.
fn Checks::missing_in(self : Checks, other : Checks) -> Array[String] {
  let out : Array[String] = []
  if self.positivity && !other.positivity {
    out.push("positivity(on)")
  }
  if self.termination && !other.termination {
    out.push("termination(on)")
  }
  if self.purity && !other.purity {
    out.push("purity(on)")
  }
  if self.universes && !other.universes {
    out.push("type-in-type(off)")
  }
  if self.no_axioms && !other.no_axioms {
    out.push("axioms(off)")
  }
  out
}

///|
/// Is something checked after the elaborator?
fn Checks::any(self : Checks) -> Bool {
  self.positivity ||
  self.termination ||
  self.purity ||
  self.universes ||
  self.no_axioms
}

///|
/// The bodies of the definitions as they were elaborated: with their
/// universe levels, and before they are lowered (`lower_body`,
/// `hoist_splices`). Kept for the checks of safe mode. (The types are those
/// of `globals`.)
let raw_bodies : Map[String, Tm] = @percheck.names()

///|
/// The universe levels of the declarations: written (`f.{u, v}`), or those
/// that the type mentions.
let level_params : Map[String, Array[String]] = @percheck.names()

///|
/// The declarations whose universe levels are written.
let level_params_written : Map[String, Bool] = @percheck.names()

///|
/// The `#partial` functions.
let partial_fns : Map[String, Bool] = @percheck.names()

///|
/// Where the impls are.
let impl_pos : Map[String, Pos] = @percheck.names()

///|
/// Where a definition is, for the errors of the checks.
fn def_pos(name : String) -> Pos {
  if name.strip_prefix("%path:") is Some(c) {
    return def_pos(c.to_owned())
  }
  match (decl_pos.get(name), impl_pos.get(name)) {
    (Some(p), _) | (_, Some(p)) => p
    _ => {
      // `f$go$1` and `f$default$x` are in `f`, `D::mk` is in `D`
      for sep in ["$", "::"] {
        match name.rev_find(sep) {
          Some(i) if i > 0 =>
            return def_pos(name.unsafe_substring(start=0, end=i))
          _ => ()
        }
      }
      { line: 0, col: 0, }
    }
  }
}

///|
/// `name` was made for the definition `owner`: it is in the same file.
fn made_for(name : String, owner : String) -> Unit {
  if global_files.get(owner) is Some(f) {
    global_files.set(name, f)
  }
}

///|
/// Is `name` defined by the package (not by the Prelude nor an import)?
fn is_user_def(name : String) -> Bool {
  match global_files.get(name) {
    Some(f) => f != "<prelude>"
    // (for what the elaborator makes, see `made_for`)
    None => decl_pos.contains(name) || impl_pos.contains(name)
  }
}

///|
/// The extensions of a package, given by its configuration (`extensions`) and
/// by its files (`srcs`), as in its configuration.
pub fn package_switches(
  extensions : Array[String],
  srcs : Array[String],
) -> Array[String] {
  let out = extensions.copy()
  for src in srcs {
    let found = @parser.parse_extensions(src) catch { _ => [] }
    for x in found {
      out.push(show_switch(x.1, x.2))
    }
  }
  out
}

///|
/// Do the extensions of a package (see `package_switches`) switch on checks,
/// which its imports need too?
pub fn has_checks(extensions : Array[String]) -> Bool {
  let exts = listed_extensions(extensions) catch { _ => return false }
  let (_, on) = read_extensions(exts) catch { _ => return false }
  on.any()
}

///|
/// What a package proves depends on what it imports: the checks `on` of a
/// package must be on in the packages that it imports (which are checked
/// with them, see `check_files` in moonpp).
fn check_imports(
  on : Checks,
  level : Int32,
  exts : Array[(Pos, String, Bool)],
  imports : Array[Import],
) -> Unit raise ElabError {
  guard on.any() else { return }
  let pos = match exts.iter().find_first(x => x.0.line > 0) {
    Some(x) => x.0
    // (given by the configuration of the package)
    None => { line: file_stride + 1, col: 1, }
  }
  for im in imports {
    guard im.extensions is Some(l) else {
      raise ElabError(
        pos,
        "a package with " +
        on.show() +
        " can only import packages with " +
        on.show() +
        ", but " +
        im.path +
        " is a MoonBit package, which has no such checks",
      )
    }
    let (their_level, theirs) = read_extensions(listed_extensions(l)) catch {
      ElabError(_, msg) | CheckError(msg) =>
        raise ElabError(pos, "in " + im.path + ": " + msg)
      _ => raise ElabError(pos, "in " + im.path + ": bad extensions")
    }
    // `cubical` has univalence, the other modes have the K rule (or lemmas
    // proved with it): together they are inconsistent
    if (their_level == 1) != (level == 1) {
      raise ElabError(
        pos,
        "this package and " +
        im.path +
        " cannot be used together: " +
        (if their_level == 1 { im.path + " is" } else { "this one is" }) +
        " checked with cubical, which has univalence, and the other one is not, so it may use the K rule",
      )
    }
    let missing = on.missing_in(theirs)
    if !missing.is_empty() {
      raise ElabError(
        pos,
        "a package with " +
        on.show() +
        " can only import packages with " +
        on.show() +
        ", but " +
        im.path +
        " is not checked with " +
        missing.join(", "),
      )
    }
  }
}

///|
fn Checks::show(self : Checks) -> String {
  if self.all() {
    return "#extension(safe)"
  }
  let none : Checks = {
    positivity: false,
    termination: false,
    purity: false,
    universes: false,
    no_axioms: false,
  }
  "#extension(" + self.missing_in(none).join(", ") + ")"
}

///|
/// Proofs are erased from the compiled program, with what is in them: an
/// argument of a proof cannot have effects, as `run` would perform them and
/// the program would not. For the type checker, `lemma(perform Op())` would
/// speak of a value that `Op` may never give.

///|
/// What running a piece of code does, other than giving a value.
priv enum RunEffect {
  /// It assigns the variable of this level.
  Assigns(Int32)
  /// It performs an effect: `%Exn` for errors, "" for an effect variable.
  Performs(String)
  /// It calls a function that gives `Unit`, for what the function does.
  Acts
  /// It calls this function, which may do something, too.
  Calls(String)
}

///|
/// The effects of the code elaborated until now. (Not those of lambdas,
/// which only have them when they are called, nor of types, which do not
/// run.)
let run_effects : Array[RunEffect] = @percheck.array()

///|
/// Do the functions asked about write arrays or `mut` fields, print, or call
/// foreign functions?
let acting_globals : Map[String, Bool] = @percheck.map()

///|
/// Does the primitive `p` do something that can be seen later?
fn acts(p : String) -> Bool {
  p.has_prefix("@mbt:") ||
  p == "%print" ||
  (
    p.has_prefix("%array") &&
    !(p is ("%array_get" | "%array_length" | "%array_make" | "%array_new"))
  )
}

///|
fn note_run_effect(cxt : Cxt, e : RunEffect) -> Unit {
  if !cxt.in_type {
    run_effects.push(e)
  }
}

///|
/// Forget the effects since `run_effects` had `before` elements that `gone`
/// says are not effects of the code around it (they are handled there).
fn forget_effects(before : Int32, gone : (RunEffect) -> Bool) -> Unit {
  let kept = run_effects[before:].to_owned().filter(e => !gone(e))
  run_effects.truncate(before)
  run_effects.append(kept)
}

///|
/// Does the code elaborated in `cxt` since `run_effects` had `before`
/// elements have effects? Assigning a variable of its own is not one.
fn has_run_effects(cxt : Cxt, before : Int32) -> Bool {
  !cxt.in_type &&
  run_effects[before:]
  .iter()
  .any(e => {
    match e {
      Assigns(l) => l < cxt.lvl
      Calls(n) => reaches_prim(n, acting_globals, acts)
      _ => true
    }
  })
}

///|
/// `t : ty`, elaborated since `run_effects` had `before` elements: an error
/// if it is a proof and has effects.
fn check_pure_proof(
  cxt : Cxt,
  ty : Val,
  before : Int32,
) -> Unit raise ElabError {
  if has_run_effects(cxt, before) && is_prop_type(cxt.ltypes(), ty) {
    cxt.fail(
      "a proof has effects (it assigns a variable, raises an error, performs an operation, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs\nhint: give the value a name with `let` first",
    )
  }
}

///|
/// The context of a type in the code of `self`. A type does not run, so the
/// `try`s around it do not handle what it performs.
fn Cxt::type_scope(self : Cxt) -> Cxt {
  if self.in_type {
    self
  } else {
    {
      ..self,
      in_type: true,
      handled: [],
      eff_row: row_nil(),
      can_async: false,
    }
  }
}

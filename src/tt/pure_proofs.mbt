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
  /// It performs an effect (an item of a row, or an effect variable), maybe for
  /// another handler than the innermost one (`is_loose_call`).
  Performs(Val, Bool)
  /// It calls a function that gives `Unit`, for what the function does.
  Acts
  /// It mentions a variable whose value has a lambda that does such things.
  Mentions
  /// It leaves the function (which does not give a proof, or all of it would
  /// be erased), or a loop.
  Returns
  Breaks
  /// It calls this function, which may do something, too.
  Calls(String)
}

///|
/// The effects of the code elaborated until now. (Not those of lambdas,
/// which only have them when they are called, nor of types, which do not
/// run.)
let run_effects : Array[RunEffect] = @percheck.array()

///|
/// The effects of the lambdas elaborated until now.
let lambda_effects : Array[RunEffect] = @percheck.array()

///|
/// Do the functions asked about write arrays or `mut` fields, print, or call
/// foreign functions?
let acting_globals : Map[String, Bool] = @percheck.names()

///|
/// Does the primitive `p`, under the name `n`, do something that can be seen
/// later?
fn acts(n : String, p : String) -> Bool {
  (
    p.has_prefix("@mbt:") &&
    !(foreign.get(n) is Some({ effects: { acts: false, .. }, .. }))
  ) ||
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
/// `th` elaborates a lambda: making it has no effects.
fn[T] in_lambda(th : () -> T raise ElabError) -> T raise ElabError {
  let before = run_effects.length()
  let r = th()
  lambda_effects.append(run_effects[before:].to_owned())
  run_effects.truncate(before)
  r
}

///|
/// The function `f` is called, and gives a `ty`: note what it may do. It was
/// given the lambdas elaborated since `lambda_effects` had `lambdas` elements,
/// which it may call (a constructor does not).
fn note_call(cxt : Cxt, f : Tm, ty : Val, lambdas : Int32) -> Unit {
  if !(f is Global(n) && con_info(n) is Some(_)) {
    for e in lambda_effects[lambdas:].to_owned() {
      note_run_effect(cxt, e)
    }
  }
  if force(ty) is VData("Unit", _) {
    note_run_effect(cxt, Acts)
  } else if f is Global(n) {
    note_run_effect(cxt, Calls(n))
  }
}

///|
/// The code elaborated since `run_effects` and `lambda_effects` had these many
/// elements is the value of a variable, bound next: does its type not say all
/// that its calls do?
fn acts_silently(cxt : Cxt, runs : Int32, lambdas : Int32) -> Bool {
  run_effects[runs:].iter().any(e => e is Mentions) ||
  lambda_effects[lambdas:]
  .iter()
  .any(e => !(e is Performs(_, _)) && is_run_effect(cxt, e))
}

///|
/// The body `e` of a function that gives a `ty`. To leave the function is no
/// effect of it.
fn check_body(cxt : Cxt, e : @parser.Expr, ty : Val) -> Tm raise ElabError {
  let before = run_effects.length()
  let t = check(cxt, e, ty)
  forget_effects(before, e => e is Returns)
  check_pure_proof(cxt, ty, before)
  t
}

///|
/// Does the code elaborated in `cxt` since `run_effects` had `before`
/// elements have effects? Assigning a variable of its own is not one.
fn has_run_effects(cxt : Cxt, before : Int32) -> Bool {
  !cxt.in_type && run_effects[before:].iter().any(e => is_run_effect(cxt, e))
}

///|
fn is_run_effect(cxt : Cxt, e : RunEffect) -> Bool {
  match e {
    Assigns(l) => l < cxt.lvl
    Calls(n) => reaches_prim(n, acting_globals, acts)
    _ => true
  }
}

///|
/// `t : ty`, elaborated since `run_effects` had `before` elements: an error
/// if it is a proof and has effects. If the type is not known yet, this is
/// asked again when the definition is checked.
fn check_pure_proof(
  cxt : Cxt,
  ty : Val,
  before : Int32,
) -> Unit raise ElabError {
  if !has_run_effects(cxt, before) {
    return
  }
  let check = () => if is_prop_type(cxt.ltypes(), ty) { proof_has_effects(cxt) }
  check()
  if has_metas(zonk(cxt.lvl, cxt.quote(ty))) {
    later_checks.push(check)
  }
}

///|
/// The value of `e`, to be given to a function (`check_arg` for one whose type
/// says which function it is).
fn infer_arg(cxt : Cxt, e : @parser.Expr) -> (Tm, Val) raise ElabError {
  let effects = run_effects.length()
  let (t, ty) = infer_ins(cxt, e)
  check_pure_proof(cxt, ty, effects)
  (t, ty)
}

///|
fn[T] proof_has_effects(cxt : Cxt) -> T raise ElabError {
  cxt.fail(
    "a proof has effects (it assigns a variable, raises an error, performs an operation, leaves the function or a loop, or calls a function that writes data, prints or returns `Unit`), but it is erased from the program that runs\nhint: give the value a name with `let` first; to leave when there is no proof, `match` on what gives it, and go on in the branch that has the proof",
  )
}

///|
/// Do the errors of this code stand for themselves, as in a type?
fn Cxt::errors_are_values(self : Cxt) -> Bool {
  self.in_type && !self.in_fun
}

///|
/// The context of the body of a function that does nothing but give its value
/// (a path, a partial element): it cannot raise the errors, perform the
/// operations or leave the loops of the code around it.
fn Cxt::pure_scope(self : Cxt) -> Cxt {
  {
    ..self,
    in_fun: true,
    can_raise: false,
    err_ty: None,
    raised: None,
    can_async: false,
    ret_ty: None,
    in_loop: false,
    eff_row: VData("%RowNil", []),
    handled: [],
  }
}

///|
/// The context of a type in the code of `self`. A type does not run, so the
/// `try`s around it do not handle what it performs.
fn Cxt::type_scope(self : Cxt) -> Cxt {
  if self.in_type {
    { ..self, in_fun: false, }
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

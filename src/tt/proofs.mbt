///|
/// Proofs for the compiler. Propositions are proof irrelevant: two proofs of
/// a proposition are equal, and a proof is only eliminated into a
/// proposition or, for a subsingleton (at most one constructor, whose fields
/// are proofs), whatever the goal. So no value depends on a proof, and the
/// compiler erases them: proof parameters and fields, `let`s of proofs and
/// calls of lemmas.

///|
/// Which of the first `n` parameters of global `name` are proofs.
pub fn proof_params(name : String, n : Int32) -> Array[Bool] {
  match globals.get(name) {
    Some(g) => proof_binders(eval([], g.ty), n)
    None => Array::make(n, false)
  }
}

///|
/// Which of the fields of constructor `c` (after its parameters) are
/// proofs.
pub fn proof_fields(c : String) -> Array[Bool] {
  match (globals.get(c), con_info(c)) {
    (Some(g), Some(ci)) => {
      let all = proof_binders(eval([], g.ty), ci.nparams + ci.nargs)
      all[ci.nparams:].to_owned()
    }
    _ => []
  }
}

///|
/// Which of the fields of constructor `c` (after its parameters) are not
/// written: the implicit ones, and the proofs.
pub fn hidden_fields(c : String) -> Array[Bool] {
  let out = proof_fields(c)
  guard (globals.get(c), con_info(c)) is (Some(g), Some(ci)) else { return out }
  let mut t = g.ty
  for k in 0..<(ci.nparams + ci.nargs) {
    guard t is Pi(_, i, _, _, b) else { break }
    if k >= ci.nparams && i != Expl {
      out[k - ci.nparams] = true
    }
    t = b
  }
  out
}

///|
fn proof_binders(ty : Val, n : Int32) -> Array[Bool] {
  let out : Array[Bool] = []
  let mut t = ty
  let mut ts : LTypes = []
  for i = 0; i < n; i = i + 1 {
    match force(t) {
      VPi(_, _, _, a, cl) => {
        out.push(is_prop_type(ts, a))
        ts = types_push(ts, Some(a))
        t = inst(cl, v_var(i))
      }
      _ => out.push(false)
    }
  }
  out
}

///|
/// Does global `name` (a lemma, a function returning a proof, a constructor
/// of a proposition) produce proofs?
pub fn is_proof_global(name : String) -> Bool {
  match globals.get(name) {
    Some({ kind: GFunc(_, _, _) | GCon(_) | GPrim(_, _), ty, .. }) =>
      is_prop_type([], eval([], ty))
    _ => false
  }
}

///|
/// The definition of `name` that runs, without its proofs. The interpreter and
/// the compiler both run this one: else what a proof does (or an error in it)
/// would happen in one and not in the other.
pub fn run_body(name : String) -> Tm? {
  guard globals.get(name) is Some({ kind: GFunc(Some(b), _, _), .. }) else {
    return None
  }
  if run_bodies.get(name) is Some((of, r)) && physical_equal(of, b) {
    return Some(r)
  }
  let r = without_proofs(b)
  run_bodies.set(name, (b, r))
  Some(r)
}

///|
let run_bodies : Map[String, (Tm, Tm)] = @percheck.names()

///|
/// `t` with `Prop`, a value that nothing depends on, for the proofs in it: the
/// uses of lemmas and of the constructors of propositions, and what is given
/// for a parameter, a field or a variable that is a proof.
fn without_proofs(t : Tm) -> Tm {
  match t {
    Pi(_, _, _, _, _) | Raises(_, _) => t
    Let(x, ty, _, b) if is_prop_head(ty) => Let(x, ty, PropU, without_proofs(b))
    Global(n) if is_proof_global(n) => PropU
    App(_, _, _) => {
      let (h, args) = flatten_app(t)
      let proofs = match h {
        Global(n) if is_proof_global(n) => return PropU
        Global(n) => proof_params(n, args.length())
        _ => args.map(_ => false)
      }
      apps(
        without_proofs(h),
        args.mapi((k, a) => {
          (if proofs[k] { PropU } else { without_proofs(a.0) }, a.1)
        }),
      )
    }
    _ => tm_map(t, without_proofs)
  }
}

///|
/// Does running `t` leave the code around it: by `return`, by an error, by
/// `break`? What is erased must not (the elaborator says so where it is
/// written, see pure_proofs.mbt).
fn leaves(t : Tm) -> Bool {
  tm_has(t, types=false, x => {
    match x {
      Return(_) | Raise(_) | Break | Continue => Some(true)
      Lam(_, _, _, _) | Pi(_, _, _, _, _) => Some(false)
      // (it handles what its body does)
      Try(_, _) | While(_, _, _) => Some(false)
      _ => None
    }
  })
}

///|
/// Does `without_proofs` erase code of `t` that `leaves`?
fn erases_exit(t : Tm) -> Bool {
  tm_has(t, x => {
    match x {
      Pi(_, _, _, _, _) | Raises(_, _) => Some(false)
      Let(_, ty, v, _) if is_prop_head(ty) && leaves(v) => Some(true)
      App(_, _, _) => {
        let (h, args) = flatten_app(x)
        guard h is Global(n) else { return None }
        if is_proof_global(n) {
          return Some(args.iter().any(a => leaves(a.0)))
        }
        let proofs = proof_params(n, args.length())
        Some(
          args
          .mapi((k, a) => if proofs[k] { leaves(a.0) } else { erases_exit(a.0) })
          .contains(true),
        )
      }
      _ => None
    }
  })
}

///|
/// The proofs in the definitions of the package do not leave the code around
/// them.
fn check_erased() -> Unit raise ElabError {
  for n, g in globals {
    if g.kind is GFunc(Some(b), _, _) &&
      is_user_def(n) &&
      leaves(b) &&
      !is_proof_global(n) &&
      erases_exit(b) {
      raise ElabError(
        def_pos(n),
        "in " +
        show_def(n) +
        ": a proof leaves the function or a loop, or raises an error, but it is erased from the program that runs",
      )
    }
  }
}

///|
/// Is the type `t` (of a `let`, in any context) a proposition? Only
/// propositions given by a datatype (`x === y`, `Le(a, b)`) are recognised.
pub fn is_prop_head(t : Tm) -> Bool {
  let mut h = t
  while h is App(f, _, _) {
    h = f
  }
  match h {
    Global(d) =>
      match data_info(d) {
        Some(di) => di.is_prop
        None => false
      }
    _ => false
  }
}

///|
/// What the compiler needs of cubical type theory (see
/// codegen/cubical.mbt).
///
/// A program that does not reach transport, composition, `Glue` or a path
/// constructor (`needs_evaluator`) only has constructors, functions and the
/// ends of the interval: `with_plain_globals` turns its eliminators back into
/// matches and its paths into functions, and it is compiled as any other.
/// The others are compiled with a runtime that computes on types, from the
/// descriptions below.

///|
/// The pattern of an index in a match (see cubical_match.mbt).
pub(all) enum CodeIdx {
  XVar
  XCon(String, Array[CodeIdx])
  XLit(Lit)
  XAny
}

///|
/// The eliminator of a match on a datatype with indices or path
/// constructors: its arguments are the motive, the types of `ndeps`
/// dependents, a branch for each of `cons`, `nvars` variables of the indices,
/// the scrutinee, and the dependents.
pub(all) struct CodeCase {
  data : String
  cons : Array[String]
  idx : Array[CodeIdx]
  nvars : Int32
  ndeps : Int32
  const_motive : Bool
  arity : Int32
}

///|
pub fn code_case(n : String) -> CodeCase? {
  fn go(p : IdxPat) -> CodeIdx {
    match p {
      IVar => XVar
      ICon(c, ps) => XCon(c, ps.map(go))
      ILit(l) => XLit(l)
      IAny => XAny
    }
  }

  match case_infos.get(n) {
    Some(ci) =>
      Some({
        data: ci.data,
        cons: ci.cons,
        idx: ci.idx.map(go),
        nvars: ci.nvars,
        ndeps: ci.ndeps,
        const_motive: ci.const_motive,
        arity: ci.arity,
      })
    None => None
  }
}

///|
/// The boundary of a path constructor: it is the second term where the first
/// one (a face) is true, both under its parameters and arguments.
pub fn path_con_faces(c : String) -> Array[(Tm, Tm)]? {
  path_con(c).map(pc => pc.faces)
}

///|
/// Has the datatype `d` indices or path constructors?
pub fn is_special(d : String) -> Bool {
  is_special_data(d)
}

///|
/// The arguments of a constructor (or the indices of a datatype), after its
/// parameters.
pub(all) struct CodeTele {
  /// Transporting the parameters has to transport the argument.
  moves : Array[Bool]
  /// The earlier arguments that its type mentions.
  uses : Array[Array[Int32]]
  result_moves : Bool
}

///|
pub fn code_tele(n : String) -> CodeTele {
  let tl = telescope(n)
  let uses : Array[Array[Int32]] = []
  let mut t = globals.get(n).map(g => g.ty).unwrap_or(U(LAny))
  let mut k = 0
  while t is Pi(_, _, _, a, b) && k < tl.nparams + tl.nargs {
    if k >= tl.nparams {
      let used : Array[Int32] = []
      for j = 0; j < k - tl.nparams; j = j + 1 {
        if tm_uses(a, k, x => x == tl.nparams + j) {
          used.push(j)
        }
      }
      uses.push(used)
    }
    k = k + 1
    t = b
  }
  { moves: tl.moves, uses, result_moves: tl.result_moves, }
}

// ---------------------------------------------------------------------------
// Programs without transport

///|
/// Does something that is compiled (`main`, a `#mbt` function, an instance of
/// a `#mbt` trait) use transport or composition?
pub fn compiles_transport() -> Bool {
  cubical() &&
  (
    needs_evaluator("main") ||
    mbt_fns.keys().any(needs_evaluator) ||
    mbt_types
    .keys()
    .any(tr => is_trait_name(tr) && instances_of(tr).iter().any(needs_evaluator))
  )
}

///|
/// Run `f` with the bodies of the definitions without eliminators and paths
/// (without `#extension(cubical)`, just run it).
pub fn[T] with_plain_globals(f : () -> T raise?) -> T raise? {
  if !cubical() {
    return f()
  }
  let saved : Array[(String, GEntry)] = []
  for n, g in globals {
    if g.kind is GFunc(Some(b), _, _) && !needs_evaluator(n) {
      let used : Map[String, Bool] = Map([])
      collect_globals(b, used)
      if used.keys().any(m => is_cubical_prim(m)) {
        saved.push((n, g))
      }
    }
  }
  for x in saved {
    let (n, g) = x
    if g.kind is GFunc(Some(b), y, z) {
      set_global(n, { ..g, kind: GFunc(Some(plain_tm(b)), y, z), })
    }
  }
  defer (for x in saved {
    set_global(x.0, x.1)
  })
  f()
}

///|
/// `b` with the variable 0 replaced by `u`.
fn tm_subst0(b : Tm, u : Tm) -> Tm {
  fn go(t : Tm, d : Int32) -> Tm {
    match t {
      Var(ix) =>
        if ix == d {
          shift_tm(u, d, 0)
        } else if ix > d {
          Var(ix - 1)
        } else {
          t
        }
      Assign(ix, v) => Assign(if ix > d { ix - 1 } else { ix }, go(v, d))
      _ => tm_map_d(t, d, go)
    }
  }

  go(b, 0)
}

///|
/// `f(args)`, reduced when `f` is a lambda. An argument that computes is
/// bound first.
fn beta(f : Tm, args : ArrayView[Tm]) -> Tm {
  match args {
    [] => f
    [a, .. rest] =>
      match f {
        Lam(x, _, _, b) =>
          if a is (Var(_) | Global(_) | Lit(_)) {
            beta(tm_subst0(b, a), rest)
          } else {
            Let(x, U(LAny), a, beta(b, rest.map(r => shift_tm(r, 1, 0))))
          }
        _ => beta(App(f, a, Expl), rest)
      }
  }
}

///|
/// A term of a program without transport: eliminators are matches, paths are
/// functions, and the interval is `Bool`.
fn plain_tm(t : Tm) -> Tm {
  let (h, args) = flatten_app(t)
  guard h is Global(n) && is_cubical_prim(n) else { return tm_map(t, plain_tm) }
  let xs = args.map(a => a.0)
  match (n, xs) {
    ("%i0", []) => return Lit(LBool(false))
    ("%i1", []) => return Lit(LBool(true))
    ("%one", []) => return Lit(LUnit)
    ("%ineg", [a]) => return plain_if(a, Lit(LBool(false)), Lit(LBool(true)))
    ("%imin", [a, b]) => return plain_if(a, plain_tm(b), Lit(LBool(false)))
    ("%imax", [a, b]) => return plain_if(a, Lit(LBool(true)), plain_tm(b))
    ("%plam", [_, _, _, f, .. rest]) =>
      return beta(plain_tm(f), rest.map(plain_tm))
    ("%papp", [_, _, _, p, r, .. rest]) =>
      return beta(plain_tm(p), concat([r], rest.to_owned()).map(plain_tm))
    _ => ()
  }
  match case_infos.get(n) {
    Some(ci) if xs.length() >= ci.arity => {
      let first = 1 + ci.ndeps
      let nb = ci.cons.length()
      let xpos = first + nb + ci.nvars
      let xs = xs.mapi((k, a) => if k < first { a } else { plain_tm(a) })
      let clauses = ci.cons.mapi((k, c) => {
        let own = con_info(c).map(i => i.nargs).unwrap_or(0)
        // under the constructor and its arguments
        let up = (a : Tm) => shift_tm(a, own + 1, 0)
        let bs : Array[Tm] = []
        for j = xpos; j < ci.arity; j = j + 1 {
          bs.push(if j == xpos { Var(own) } else { up(xs[j]) })
        }
        for j = 0; j < own; j = j + 1 {
          bs.push(Var(own - 1 - j))
        }
        // (the indices are not computed)
        let mut branch = up(xs[first + k])
        for j = first + nb; j < xpos; j = j + 1 {
          branch = match branch {
            Lam(_, _, _, b) => tm_subst0(b, up(xs[j]))
            _ => App(branch, up(xs[j]), Expl)
          }
        }
        let mut b = branch
        let names : Array[String] = []
        for j = 0; j < bs.length(); j = j + 1 {
          match b {
            Lam(x, _, _, b2) => {
              names.push(x)
              b = b2
            }
            _ => names.push("a")
          }
        }
        let pats = Array::makei(own, j => CPVar(names[names.length() - own + j]))
        { pats: [CPCon(c, pats)], cond: None, body: beta(branch, bs), }
      })
      beta(Match([xs[xpos]], clauses), xs[ci.arity:])
    }
    _ => tm_map(t, plain_tm)
  }
}

///|
fn plain_if(c : Tm, a : Tm, b : Tm) -> Tm {
  let clause = (p : CPat, t : Tm) => {
    pats: [p],
    cond: None,
    body: shift_tm(t, 1, 0),
  }
  Match([plain_tm(c)], [clause(CPLit(LBool(true)), a), clause(CPWild, b)])
}

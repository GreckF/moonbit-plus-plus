///|
/// Core terms and semantic values.
pub(all) enum Icit {
  Expl
  Impl
  /// An instance argument, filled in by instance search.
  Inst
} derive(Eq, Debug)

///|
pub extend Icit with Eq::{not_equal, equal}

///|
pub extend Icit with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub type Lit = @parser.Lit

///|
pub type Pos = @parser.Pos

///|
/// Core patterns. Every node of a pattern occupies one variable slot (the
/// value it matches); a constructor pattern is followed by the slots of its
/// arguments (the constructor's own arguments, without the datatype
/// parameters).
pub(all) enum CPat {
  CPVar(String)
  CPWild
  CPCon(String, Array[CPat])
  CPLit(Lit)
} derive(Debug)

///|
pub extend CPat with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct Clause {
  pats : Array[CPat]
  /// `p if cond => ...`: the clause is skipped when the condition is false.
  /// Like the body, it is under the slots of the patterns.
  cond : Tm?
  body : Tm
} derive(Debug)

///|
pub extend Clause with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// Apply `f` to the guard and the body of a clause.
pub fn Clause::map(self : Clause, f : (Tm) -> Tm) -> Clause {
  { pats: self.pats, cond: self.cond.map(f), body: f(self.body), }
}

///|
pub(all) enum Tm {
  Var(Int32)
  Global(String)
  Meta(Int32)
  InsertedMeta(Int32, Array[Bool])
  /// Name, icitness, whether this explicit binder starts a new argument group.
  Lam(String, Icit, Bool, Tm)
  App(Tm, Tm, Icit)
  Pi(String, Icit, Bool, Tm, Tm)
  Let(String, Tm, Tm, Tm)
  /// `Type(l)`
  U(Level)
  PropU
  Lit(Lit)
  Match(Array[Tm], Array[Clause])
  /// `T raise E` in the codomain of a function type.
  Raises(Tm, Tm)
  LetMut(String, Tm, Tm, Tm)
  Assign(Int32, Tm)
  /// Condition, body, step (run after the body and on `continue`).
  While(Tm, Tm, Tm)
  Break
  Continue
  Return(Tm)
  Raise(Tm)
  Try(Tm, Array[Clause])
  ArrayLit(Array[Tm])
  Seq(Tm, Tm)
  /// `defer e; body`: `e` runs when `body` is left (normally, by `return`,
  /// `break`, `continue` or an error).
  Defer(Tm, Tm)
  /// The body of a closure made by the evaluator itself (see cubical.mbt): a
  /// function of the argument of the closure. Only in values, never in the
  /// terms that are quoted or stored.
  Native(NativeFn)
} derive(Debug)

///|
pub extend Tm with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// A function of the evaluator, as the body of a closure.
pub(all) struct NativeFn {
  run : (Val) -> Val
  /// Does it call a function of the program that has effects?
  acts : Bool
}

///|
pub impl @moonbitlang/core/debug.Debug for NativeFn with fn to_repr(_) {
  @moonbitlang/core/debug.Repr("<native>")
}

///|
pub extend NativeFn with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub type Env = Array[Val]

///|
pub type Spine = Array[(Val, Icit)]

///|
pub(all) struct Closure {
  env : Env
  body : Tm
}

///|
pub(all) enum Val {
  VRigid(Int32, Spine)
  VFlex(Int32, Spine)
  /// A function application that is kept folded (see `force`).
  VGlobal(String, Spine, mut memo~ : Memo)
  VData(String, Spine)
  VCon(String, Spine)
  VPrim(String, Spine, mut memo~ : Memo)
  VLam(String, Icit, Bool, Closure)
  VPi(String, Icit, Bool, Val, Closure)
  VU(Level)
  VProp
  VLit(Lit)
  VRaises(Val, Val)
  /// A match blocked on its scrutinees, applied to a spine.
  VMatch(Env, Array[Val], Array[Clause], Spine, mut memo~ : Memo)
  /// An imperative construct; never reduces during type checking.
  VStuck(Env, Tm, Spine)
  /// An array literal (arrays are mutable, so nothing reduces on it).
  VArrLit(Array[Val])
}

///|
pub fn v_var(l : Int32) -> Val {
  VRigid(l, [])
}

///|
pub fn env_push(env : Env, v : Val) -> Env {
  let e = env.copy()
  e.push(v)
  e
}

///|
/// Number of variable slots bound by a pattern.
pub fn pat_slots(p : CPat) -> Int32 {
  match p {
    CPCon(_, ps) => {
      let mut n = 1
      for q in ps {
        n = n + pat_slots(q)
      }
      n
    }
    _ => 1
  }
}

///|
pub fn pats_slots(ps : Array[CPat]) -> Int32 {
  let mut n = 0
  for p in ps {
    n = n + pat_slots(p)
  }
  n
}

///|
pub fn apps(t : Tm, args : Array[(Tm, Icit)]) -> Tm {
  let mut r = t
  for a in args {
    r = App(r, a.0, a.1)
  }
  r
}

// ---------------------------------------------------------------------------
// Global definitions

///|
pub(all) struct DataInfo {
  name : String
  /// Number of parameter binders (all leading binders of the type that are
  /// not indices).
  nparams : Int32
  nindices : Int32
  cons : Array[String]
  mut is_prop : Bool
  /// Field names, for structs and traits.
  fields : Array[String]?
  is_trait : Bool
  is_error : Bool
  /// Built-in types (`Int`, `Array`, ...) have no constructors but are not
  /// empty.
  builtin : Bool
}

///|
pub(all) struct ConInfo {
  name : String
  data : String
  nparams : Int32
  /// Own arguments (implicit and explicit).
  nargs : Int32
  nimpl : Int32
}

///|
pub(all) enum GKind {
  /// Body (None while it is being elaborated), opaque, number of leading
  /// lambdas.
  GFunc(Tm?, Bool, Int32)
  GData(DataInfo)
  GCon(ConInfo)
  /// Primitive name, number of arguments.
  GPrim(String, Int32)
}

///|
pub(all) struct GEntry {
  name : String
  ty : Tm
  vty : Val
  mut kind : GKind
}

// ---------------------------------------------------------------------------
// Per-check state
//
// The globals below are declared with `@percheck.map`, `@percheck.array`,
// `@percheck.cell` or `@percheck.state` (see src/percheck): the declaration
// registers the reset that `setup` runs at each check. Per-check state must be
// declared that way; a mutable global that is not has another lifetime, which
// its doc comment says.

///|
pub let globals : Map[String, GEntry] = @percheck.names()

///|
/// The source file of each global defined by a program (`"<prelude>"` for
/// the prelude; imported items are not recorded).
pub let global_files : Map[String, String] = @percheck.names()

///|
/// The source files of the last checked package, in order.
pub let source_files : Array[String] = @percheck.array()

///|
pub fn lookup_global(name : String) -> GEntry? {
  globals.get(name)
}

///|
pub fn data_info(name : String) -> DataInfo? {
  match globals.get(name) {
    Some({ kind: GData(d), .. }) => Some(d)
    _ => None
  }
}

///|
pub fn con_info(name : String) -> ConInfo? {
  match globals.get(name) {
    Some({ kind: GCon(c), .. }) => Some(c)
    _ => None
  }
}

// ---------------------------------------------------------------------------
// Metavariables

///|
pub(all) struct MetaEntry {
  mut sol : Val?
  /// May be solved with a value that may raise (see raise.mbt): an implicit
  /// argument of a constructor or of a datatype, which assume nothing of it.
  mut lax : Bool
}

///|
pub let metas : Array[MetaEntry] = @percheck.array()

///|
pub fn new_meta() -> Int32 {
  metas.push({ sol: None, lax: false, })
  metas.length() - 1
}

///|
pub fn meta_sol(m : Int32) -> Val? {
  metas[m].sol
}

///|
/// The metas that were solved, in order, with the solution they had before.
/// (Every attempt to unify may have to be taken back; to copy `metas` for each
/// made the time grow with the square of the size of a file.)
let solved_metas : Array[(Int32, Val?)] = @percheck.array()

///|
/// Give the meta `m` the solution `v`.
fn set_solution(m : Int32, v : Val) -> Unit {
  solved_metas.push((m, metas[m].sol))
  metas[m].sol = Some(v)
}

///|
/// What is solved now, for `restore_metas`: snapshots are nested.
pub fn snapshot_metas() -> Int32 {
  solved_metas.length()
}

///|
/// Forget the solutions found since the snapshot `s`.
pub fn restore_metas(s : Int32) -> Unit {
  guard solved_metas.length() > s else { return }
  while solved_metas.length() > s && solved_metas.pop() is Some((m, before)) {
    metas[m].sol = before
  }
  reduces_less()
}

///|
/// Was no meta solved since the snapshot `s`?
pub fn metas_unchanged(s : Int32) -> Bool {
  solved_metas.length() == s
}

///|
pub fn[T] concat(a : Array[T], b : Array[T]) -> Array[T] {
  let r = a.copy()
  for x in b {
    r.push(x)
  }
  r
}

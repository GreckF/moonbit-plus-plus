///|
/// Surface syntax of MoonBit++.
pub(all) struct Pos {
  line : Int32
  col : Int32
} derive(Debug, Eq)

///|
pub extend Pos with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub extend Pos with Eq::{not_equal, equal}

///|
pub fn Pos::to_string(self : Pos) -> String {
  self.line.to_string() + ":" + self.col.to_string()
}

///|
pub(all) enum Lit {
  LInt(Int32)
  LStr(String)
  LChar(Char)
  LBool(Bool)
  LUnit
  LDouble(Double)
  /// `1L`
  LInt64(Int64)
  /// `1U`
  LUInt(UInt32)
  /// `1UL`
  LUInt64(UInt64)
  /// `b'a'`
  LByte(Byte)
  /// `1.5F`
  LFloat(Float)
} derive(Debug, Eq)

///|
pub extend Lit with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub extend Lit with Eq::{not_equal, equal}

///|
/// A binder `x`, `x : A` or (in parameter lists) an anonymous type `A`.
pub(all) struct Binder {
  pos : Pos
  name : String
  ty : Expr?
  kind : ParamKind
} derive(Debug)

///|
pub extend Binder with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// How a function parameter is passed (MoonBit's tagged arguments).
pub(all) enum ParamKind {
  /// `x : T`
  Positional
  /// `x~ : T`, or `x~ : T = default`
  Labelled(Expr?)
  /// `x? : T`: the parameter has type `T?` and defaults to `None`
  Optional
} derive(Debug)

///|
pub extend ParamKind with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) enum InterpPart {
  IStr(String)
  IExpr(Expr)
} derive(Debug)

///|
pub extend InterpPart with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// A universe level: `0`, `u`, `u + 1`, `max(u, v)` or `_` (inferred).
pub(all) enum LevelExpr {
  LvNum(Int32)
  LvName(Pos, String)
  LvSucc(LevelExpr, Int32)
  LvMax(Array[LevelExpr])
  LvHole
} derive(Debug)

///|
pub extend LevelExpr with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) enum Expr {
  EVar(Pos, String)
  EHole(Pos)
  EType(Pos)
  /// `Type(l)`
  ETypeAt(Pos, LevelExpr)
  /// `f.{l1, l2}`: `f` at the given universe levels.
  ELevels(Pos, Expr, Array[LevelExpr])
  EProp(Pos)
  ELit(Pos, Lit)
  EInterp(Pos, Array[InterpPart])
  /// `f[impl](expl)`; either list may be absent.
  EApp(Pos, Expr, Array[Expr]?, Array[Expr]?)
  /// `[impl](expl) -> cod raise err`
  EPi(Pos, Array[Binder], Array[Binder]?, Expr, Expr?)
  /// `fn[impl](params) -> ret { body }` or an arrow function.
  ELam(Pos, Array[Binder], Array[Binder], Expr?, Expr)
  EBlock(Pos, Array[Stmt])
  EIf(Pos, Expr, Expr, Expr?)
  EMatch(Pos, Expr, MatchRet?, Array[Arm])
  EAnn(Pos, Expr, Expr)
  /// `e.f` (field access).
  EField(Pos, Expr, String)
  /// `e.m[impl](args)`
  EMethod(Pos, Expr, String, Array[Expr]?, Array[Expr])
  EBin(Pos, String, Expr, Expr)
  EUn(Pos, String, Expr)
  ETuple(Pos, Array[Expr])
  EArray(Pos, Array[Expr])
  /// `[i = i0 => u, j = i1 && k = i0 => v]`: a system of partial elements
  /// (see doc/mbtpp/cubical.md). A face is an element of the interval: `i =
  /// i1` is `i`, `i = i0` is `!i`.
  ESys(Pos, Array[(Expr, Expr)])
  EStruct(Pos, Array[(String, Expr)])
  /// `try e catch { arms } noraise { arms }` (also `e catch { arms }`).
  ETry(Pos, Expr, Array[Arm], Array[Arm]?)
  ETryQ(Pos, Expr)
  ERaise(Pos, Expr)
  /// `perform Op(args)`: an operation of an effect (see doc/mbtpp/effects.md)
  EPerform(Pos, String, Array[Expr])
  EMonad(Pos, Expr)
  /// `<- e` inside a monad block.
  EBind(Pos, Expr)
  EProof(Pos, Array[Tactic])
  /// `unfold(f, g) { e }`: `f` and `g` may be unfolded while checking `e`
  /// (see doc/mbtpp/unfolding.md).
  EUnfold(Pos, Array[(Pos, String)], Expr)
  EReturn(Pos, Expr?)
  /// `break`, `break label~`, `break e`
  EBreak(Pos, String?, Expr?)
  /// `continue`, `continue label~`, `continue a, b` (in a `loop`)
  EContinue(Pos, String?, Array[Expr])
  /// `loop a, b { p, q => ... }` (with its label)
  ELoop(Pos, String?, Array[Expr], Array[Arm])
  /// `a..<b` / `a..=b`
  ERange(Pos, Expr, Expr, Bool)
  /// A tagged call argument `label=e` (`label?=e` when the flag is set).
  ETagged(Pos, String, Expr, Bool)
  /// `e is p`: whether `e` matches `p`. In the condition of an `if`,
  /// `while` or `guard`, the variables of `p` are bound in the rest of a
  /// `&&` chain and in the branch taken on success.
  EIs(Pos, Expr, Pat)
  /// `T raise E` as the result type of a lambda.
  EEff(Pos, Expr, Expr)
} derive(Debug)

///|
pub extend Expr with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct MatchRet {
  as_name : String?
  in_ty : Expr?
  ret : Expr?
} derive(Debug)

///|
pub extend MatchRet with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct Arm {
  pos : Pos
  pat : Pat
  /// `p if cond => ...`
  cond : Expr?
  rhs : Expr?
} derive(Debug)

///|
pub extend Arm with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) enum Pat {
  PVar(Pos, String)
  PWild(Pos)
  /// `C[impl](expl)`
  PCon(Pos, String, Array[Pat]?, Array[Pat])
  PLit(Pos, Lit)
  PTuple(Pos, Array[Pat])
  /// `p | q`
  POr(Pos, Pat, Pat)
  /// `p as x`
  PAs(Pos, Pat, String)
  /// `[p, q, ..rest, r]`: the patterns before the `..`, the `..` (with the
  /// name of the rest, if any) and the patterns after it.
  PArray(Pos, Array[Pat], String??, Array[Pat])
  /// `lo..=hi`, `lo..<hi` (`_` for an open bound); the flag: inclusive.
  PRange(Pos, Lit?, Lit?, Bool)
  /// `{ x, y: p, .. }`: fields and their patterns (`x` alone is `x: x`);
  /// the flag: other fields are allowed (`..`).
  PStruct(Pos, Array[(String, Pat)], Bool)
  /// `x~` or `x=p` among the arguments of a constructor pattern: the field
  /// labelled `x`.
  PLabel(Pos, String, Pat)
} derive(Debug)

///|
pub extend Pat with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// The patterns in `self`, in order (not itself).
pub fn Pat::parts(self : Pat) -> Array[Pat] {
  match self {
    PVar(_, _) | PWild(_) | PLit(_, _) | PRange(_, _, _, _) => []
    PCon(_, _, i, e) => i.unwrap_or([]) + e
    PTuple(_, ps) => ps
    POr(_, a, b) => [a, b]
    PAs(_, p, _) | PLabel(_, _, p) => [p]
    PArray(_, before, _, after) => before + after
    PStruct(_, fields, _) => fields.map(f => f.1)
  }
}

///|
/// `self` with other parts (see `parts`).
pub fn Pat::with_parts(self : Pat, ps : Array[Pat]) -> Pat {
  match self {
    PVar(_, _) | PWild(_) | PLit(_, _) | PRange(_, _, _, _) => self
    PCon(q, c, i, _) => {
      let k = i.map(xs => xs.length()).unwrap_or(0)
      PCon(q, c, i.map(_ => ps[:k].to_owned()), ps[k:].to_owned())
    }
    PTuple(q, _) => PTuple(q, ps)
    POr(q, _, _) => POr(q, ps[0], ps[1])
    PAs(q, _, x) => PAs(q, ps[0], x)
    PLabel(q, l, _) => PLabel(q, l, ps[0])
    PArray(q, before, rest, _) => {
      let k = before.length()
      PArray(q, ps[:k].to_owned(), rest, ps[k:].to_owned())
    }
    PStruct(q, fields, open) =>
      PStruct(q, fields.mapi((k, f) => (f.0, ps[k])), open)
  }
}

///|
pub(all) enum Stmt {
  SLet(Pos, Pat, Expr?, Expr)
  SLetMut(Pos, String, Expr?, Expr)
  /// `let x <- m` inside a monad block.
  SLetBind(Pos, Pat, Expr)
  SFn(Pos, FnDecl)
  SAssign(Pos, Expr, String, Expr)
  SWhile(Pos, Expr, Expr)
  /// `for x = a, y = b; cond; x = e, y = e { body }`
  SFor(Pos, Array[(String, Expr)], Expr?, Array[(String, Expr)], Expr)
  /// `for x in e { }` or `for i, x in e { }`
  SForIn(Pos, Array[String], Expr, Expr)
  /// A `while` or `for` loop with a label (`label~: while ...`) and/or a
  /// `nobreak { e }` block.
  SLoopX(Pos, String?, Stmt, Expr?)
  SExpr(Pos, Expr)
  /// `guard cond else { e }` (without `else`: a panic).
  SGuard(Pos, Expr, Expr?)
  /// `defer e`
  SDefer(Pos, Expr)
} derive(Debug)

///|
pub extend Stmt with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// `self` with `f` applied to the expressions in it: its parts, not theirs, from
/// left to right. Those of types and of the bodies of functions are among them.
/// (Every form is here: a function that looks for something in expressions
/// handles its own cases and leaves the rest to this.)
pub fn Expr::map_parts(self : Expr, f : (Expr) -> Expr) -> Expr {
  let arms = (xs : Array[Arm]) => {
    xs.map(a => { ..a, cond: a.cond.map(f), rhs: a.rhs.map(f), })
  }
  let binders = (bs : Array[Binder]) => bs.map(b => b.map_parts(f))
  match self {
    EVar(_, _) | EHole(_) | EType(_) | ETypeAt(_, _) | EProp(_) | ELit(_, _) =>
      self
    ELevels(p, e, ls) => ELevels(p, f(e), ls)
    EInterp(p, parts) =>
      EInterp(
        p,
        parts.map(q => {
          match q {
            IExpr(e) => IExpr(f(e))
            IStr(_) => q
          }
        }),
      )
    EApp(p, h, impls, args) => {
      let h = f(h)
      let impls = impls.map(es => es.map(f))
      EApp(p, h, impls, args.map(es => es.map(f)))
    }
    EPi(p, impls, params, cod, err) => {
      let impls = binders(impls)
      let params = params.map(binders)
      let cod = f(cod)
      EPi(p, impls, params, cod, err.map(f))
    }
    ELam(p, impls, params, ret, body) => {
      let impls = binders(impls)
      let params = binders(params)
      let ret = ret.map(f)
      ELam(p, impls, params, ret, f(body))
    }
    EBlock(p, stmts) => EBlock(p, stmts.map(s => s.map_parts(f)))
    EIf(p, c, t, e) => {
      let c = f(c)
      let t = f(t)
      EIf(p, c, t, e.map(f))
    }
    EMatch(p, e, ret, xs) => {
      let e = f(e)
      let ret = ret.map(r => { ..r, in_ty: r.in_ty.map(f), ret: r.ret.map(f), })
      EMatch(p, e, ret, arms(xs))
    }
    EAnn(p, e, ty) => {
      let e = f(e)
      EAnn(p, e, f(ty))
    }
    EField(p, e, x) => EField(p, f(e), x)
    EMethod(p, e, m, impls, args) => {
      let e = f(e)
      let impls = impls.map(es => es.map(f))
      EMethod(p, e, m, impls, args.map(f))
    }
    EBin(p, op, a, b) => {
      let a = f(a)
      EBin(p, op, a, f(b))
    }
    EUn(p, op, e) => EUn(p, op, f(e))
    ETuple(p, es) => ETuple(p, es.map(f))
    EArray(p, es) => EArray(p, es.map(f))
    ESys(p, cs) =>
      ESys(
        p,
        cs.map(c => {
          let face = f(c.0)
          (face, f(c.1))
        }),
      )
    EStruct(p, fields) => EStruct(p, fields.map(x => (x.0, f(x.1))))
    ETry(p, e, xs, ok) => {
      let e = f(e)
      let xs = arms(xs)
      ETry(p, e, xs, ok.map(arms))
    }
    ETryQ(p, e) => ETryQ(p, f(e))
    ERaise(p, e) => ERaise(p, f(e))
    EPerform(p, op, args) => EPerform(p, op, args.map(f))
    EMonad(p, e) => EMonad(p, f(e))
    EBind(p, e) => EBind(p, f(e))
    EProof(p, ts) =>
      EProof(
        p,
        ts.map(t => {
          match t {
            TExact(q, e) => TExact(q, f(e))
            TRewrite(q, e, back) => TRewrite(q, f(e), back)
            TApply(q, e) => TApply(q, f(e))
            TAssume(q, x, e) => TAssume(q, x, f(e))
            TIntros(_, _) | TRfl(_) | TDestruct(_, _) | TUnfold(_, _) => t
          }
        }),
      )
    EUnfold(p, xs, e) => EUnfold(p, xs, f(e))
    EReturn(p, e) => EReturn(p, e.map(f))
    EBreak(p, l, e) => EBreak(p, l, e.map(f))
    EContinue(p, l, es) => EContinue(p, l, es.map(f))
    ELoop(p, l, es, xs) => {
      let es = es.map(f)
      ELoop(p, l, es, arms(xs))
    }
    ERange(p, a, b, closed) => {
      let a = f(a)
      ERange(p, a, f(b), closed)
    }
    ETagged(p, l, e, opt) => ETagged(p, l, f(e), opt)
    EIs(p, e, pat) => EIs(p, f(e), pat)
    EEff(p, e, eff) => {
      let e = f(e)
      EEff(p, e, f(eff))
    }
  }
}

///|
/// See `Expr::map_parts`.
pub fn Stmt::map_parts(self : Stmt, f : (Expr) -> Expr) -> Stmt {
  let vars = (xs : Array[(String, Expr)]) => xs.map(x => (x.0, f(x.1)))
  match self {
    SLet(p, pat, ty, e) => {
      let ty = ty.map(f)
      SLet(p, pat, ty, f(e))
    }
    SLetMut(p, x, ty, e) => {
      let ty = ty.map(f)
      SLetMut(p, x, ty, f(e))
    }
    SLetBind(p, pat, e) => SLetBind(p, pat, f(e))
    SFn(p, d) => {
      let binders = (bs : Array[Binder]) => bs.map(b => b.map_parts(f))
      let impl_params = binders(d.impl_params)
      let params = d.params.map(binders)
      let ret = d.ret.map(f)
      let raises = d.raises.map(f)
      let body = match d.body {
        BodyExpr(e) => BodyExpr(f(e))
        BodyExtern(_) => d.body
      }
      SFn(p, { ..d, impl_params, params, ret, raises, body, })
    }
    SAssign(p, l, op, e) => {
      let l = f(l)
      SAssign(p, l, op, f(e))
    }
    SWhile(p, c, b) => {
      let c = f(c)
      SWhile(p, c, f(b))
    }
    SFor(p, inits, c, updates, b) => {
      let inits = vars(inits)
      let c = c.map(f)
      let updates = vars(updates)
      SFor(p, inits, c, updates, f(b))
    }
    SForIn(p, xs, e, b) => {
      let e = f(e)
      SForIn(p, xs, e, f(b))
    }
    SLoopX(p, l, s, e) => {
      let s = s.map_parts(f)
      SLoopX(p, l, s, e.map(f))
    }
    SExpr(p, e) => SExpr(p, f(e))
    SGuard(p, c, e) => {
      let c = f(c)
      SGuard(p, c, e.map(f))
    }
    SDefer(p, e) => SDefer(p, f(e))
  }
}

///|
/// See `Expr::map_parts`: the type and the default.
fn Binder::map_parts(self : Binder, f : (Expr) -> Expr) -> Binder {
  let kind = match self.kind {
    Labelled(d) => Labelled(d.map(f))
    Positional | Optional => self.kind
  }
  { ..self, ty: self.ty.map(f), kind, }
}

///|
/// The parts of `self` (see `map_parts`).
pub fn Expr::parts(self : Expr) -> Array[Expr] {
  let out : Array[Expr] = []
  ignore(
    self.map_parts(e => {
      out.push(e)
      e
    }),
  )
  out
}

///|
/// The parts of `self` (see `map_parts`).
pub fn Stmt::parts(self : Stmt) -> Array[Expr] {
  let out : Array[Expr] = []
  ignore(
    self.map_parts(e => {
      out.push(e)
      e
    }),
  )
  out
}

///|
pub(all) enum Tactic {
  TIntros(Pos, Array[String])
  TExact(Pos, Expr)
  TRfl(Pos)
  TDestruct(Pos, String)
  TRewrite(Pos, Expr, Bool)
  TApply(Pos, Expr)
  TAssume(Pos, String, Expr)
  /// `unfold f, g`: `f` and `g` may be unfolded in the rest of the proof.
  TUnfold(Pos, Array[(Pos, String)])
} derive(Debug)

///|
pub extend Tactic with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) enum FnBody {
  BodyExpr(Expr)
  BodyExtern(String)
} derive(Debug)

///|
pub extend FnBody with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct FnDecl {
  pos : Pos
  name : String
  impl_params : Array[Binder]
  params : Array[Binder]?
  ret : Expr?
  raises : Expr?
  body : FnBody
  is_lemma : Bool
} derive(Debug)

///|
pub extend FnDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// An operation of an effect: `Op(params) -> ret`, or `ctl Op(params) -> ret`
/// when its handlers may resume any number of times.
pub(all) struct EffOpDecl {
  pos : Pos
  name : String
  params : Array[Binder]
  ret : Expr
  ctl : Bool
} derive(Debug)

///|
pub extend EffOpDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// `effect Name[params] { ops }`
pub(all) struct EffectDecl {
  pos : Pos
  name : String
  params : Array[Binder]
  ops : Array[EffOpDecl]
} derive(Debug)

///|
pub extend EffectDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct ConDecl {
  pos : Pos
  name : String
  impl_params : Array[Binder]
  params : Array[Binder]
  ret : Expr?
} derive(Debug)

///|
pub extend ConDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct EnumDecl {
  pos : Pos
  name : String
  impl_params : Array[Binder]
  params : Array[Binder]?
  sig : Expr?
  cons : Array[ConDecl]
  is_error : Bool
} derive(Debug)

///|
pub extend EnumDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct StructDecl {
  pos : Pos
  name : String
  impl_params : Array[Binder]
  params : Array[Binder]?
  fields : Array[(Pos, String, Expr)]
} derive(Debug)

///|
pub extend StructDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct TraitMethod {
  pos : Pos
  name : String
  impl_params : Array[Binder]
  params : Array[Binder]
  ret : Expr
  raises : Expr?
} derive(Debug)

///|
pub extend TraitMethod with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct TraitDecl {
  pos : Pos
  name : String
  self_kind : Expr?
  supers : Array[String]
  methods : Array[TraitMethod]
} derive(Debug)

///|
pub extend TraitDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) struct ImplDecl {
  pos : Pos
  impl_params : Array[Binder]
  trait_name : String
  for_ty : Expr
  meth : String
  params : Array[Binder]
  body : Expr
} derive(Debug)

///|
pub extend ImplDecl with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) enum Decl {
  DFn(FnDecl)
  /// `lemma name[impl] : ty = e` / `let name : ty = e`
  DDef(Pos, String, Array[Binder], Expr?, Expr)
  DEnum(EnumDecl)
  DStruct(StructDecl)
  DTrait(TraitDecl)
  DImpl(ImplDecl)
  DEffect(EffectDecl)
  /// An opaque type with the given number of (implicit) parameters, e.g. a
  /// type imported from MoonBit whose definition is not visible.
  DOpaque(Pos, String, Int32)
  /// `#mbt` / `#mbt("name")` on an enum, struct or trait: it translates to
  /// the MoonBit type (trait) of the given name (`None`: a MoonBit type of
  /// the same name, generated by the compiler). The flag marks a read-only
  /// MoonBit type (it cannot be constructed, or the trait implemented).
  /// On a function: it is compiled to a public MoonBit function of that
  /// name.
  DMbt(Pos, String?, Bool, Decl)
  /// A declaration written with `pub` (`pub(all)`, ...). The visibility has
  /// no meaning in MoonBit++; it marks what may be worth exporting to
  /// MoonBit (see the `#mbt` hints).
  DPub(Decl)
  /// `derive(Show, Eq)` after an enum or struct: the traits (with their
  /// positions) whose instances the checker generates.
  DDerive(Array[(Pos, String)], Decl)
  /// `#timelimit(n)` (seconds) or `#timelimit(none)` (`None`): the time the
  /// checker may spend on the declaration.
  DLimit(Pos, Int32?, Decl)
  /// `#opaque`, `#opaque(sealed)` or `#unfold(f, g)` on a function (see
  /// doc/mbtpp/unfolding.md), `#partial`, or the universe levels of the
  /// declaration.
  DUnfoldAttr(Pos, UnfoldAttr, Decl)
} derive(Debug)

///|
pub extend Decl with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub(all) enum UnfoldAttr {
  /// `#opaque`: not unfolded during type checking, except where unfolded
  Opaque
  /// `#opaque(sealed)`: never unfolded outside its own definition
  Sealed
  /// `#unfold(f, g)`: `f` and `g` may be unfolded in the definition
  Unfolds(Array[(Pos, String)])
  /// `#partial`: the function may not terminate (see doc/mbtpp/safe.md)
  Partial
  /// The universe levels a declaration takes: `f.{u, v}` (not an attribute)
  Levels(Array[(Pos, String)])
} derive(Debug)

///|
pub extend UnfoldAttr with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// The declaration under its attributes.
pub fn Decl::inner(self : Decl) -> Decl {
  match self {
    DMbt(_, _, _, d)
    | DPub(d)
    | DDerive(_, d)
    | DLimit(_, _, d)
    | DUnfoldAttr(_, _, d) => d.inner()
    d => d
  }
}

///|
/// The universe levels that the declaration takes, if it says them.
fn Decl::levels(self : Decl) -> (Pos, Array[(Pos, String)])? {
  match self {
    DUnfoldAttr(p, Levels(ls), _) => Some((p, ls))
    DMbt(_, _, _, d)
    | DPub(d)
    | DDerive(_, d)
    | DLimit(_, _, d)
    | DUnfoldAttr(_, _, d) => d.levels()
    _ => None
  }
}

///|
pub fn Expr::pos(self : Expr) -> Pos {
  match self {
    EVar(p, _)
    | EHole(p)
    | EType(p)
    | ETypeAt(p, _)
    | ELevels(p, _, _)
    | EProp(p)
    | ELit(p, _)
    | EInterp(p, _)
    | EApp(p, _, _, _)
    | EPi(p, _, _, _, _)
    | ELam(p, _, _, _, _)
    | EBlock(p, _)
    | EIf(p, _, _, _)
    | EMatch(p, _, _, _)
    | EAnn(p, _, _)
    | EField(p, _, _)
    | EMethod(p, _, _, _, _)
    | EBin(p, _, _, _)
    | EUn(p, _, _)
    | ETuple(p, _)
    | EArray(p, _)
    | ESys(p, _)
    | EStruct(p, _)
    | ETry(p, _, _, _)
    | ETryQ(p, _)
    | ERaise(p, _)
    | EPerform(p, _, _)
    | EMonad(p, _)
    | EUnfold(p, _, _)
    | EBind(p, _)
    | EProof(p, _)
    | EReturn(p, _)
    | EBreak(p, _, _)
    | EContinue(p, _, _)
    | ELoop(p, _, _, _)
    | ERange(p, _, _, _)
    | ETagged(p, _, _, _)
    | EIs(p, _, _)
    | EEff(p, _, _) => p
  }
}

///|
pub fn Pat::pos(self : Pat) -> Pos {
  match self {
    PVar(p, _)
    | PWild(p)
    | PCon(p, _, _, _)
    | PLit(p, _)
    | PTuple(p, _)
    | POr(p, _, _)
    | PAs(p, _, _)
    | PArray(p, _, _, _)
    | PRange(p, _, _, _)
    | PStruct(p, _, _)
    | PLabel(p, _, _) => p
  }
}

///|
/// Typed (native) translation. A function whose parameters and result have
/// types that MoonBit can represent directly, and whose body stays in a
/// first-order fragment, is translated to an ordinary (possibly generic)
/// MoonBit function over native types (`f_t`); the uniform version `f`
/// becomes a wrapper converting its arguments and result, with the type
/// parameters instantiated to `Value`. Other functions keep the uniform
/// translation.
///
/// Native types: `Int`, `Double`, `Bool`, `Char`, `String`, `Unit`, `Nat`
/// (MoonBit's `BigInt`), type parameters, and datatypes whose parameters are types and whose (not
/// erased) fields are native. Indices and erased fields disappear: e.g.
/// `Vector[T](n)` becomes the MoonBit enum `E_Vector[T0]` with constructors
/// `Nil` and `Cons(T0, E_Vector[T0])`. A `#mbt` datatype is the MoonBit type
/// of its name (generated with that name, or an existing one), and a bound
/// `[T : Tr]` with a `#mbt` trait is a MoonBit bound (see traits.mbt).
priv enum NTy {
  NInt
  NDouble
  NInt64
  NUInt
  NUInt64
  NByte
  NFloat
  NBool
  NChar
  NString
  NUnit
  /// A `BigInt`: MoonBit++'s `BigInt` (`NNat("BigInt")`), or a value of a
  /// Nat-like datatype (`Nat`, `Fin`, ...; see natlike.mbt).
  NNat(String)
  NEnum(String, Array[NTy])
  /// An opaque MoonBit type (`Json`, `@bigint.BigInt`, `@hashmap.HashMap[K, V]`),
  /// used as is.
  NForeign(String, Array[NTy])
  /// The k-th type parameter (of the enum or function being translated).
  NVar(Int32)
  /// A function type `(A, B) -> C` (one argument group).
  NFun(Array[NTy], NTy)
  /// An async function type `async (A, B) -> C`: native only (`Value`
  /// functions are synchronous).
  NAsyncFun(Array[NTy], NTy)
  /// The type of `break`, `continue`, `return`, ... (any type).
  NAny
  /// `Self` in a trait declaration.
  NSelf
} derive(Eq)

///|
priv struct TSig {
  /// Parameter index -> native type (`None` for erased parameters).
  params : Array[NTy?]
  /// For each parameter: the index of the type parameter it is, if any.
  tparams : Array[Int32?]
  ntvars : Int32
  result : NTy
  /// `#mbt` trait bounds of the type parameters.
  bounds : Array[(Int32, String)]
}

///|
priv enum TLocal {
  TVar(String, NTy)
  TMut(String, NTy)
  /// A type parameter, standing for the given native type.
  TType(NTy)
  TNone
}

///|
/// What a variable of a type expression stands for.
priv enum TyCtx {
  TyIs(NTy)
  TyOther
}

///|
fn tpush(env : Array[TLocal], l : TLocal) -> Array[TLocal] {
  let e = env.copy()
  e.push(l)
  e
}

///|
fn unify_nty(a : NTy, b : NTy) -> NTy? {
  match (a, b) {
    (NAny, t) | (t, NAny) => Some(t)
    _ => if a == b { Some(a) } else { None }
  }
}

///|
fn subst_nty(t : NTy, args : Array[NTy]) -> NTy {
  match t {
    NVar(k) => if k < args.length() { args[k] } else { t }
    NEnum(d, xs) => NEnum(d, xs.map(x => subst_nty(x, args)))
    NForeign(d, xs) => NForeign(d, xs.map(x => subst_nty(x, args)))
    NFun(ps, r) => NFun(ps.map(x => subst_nty(x, args)), subst_nty(r, args))
    NAsyncFun(ps, r) =>
      NAsyncFun(ps.map(x => subst_nty(x, args)), subst_nty(r, args))
    _ => t
  }
}

///|
fn has_var(t : NTy) -> Bool {
  match t {
    NVar(_) => true
    NEnum(_, xs) | NForeign(_, xs) => xs.iter().any(has_var)
    NFun(ps, r) | NAsyncFun(ps, r) => ps.iter().any(has_var) || has_var(r)
    _ => false
  }
}

///|
/// Does the type parameter `k` occur in `t`?
fn has_tvar(t : NTy, k : Int32) -> Bool {
  match t {
    NVar(j) => j == k
    NEnum(_, xs) | NForeign(_, xs) => xs.iter().any(x => has_tvar(x, k))
    NFun(ps, r) | NAsyncFun(ps, r) =>
      ps.iter().any(x => has_tvar(x, k)) || has_tvar(r, k)
    _ => false
  }
}

///|
/// Can datatype `d` be a native MoonBit enum?
fn Gen::enum_ok(self : Gen, d : String) -> Bool {
  match self.enums_ok.get(d) {
    Some(b) => return b
    None => ()
  }
  let ok = match @tt.data_info(d) {
    Some(di) =>
      !di.builtin &&
      !di.is_prop &&
      !(kan.val && @tt.is_special(d)) &&
      !di.is_trait &&
      // effect capabilities stay uniform: their fields are closures of any
      // type (see tt/effects.mbt)
      !@tt.is_effect(d) &&
      !d.has_prefix("%") &&
      (!d.has_prefix("@") || is_mbt_type(d)) &&
      di.cons.length() > 0 &&
      data_type_params(d) is Some(_)
    None => false
  }
  if !ok {
    self.enums_ok.set(d, false)
    return false
  }
  // assume it is (recursive types), then check the fields
  self.enums_ok.set(d, true)
  for c in @tt.data_info(d).unwrap().cons {
    if self.con_fields(c) is None {
      self.enums_ok.set(d, false)
      return false
    }
  }
  if self.is_nested(d) {
    self.enums_ok.set(d, false)
    return false
  }
  true
}

///|
/// Does the datatype `d` contain itself at larger types (`enum T[A] {
/// N(T[(A, A)]) }`)? MoonBit makes an instance of a type and of its functions
/// for each type argument, and these have no end.
fn Gen::is_nested(self : Gen, d : String) -> Bool {
  let nested = (t : NTy) => {
    letrec go = (t : NTy) => {
      match t {
        NEnum(e, xs) =>
          (xs.iter().any(grows) && self.data_reaches(e, d)) || xs.iter().any(go)
        NForeign(_, xs) => xs.iter().any(go)
        NFun(ps, r) | NAsyncFun(ps, r) => ps.iter().any(go) || go(r)
        _ => false
      }
    }
    go(t)
  }
  @tt.data_info(d).unwrap().cons
  .iter()
  .any(c => {
    self.con_fields(c).unwrap_or([]).iter().any(f => f is Some(t) && nested(t))
  })
}

///|
/// Is `t` a type made of type parameters, not just one of them?
fn grows(t : NTy) -> Bool {
  !(t is NVar(_)) && has_var(t)
}

///|
/// Do the values of the datatype `e` contain values of `d`?
fn Gen::data_reaches(self : Gen, e : String, d : String) -> Bool {
  let seen : Array[String] = [e]
  letrec add = (t : NTy) => {
    match t {
      NEnum(x, xs) => {
        if !seen.contains(x) {
          seen.push(x)
        }
        xs.each(add)
      }
      NForeign(_, xs) => xs.each(add)
      NFun(ps, r) | NAsyncFun(ps, r) => {
        ps.each(add)
        add(r)
      }
      _ => ()
    }
  }
  for i = 0; i < seen.length(); i = i + 1 {
    if seen[i] == d {
      return true
    }
    if @tt.data_info(seen[i]) is Some(di) {
      for c in di.cons {
        for f in self.con_fields(c).unwrap_or([]) {
          if f is Some(t) {
            add(t)
          }
        }
      }
    }
  }
  false
}

///|
/// Which parameters of datatype `d` are types (`[T]`); the others (values,
/// like `n : Nat`, and propositions) are dropped from its native enum, as
/// indices are: its fields may only use them where they are erased.
fn data_type_params(d : String) -> Array[Bool]? {
  let di = @tt.data_info(d).unwrap()
  let out : Array[Bool] = []
  let mut t = @tt.globals.get(d).unwrap().ty
  for _ in 0..<di.nparams {
    match t {
      Pi(_, _, _, a, b) => {
        out.push(a is U(_))
        t = b
      }
      _ => return None
    }
  }
  Some(out)
}

///|
/// The native type arguments of an application of datatype `d` (to its type
/// parameters only).
fn Gen::native_targs(
  self : Gen,
  d : String,
  args : Array[@tt.Tm],
  arg : (@tt.Tm) -> NTy?,
) -> Array[NTy]? {
  ignore(self)
  let tps = match data_type_params(d) {
    Some(tps) => tps
    None => return None
  }
  if args.length() < tps.length() {
    return None
  }
  let targs : Array[NTy] = []
  for k = 0; k < tps.length(); k = k + 1 {
    if tps[k] {
      match arg(args[k]) {
        Some(a) => targs.push(a)
        None => return None
      }
    }
  }
  Some(targs)
}

///|
/// The native types of the own fields of a constructor (`None` for erased
/// fields), in terms of the datatype's parameters (`NVar`).
fn Gen::con_fields(self : Gen, c : String) -> Array[NTy?]? {
  let ci = match @tt.con_info(c) {
    Some(ci) => ci
    None => return None
  }
  let mut t = @tt.globals.get(c).unwrap().ty
  let ctx : Array[TyCtx] = []
  let tps = match data_type_params(ci.data) {
    Some(tps) => tps
    None => return None
  }
  let mut ntv = 0
  for k = 0; k < ci.nparams; k = k + 1 {
    match t {
      Pi(_, _, _, _, b) => {
        if tps[k] {
          ctx.push(TyIs(NVar(ntv)))
          ntv = ntv + 1
        } else {
          ctx.push(TyOther)
        }
        t = b
      }
      _ => return None
    }
  }
  let out : Array[NTy?] = []
  for j = 0; j < ci.nargs; j = j + 1 {
    match t {
      Pi(_, _, _, a, b) => {
        if self.er.con_erased(c, j) {
          out.push(None)
        } else if type_has_row_var(a) {
          // an effect that is a parameter of the datatype may be a `ctl` one
          return None
        } else {
          match self.native_ty_in(ctx, a) {
            Some(nt) => out.push(Some(nt))
            None => return None
          }
        }
        ctx.push(TyOther)
        t = b
      }
      _ => return None
    }
  }
  Some(out)
}

///|
/// The native type denoted by a type term, in a context saying what its
/// variables stand for.
fn Gen::native_ty_in(self : Gen, ctx : Array[TyCtx], t : @tt.Tm) -> NTy? {
  match t {
    Var(ix) => {
      let i = ctx.length() - 1 - ix
      if i >= 0 && ctx[i] is TyIs(nt) {
        Some(nt)
      } else {
        None
      }
    }
    Global("Int") => Some(NInt)
    Global("Double") => Some(NDouble)
    Global("Int64") => Some(NInt64)
    Global("UInt") => Some(NUInt)
    Global("UInt64") => Some(NUInt64)
    Global("Byte") => Some(NByte)
    Global("Float") => Some(NFloat)
    Global("Bool") => Some(NBool)
    Global("Char") => Some(NChar)
    Global("String") => Some(NString)
    Global("Unit") => Some(NUnit)
    Global("BigInt") => Some(NNat("BigInt"))
    Pi(_, Expl, true, _, _) => {
      // one explicit argument group; the result may not depend on it
      let ps : Array[NTy] = []
      let ctx2 = ctx.copy()
      let mut cur = t
      let mut first = true
      while cur is Pi(_, Expl, g, a, b) && (first || !g) {
        first = false
        match self.native_ty_in(ctx2, a) {
          Some(nt) => ps.push(nt)
          None => return None
        }
        ctx2.push(TyOther)
        cur = b
      }
      let (r, is_async) = match cur {
        // it returns a computation, not a value (see tt/ctl.mbt)
        Raises(_, e) if @tt.has_ctl_effect(e) => return None
        Raises(r, e) =>
          (r, @tt.tm_effect(e).0 || (self.async_vars && row_has_var(e)))
        _ => (cur, false)
      }
      match self.native_ty_in(ctx2, r) {
        Some(nr) if is_async => Some(NAsyncFun(ps, nr))
        Some(nr) => Some(NFun(ps, nr))
        None => None
      }
    }
    _ => {
      let (h, args) = flatten_app(t)
      match h {
        // MoonBit's array; never converted to `Value` (the uniform code has
        // its own arrays, and both could not share mutations)
        Global("Array") if args.length() == 1 =>
          match self.native_ty_in(ctx, args[0]) {
            Some(a) => Some(NForeign("Array", [a]))
            None => None
          }
        // (the types of MoonBit++ itself, like the interval, have no
        // MoonBit type)
        Global(d) if d.has_prefix("%") || d == "Code" => None
        Global(d) if @tt.is_foreign_type(d) => {
          let np = @tt.data_info(d).unwrap().nparams
          if args.length() < np {
            return None
          }
          let targs : Array[NTy] = []
          for k = 0; k < np; k = k + 1 {
            match self.native_ty_in(ctx, args[k]) {
              Some(a) => targs.push(a)
              None => return None
            }
          }
          Some(NForeign(d, targs))
        }
        Global(d) if self.nat_like(d) is Some(_) => Some(NNat(d))
        Global(d) if self.enum_ok(d) =>
          self
          .native_targs(d, args, a => self.native_ty_in(ctx, a))
          .map(targs => NEnum(d, targs))
        // a type alias (`typealias Int as Expr`, kept in the types of
        // fields): its definition
        Global(n) if @tt.globals.get(n)
          is Some({ kind: GFunc(Some(_), _, _), .. }) => {
          let t2 = @tt.head_tm(ctx.length(), t)
          if flatten_app(t2).0 is Global(m) && m == n {
            None
          } else {
            self.native_ty_in(ctx, t2)
          }
        }
        _ => None
      }
    }
  }
}

///|
fn enum_name(d : String) -> String {
  let buf = StringBuilder()
  for c in d {
    if is_ident_char(c) {
      buf.write_char(c)
    } else {
      buf.write_char('_')
    }
  }
  "E_" + buf.to_string()
}

///|
fn enum_fn(d : String, what : String) -> String {
  let buf = StringBuilder()
  for c in d {
    if c >= 'A' && c <= 'Z' {
      buf.write_char(Int32::unsafe_to_char(c.to_int() + 32))
    } else if is_ident_char(c) {
      buf.write_char(c)
    } else {
      buf.write_char('_')
    }
  }
  buf.to_string() + "_" + what
}

///|
/// The constructor name in a native enum (upper case, as MoonBit requires).
fn native_con(c : String) -> String {
  let s = short_con(c)
  match s.get_char(0) {
    Some(ch) if ch >= 'a' && ch <= 'z' =>
      Int32::unsafe_to_char(ch.to_int() - 32).to_string() +
      s.unsafe_substring(start=1, end=s.length())
    _ => s
  }
}

///|
fn tvar(k : Int32) -> String {
  "T" + k.to_string()
}

///|
fn Gen::mbt_ty(self : Gen, t : NTy) -> String {
  match t {
    NInt => "Int"
    NDouble => "Double"
    NInt64 => "Int64"
    NUInt => "UInt"
    NUInt64 => "UInt64"
    NByte => "Byte"
    NFloat => "Float"
    NBool => "Bool"
    NChar => "Char"
    NString => "String"
    NUnit | NAny => "Unit"
    NNat(_) => "BigInt"
    NSelf => "Self"
    NVar(k) => tvar(k)
    NFun(ps, r) =>
      "(" + self.mbt_params(ps) + ") -> " + self.mbt_result(r) + " raise"
    NAsyncFun(ps, r) =>
      "async (" + self.mbt_params(ps) + ") -> " + self.mbt_result(r) + " raise"
    NEnum(d, args) => {
      self.need_enum(d)
      if args.length() == 0 {
        data_name(d)
      } else {
        data_name(d) + "[" + args.map(a => self.mbt_ty(a)).join(", ") + "]"
      }
    }
    NForeign(d, args) =>
      if args.length() == 0 {
        d
      } else {
        d + "[" + args.map(a => self.mbt_ty(a)).join(", ") + "]"
      }
  }
}

///|
/// The variant of `Foreign` boxing values of the opaque MoonBit type `ty` in
/// the uniform representation.
fn Gen::foreign_variant(self : Gen, ty : String) -> String {
  if !self.foreign.contains(ty) {
    self.foreign.set(ty, "F" + self.foreign.length().to_string())
    self.foreign_order.push(ty)
  }
  self.foreign.get(ty).unwrap()
}

///|
/// Convert native `e` of type `t` to a `Value`. `convs[k]` converts values
/// of the type parameter k (`None`: they are already `Value`s), and `back[k]`
/// converts them back (in the arguments of functions).
fn Gen::to_value(
  self : Gen,
  t : NTy,
  e : String,
  convs : Array[String]?,
  back~ : Array[String]? = None,
) -> String {
  match t {
    NInt => "VInt(" + e + ")"
    NDouble => "VDouble(" + e + ")"
    NInt64 => "VInt64(" + e + ")"
    NUInt => "VUInt(" + e + ")"
    NUInt64 => "VUInt64(" + e + ")"
    NByte => "VByte(" + e + ")"
    NFloat => "VFloat(" + e + ")"
    NBool => "VBool(" + e + ")"
    NChar => "VChar(" + e + ")"
    NString => "VStr(" + e + ")"
    NNat(_) => "VNat(" + e + ")"
    NUnit | NAny => "{ ignore(" + e + "); VUnit }"
    NSelf => e
    NVar(k) =>
      match convs {
        Some(cs) => cs[k] + "(" + e + ")"
        None => e
      }
    // not convertible (see `convertible`)
    NAsyncFun(_, _) => "abort(\"an async function as a Value\")"
    NFun(ps, r) => {
      // a curried Value function calling the native one
      let f = self.name("f")
      let xs = ps.map(_ => self.name("a"))
      let call = f +
        "(" +
        (if unit_only(ps) {
          ""
        } else {
          ps
          .mapi((i, p) => self.of_value(p, xs[i], back, back=convs))
          .join(", ")
        }) +
        ")"
      let mut code = self.to_value(r, call, convs, back~)
      for i = xs.length() - 1; i >= 0; i = i - 1 {
        code = "VFun(" + xs[i] + " => " + code + ")"
      }
      "{\nlet " + f + " = " + e + "\n" + code + "\n}"
    }
    NEnum(d, args) => {
      self.need_enum(d)
      let fs = args.map(a => self.to_fn(a, convs, back))
      if takes_values(self, d) {
        fs.append(args.map(a => self.of_fn(a, back, convs)))
      }
      enum_fn(d, "to_value") + "(" + [e, ..fs].join(", ") + ")"
    }
    // arrays (and other types with arguments) are not converted (see
    // `convertible`): the conversions of a native enum with such fields are
    // never called
    NForeign(_, [_, ..]) => "abort(\"an array cannot be converted\")"
    // only types without arguments are converted (see `convertible`)
    NForeign(_, _) =>
      "VForeign(" + self.foreign_variant(self.mbt_ty(t)) + "(" + e + "))"
  }
}

///|
/// Convert the `Value` `e` to the native type `t` (see `to_value`).
fn Gen::of_value(
  self : Gen,
  t : NTy,
  e : String,
  convs : Array[String]?,
  back~ : Array[String]? = None,
) -> String {
  self.may_raise = true
  match t {
    NInt => "as_int(" + e + ")"
    NDouble => "as_double(" + e + ")"
    NInt64 => "as_int64(" + e + ")"
    NUInt => "as_uint(" + e + ")"
    NUInt64 => "as_uint64(" + e + ")"
    NByte => "as_byte(" + e + ")"
    NFloat => "as_float(" + e + ")"
    NBool => "as_bool(" + e + ")"
    NChar => "as_char(" + e + ")"
    NString => "as_str(" + e + ")"
    NNat(_) => "as_nat(" + e + ")"
    NUnit | NAny => "as_unit(" + e + ")"
    NSelf => e
    NVar(k) =>
      match convs {
        Some(cs) => cs[k] + "(" + e + ")"
        None => e
      }
    NAsyncFun(_, _) => "abort(\"an async function from a Value\")"
    NFun(ps, r) => {
      // a native function applying the Value function
      let f = self.name("f")
      let xs = ps.map(_ => self.name("a"))
      let mut call = f
      for i = 0; i < xs.length(); i = i + 1 {
        call = "apply(" +
          call +
          ", " +
          self.to_value(ps[i], xs[i], back, back=convs) +
          ")"
      }
      // `() -> T`: the argument is `()`
      if unit_only(ps) {
        call = "apply(" + f + ", VUnit)"
      }
      "{\nlet " +
      f +
      " = " +
      e +
      "\n(" +
      (if unit_only(ps) { "" } else { xs.join(", ") }) +
      ") => " +
      self.of_value(r, call, convs, back~) +
      "\n}"
    }
    NEnum(d, args) => {
      self.need_enum(d)
      let fs = args.map(a => self.of_fn(a, convs, back))
      if takes_values(self, d) {
        fs.append(args.map(a => self.to_fn(a, back, convs)))
      }
      enum_fn(d, "of_value") + "(" + [e, ..fs].join(", ") + ")"
    }
    NForeign(_, [_, ..]) => "abort(\"an array cannot be converted\")"
    NForeign(_, _) => {
      let ty = self.mbt_ty(t)
      "(match " +
      e +
      " {\nVForeign(" +
      self.foreign_variant(ty) +
      "(x)) => x\nv => rt_fail(\"expected a value of type " +
      ty +
      ", got \" + show_value(v))\n})"
    }
  }
}

///|
/// `to_value` as a function.
fn Gen::to_fn(
  self : Gen,
  t : NTy,
  convs : Array[String]?,
  back : Array[String]?,
) -> String {
  let x = self.name("x")
  let c = self.to_value(t, x, convs, back~)
  // not `(x => x)`: `moon fmt` turns it into `x => { x }`, a record
  if c == x {
    "value_id"
  } else {
    "(" + x + " => " + c + ")"
  }
}

///|
/// `of_value` as a function.
fn Gen::of_fn(
  self : Gen,
  t : NTy,
  convs : Array[String]?,
  back : Array[String]?,
) -> String {
  let x = self.name("x")
  let c = self.of_value(t, x, convs, back~)
  if c == x {
    "value_id_raise"
  } else {
    "(" + x + " => " + c + ")"
  }
}

///|
/// Does the datatype `d` have a function that takes values of its type
/// parameters (`f : (A) -> B`)? They are converted in the other direction, so
/// the conversions of `d` need those of its parameters in both.
fn takes_values(gen : Gen, d : String) -> Bool {
  let seen : Map[String, Bool] = Map([])
  letrec data = (d : String) => {
    if seen.contains(d) {
      return false
    }
    seen.set(d, true)
    guard @tt.data_info(d) is Some(di) else { return false }
    di.cons
    .iter()
    .any(c => {
      guard gen.con_fields(c) is Some(fs) else { return false }
      fs.iter().any(f => f is Some(t) && taken(t, false))
    })
  }
  and taken = (t : NTy, neg : Bool) => {
    match t {
      NVar(_) => neg
      NFun(ps, r) => ps.iter().any(p => taken(p, !neg)) || taken(r, neg)
      NEnum(d, args) =>
        args.iter().any(a => taken(a, neg)) ||
        (args.iter().any(a => taken(a, true) || taken(a, false)) && data(d))
      _ => false
    }
  }
  data(d)
}

///|
/// Emit a native enum (once) with its conversions.
fn Gen::need_enum(self : Gen, d : String) -> Unit {
  if self.dry || self.enums_done.contains(d) {
    return
  }
  self.enums_done.push(d)
  self.apart(() => self.write_enum(d))
}

///|
fn Gen::write_enum(self : Gen, d : String) -> Unit {
  let di = @tt.data_info(d).unwrap()
  let n = data_type_params(d).unwrap().filter(b => b).length()
  let tvs : Array[String] = []
  for k = 0; k < n; k = k + 1 {
    tvs.push(tvar(k))
  }
  let gen = if n == 0 { "" } else { "[" + tvs.join(", ") + "]" }
  let en = data_name(d) + gen
  let to_convs = tvs.mapi((k, _) => "to" + k.to_string())
  let of_convs = tvs.mapi((k, _) => "of" + k.to_string())
  let to_params = tvs.mapi((k, tv) => to_convs[k] + " : (" + tv + ") -> Value")
  let of_params = tvs.mapi((k, tv) => {
    of_convs[k] + " : (Value) -> " + tv + " raise"
  })
  if takes_values(self, d) {
    let (ts, os) = (to_params.copy(), of_params.copy())
    to_params.append(os)
    of_params.append(ts)
  }
  let decl = StringBuilder()
  let to = StringBuilder()
  let of = StringBuilder()
  let is_struct = is_mbt_struct(d)
  // an existing MoonBit type is not declared
  let emit_decl = match @tt.mbt_info(d) {
    Some(info) => info.defined
    None => true
  }
  decl.write_string(
    "\n/// MoonBit++ " +
    d +
    "\n" +
    (if is_mbt_type(d) { "pub(all) " } else { "" }) +
    (if is_struct { "struct " } else { "enum " }) +
    en +
    " {\n",
  )
  to.write_string(
    "\nfn" +
    gen +
    " " +
    enum_fn(d, "to_value") +
    "(" +
    ["x : " + en, ..to_params].join(", ") +
    ") -> Value {\n  match x {\n",
  )
  of.write_string(
    "\nfn" +
    gen +
    " " +
    enum_fn(d, "of_value") +
    "(" +
    ["v : Value", ..of_params].join(", ") +
    ") -> " +
    en +
    " raise {\n  match " +
    (if kan.val { "kan_view(v)" } else { "v" }) +
    " {\n",
  )
  for c in di.cons {
    let fields = self.con_fields(c).unwrap()
    let cn = native_con(c)
    let kept : Array[(String, NTy)] = []
    let vpats : Array[String] = []
    for j = 0; j < fields.length(); j = j + 1 {
      match fields[j] {
        Some(ft) => {
          let x = "a" + j.to_string()
          kept.push((x, ft))
          vpats.push(x)
        }
        None => ()
      }
    }
    let args = if kept.length() == 0 {
      ""
    } else {
      "(" + kept.map(k => k.0).join(", ") + ")"
    }
    if is_struct {
      let names = struct_fields(d)
      for k = 0; k < kept.length(); k = k + 1 {
        decl.write_string(
          "  " + names[k] + " : " + self.mbt_ty(kept[k].1) + "\n",
        )
      }
    } else {
      decl.write_string(
        "  " +
        cn +
        (if kept.length() == 0 {
          ""
        } else {
          "(" + kept.map(k => self.mbt_ty(k.1)).join(", ") + ")"
        }) +
        "\n",
      )
    }
    ignore(args)
    to.write_string(
      "    " +
      self.con_pat(d, c, kept.map(k => k.0)) +
      " => " +
      self.con_code(
        c,
        kept.map(k => {
          self.to_value(k.1, k.0, Some(to_convs), back=Some(of_convs))
        }),
      ) +
      "\n",
    )
    of.write_string(
      "    " +
      self.con_code(c, vpats) +
      " => " +
      self.con_expr(
        d,
        c,
        kept.map(k => {
          self.of_value(k.1, k.0, Some(of_convs), back=Some(to_convs))
        }),
      ) +
      "\n",
    )
  }
  // traits that MoonBit derives (`derive(ToJson)` of a `#mbt` type)
  let derives = @tt.mbt_derives.get(d).unwrap_or([])
  decl.write_string(
    if derives.length() == 0 {
      "}\n"
    } else {
      "} derive(" + derives.join(", ") + ")\n"
    },
  )
  to.write_string("  }\n}\n")
  of.write_string(
    "    _ => rt_fail(\"expected a " + d + ", got \" + show_value(v))\n  }\n}\n",
  )
  let into = self.data_convertible(d, true, [])
  // a newtype is a tuple struct
  let decl = match self.newtype_field(d) {
    Some(ft) => "\n/// MoonBit++ \{d}\nstruct \{en}(\{self.mbt_ty(ft)})\n"
    None => decl.to_string()
  }
  self.write_to(
    self.file_of(d),
    (if emit_decl { decl } else { "" }) +
    to.to_string() +
    (if into { of.to_string() } else { "" }),
  )
}

///|
/// The native signature of a global function, if it has one: its type
/// parameters are the erased implicit parameters of type `Type`.
fn Gen::native_sig(self : Gen, name : String) -> TSig? {
  let n = match func_arity(name) {
    Some(n) => n
    None => return None
  }
  let mut t = @tt.globals.get(name).unwrap().ty
  let params : Array[NTy?] = []
  let tparams : Array[Int32?] = []
  let ctx : Array[TyCtx] = []
  let bounds : Array[(Int32, String)] = []
  let mut ntvars = 0
  for i = 0; i < n; i = i + 1 {
    match t {
      Pi(_, Inst, _, a, b) if !self.er.fun_erased(name, i) => {
        // a `#mbt` bound: MoonBit finds the instance
        match bound_of(ctx, a) {
          Some(bd) => bounds.push(bd)
          None => return None
        }
        params.push(None)
        tparams.push(None)
        ctx.push(TyOther)
        t = b
      }
      Pi(_, icit, _, a, b) => {
        if self.er.fun_erased(name, i) {
          params.push(None)
          // an effect variable is not a type parameter (tt/effects.mbt)
          if a is U(_) && !@tt.only_in_rows(b) {
            tparams.push(Some(ntvars))
            ctx.push(TyIs(NVar(ntvars)))
            ntvars = ntvars + 1
          } else {
            tparams.push(None)
            ctx.push(TyOther)
          }
        } else if icit == Inst {
          return None
        } else {
          // an explicit parameter, or an implicit value used at run time
          // (not erased): an ordinary parameter
          match self.native_ty_in(ctx, a) {
            Some(nt) => params.push(Some(nt))
            None => return None
          }
          tparams.push(None)
          ctx.push(TyOther)
        }
        t = b
      }
      _ => return None
    }
  }
  let result = match t {
    Raises(r, _) => r
    _ => t
  }
  match self.native_ty_in(ctx, result) {
    Some(r) => {
      // MoonBit rejects unused type parameters (an effect variable is a
      // type parameter only used in effect rows): use the uniform code
      for k = 0; k < ntvars; k = k + 1 {
        if !has_tvar(r, k) &&
          !params.iter().any(p => p is Some(pt) && has_tvar(pt, k)) {
          return None
        }
      }
      // MoonBit infers the type parameters from the arguments and result
      for bd in bounds {
        if !has_tvar(r, bd.0) &&
          !params.iter().any(p => p is Some(pt) && has_tvar(pt, bd.0)) {
          return None
        }
      }
      Some({ params, tparams, ntvars, result: r, bounds, })
    }
    None => None
  }
}

///|
/// Typed translation of terms: a function in the typed fragment (see
/// native.mbt for its types, native_prims.mbt for the primitives) becomes
/// an ordinary MoonBit function over native types; `NotTyped` is raised
/// for a term outside the fragment, which keeps the uniform translation.

///|
/// A term outside the typed fragment.
priv suberror NotTyped

///|
fn unify_t(a : NTy, b : NTy) -> NTy raise NotTyped {
  match unify_nty(a, b) {
    Some(t) => t
    None => raise NotTyped
  }
}

///|
/// The context of type expressions corresponding to a typed environment.
fn ty_ctx(env : Array[TLocal]) -> Array[TyCtx] {
  env.map(l => {
    match l {
      TType(t) => TyIs(t)
      _ => TyOther
    }
  })
}

///|
fn Gen::type_arg(
  self : Gen,
  env : Array[TLocal],
  t : @tt.Tm,
) -> NTy raise NotTyped {
  match self.native_ty_in(ty_ctx(env), t) {
    Some(nt) => nt
    None => raise NotTyped
  }
}

///|
fn Gen::typed_args(
  self : Gen,
  env : Array[TLocal],
  args : Array[@tt.Tm],
  tys : Array[NTy],
) -> Array[String] raise NotTyped {
  if args.length() != tys.length() {
    raise NotTyped
  }
  let out : Array[String] = []
  for k = 0; k < args.length(); k = k + 1 {
    out.push(self.typed_check(env, args[k], tys[k]))
  }
  out
}

///|
/// Translate `t` at the expected type `ty` (lambdas need it for their
/// parameters).
fn Gen::typed_check(
  self : Gen,
  env : Array[TLocal],
  t : @tt.Tm,
  ty : NTy,
) -> String raise NotTyped {
  match (t, ty) {
    (Lam(_, Expl, _, _), NFun(ps, r) | NAsyncFun(ps, r)) => {
      let is_async = ty is NAsyncFun(_, _)
      let mut e = env
      let xs : Array[String] = []
      let mut b = t
      for p in ps {
        match b {
          Lam(x, Expl, _, rest) => {
            let n = self.name(x)
            xs.push(n)
            e = tpush(e, TVar(n, p))
            b = rest
          }
          _ => raise NotTyped
        }
      }
      // `return` in the lambda returns from it; its errors are its own
      let saved = self.cur_result
      let outer = self.may_raise
      self.cur_result = Some(r)
      let res = Ok(self.typed(e, b)) catch { err => Err(err) }
      self.cur_result = saved
      self.may_raise = outer
      let (cb, tb) = match res {
        Ok(x) => x
        Err(_) => raise NotTyped
      }
      ignore(unify_t(tb, r))
      // `{ x }` would be a record (and `moon fmt` drops parentheses)
      let cb = if is_ident(cb) { "let r_ = " + cb + "\nr_" } else { cb }
      // `() -> T`: no parameter in MoonBit, the variable is `()`
      let (xs, cb) = if unit_only(ps) {
        ([], "let " + xs[0] + " = ()\n" + cb)
      } else {
        (xs, cb)
      }
      let ps = if unit_only(ps) { [] } else { ps }
      if is_async {
        // an async closure (arrow functions cannot be async)
        let typed_ps = xs.mapi((i, x) => x + " : " + self.mbt_ty(ps[i]))
        return "async fn(" +
          typed_ps.join(", ") +
          ") -> " +
          self.mbt_result(r) +
          " raise {\n" +
          cb +
          "\n}"
      }
      "(" + xs.join(", ") + ") => {\n" + cb + "\n}"
    }
    // a top-level function as a value: `fn(x, y) { f(x, y) }` (an async
    // function has no uniform version to fall back to)
    (_, NFun(ps, _) | NAsyncFun(ps, _)) if is_global_fn(t) => {
      let k = ps.length()
      let mut b = @tt.shift_tm(t, k, 0)
      for i = 0; i < k; i = i + 1 {
        b = App(b, Var(k - 1 - i), Expl)
      }
      for i = k - 1; i >= 0; i = i - 1 {
        b = Lam("x" + i.to_string(), Expl, i == 0, b)
      }
      self.typed_check(env, b, ty)
    }
    (ArrayLit(es), NForeign("Array", [a])) =>
      "([" +
      es.map(x => self.typed_check(env, x, a)).join(", ") +
      "] : " +
      self.mbt_ty(ty) +
      ")"
    _ => {
      let (c, t2) = self.typed(env, t)
      ignore(unify_t(t2, ty))
      c
    }
  }
}

///|
fn Gen::typed_app(
  self : Gen,
  env : Array[TLocal],
  t : @tt.Tm,
) -> (String, NTy) raise NotTyped {
  let (h, args) = flatten_app(t)
  // Nat-like data are `BigInt`s (see natlike.mbt)
  if self.nat_numeral(t) is Some((k, d)) {
    return ("\{k}N", NNat(d))
  }
  match nat_prim(h) {
    Some(("%nat_deq", 2)) if args.length() == 2 && self.enum_ok("Dec") => {
      let cs = self.prim_args(env, args, [NNat("Nat"), NNat("Nat")])
      self.need_enum("Dec")
      return (
        "(if \{cs[0]} == \{cs[1]} { " +
        self.con_expr("Dec", "Dec::Yes", []) +
        " } else { " +
        self.con_expr("Dec", "Dec::No", []) +
        " })",
        NEnum("Dec", []),
      )
    }
    Some((p, k)) if args.length() == k && native_prims.get(p) is Some(_) => {
      let (tpl, tys, res) = native_prims.get(p).unwrap()
      return (subst_args(tpl, self.prim_args(env, args, tys)), res)
    }
    Some(_) => raise NotTyped
    None => ()
  }
  let n = match h {
    // a native constant, possibly a function called
    Global(n) if self.native_consts.contains(n) => {
      let nt = self.native_const_ty(n)
      if self.fn_raises(n) {
        self.may_raise = true
      }
      return self.apply_groups(env, self.gid(n) + "_n()", nt, args)
    }
    Global(n) => n
    Var(_) => {
      let (code0, ty0) = self.typed(env, h)
      return self.apply_groups(env, code0, ty0, args)
    }
    _ => raise NotTyped
  }
  let g = match @tt.globals.get(n) {
    Some(g) => g
    None => raise NotTyped
  }
  self.typed_global_app(env, n, g, args)
}

///|
/// The native type of a global constant.
fn Gen::native_const_ty(self : Gen, n : String) -> NTy raise NotTyped {
  match self.native_ty_in([], @tt.globals.get(n).unwrap().ty) {
    Some(nt) => nt
    None => raise NotTyped
  }
}

///|
/// The native code of a global constant whose definition is in the native
/// fragment, and its type.
fn Gen::typed_const(self : Gen, n : String) -> (String, NTy)? {
  let body = match body_of(n) {
    Some(b) => b
    _ => return None
  }
  let saved = self.cur_result
  let saved_raise = self.may_raise
  let saved_fn = self.cur_fn
  self.may_raise = false
  self.cur_fn = n
  let r = try {
    let nt = self.native_const_ty(n)
    // the code is the body of a function (`<id>_init`): `return` works
    self.cur_result = Some(nt)
    Some((self.typed_check([], body, nt), nt))
  } catch {
    _ => None
  }
  if self.dry && r is Some(_) && self.native_consts.contains(n) {
    self.raising.set(n, self.may_raise)
  }
  self.cur_result = saved
  self.may_raise = saved_raise
  self.cur_fn = saved_fn
  r
}

///|
/// May the native version of the function or constant `n` raise?
fn Gen::fn_raises(self : Gen, n : String) -> Bool {
  // (the analysis does not note what async functions raise)
  @tt.is_async_global(n) || self.raising.get(n).unwrap_or(true)
}

///|
/// Calling a function value `code0 : ty0`, one argument group at a time.
fn Gen::apply_groups(
  self : Gen,
  env : Array[TLocal],
  code0 : String,
  ty0 : NTy,
  args : Array[@tt.Tm],
) -> (String, NTy) raise NotTyped {
  let mut code = code0
  let mut ty = ty0
  let mut i = 0
  if args.length() > 0 {
    // native function values are `raise` functions
    self.may_raise = true
  }
  while i < args.length() {
    match ty {
      NFun(ps, r) | NAsyncFun(ps, r) if i + ps.length() <= args.length() => {
        let cs = self.typed_args(env, args[i:i + ps.length()].to_owned(), ps)
        code = if unit_only(ps) && cs[0] == "()" {
          code + "()"
        } else if unit_only(ps) {
          "{\nignore(" + cs[0] + ")\n" + code + "()\n}"
        } else {
          code + "(" + cs.join(", ") + ")"
        }
        ty = r
        i = i + ps.length()
      }
      _ => raise NotTyped
    }
  }
  (code, ty)
}

///|
/// An application of the global `n` (not a native constant).
fn Gen::typed_global_app(
  self : Gen,
  env : Array[TLocal],
  n : String,
  g : @tt.GEntry,
  args : Array[@tt.Tm],
) -> (String, NTy) raise NotTyped {
  match g.kind {
    GCon(ci) if self.nat_con(n) is Some((nl, true)) => {
      if args.length() != ci.nparams + ci.nargs {
        raise NotTyped
      }
      let x = self.typed_check(env, args[ci.nparams + nl.field], NNat(nl.data))
      ("(" + x + " + 1N)", NNat(nl.data))
    }
    GCon(ci) => {
      if args.length() != ci.nparams + ci.nargs || !self.enum_ok(ci.data) {
        raise NotTyped
      }
      let tps = data_type_params(ci.data).unwrap()
      let targs : Array[NTy] = []
      for k = 0; k < ci.nparams; k = k + 1 {
        if tps[k] {
          targs.push(self.type_arg(env, args[k]))
        }
      }
      let fields = self.con_fields(n).unwrap()
      let fargs : Array[@tt.Tm] = []
      let ftys : Array[NTy] = []
      for j = 0; j < ci.nargs; j = j + 1 {
        match fields[j] {
          Some(ft) => {
            fargs.push(args[ci.nparams + j])
            ftys.push(subst_nty(ft, targs))
          }
          None => ()
        }
      }
      let cs = self.typed_args(env, fargs, ftys)
      self.need_enum(ci.data)
      (self.con_expr(ci.data, n, cs), NEnum(ci.data, targs))
    }
    GPrim(p, k) if args.length() == k && p.has_prefix("@mbt:") =>
      self.typed_ffi(env, n, p, g.ty, args)
    GFunc(_, _, _) if method_of(n) is Some((tr, m)) =>
      self.typed_method(env, tr, m, args)
    // `abort(msg)`, `panic()`: of any type
    GPrim("%abort" | "%panic" as p, k) if args.length() == k => {
      let icits = binder_icits(g.ty, k)
      let msgs : Array[@tt.Tm] = []
      for i = 0; i < k; i = i + 1 {
        if icits[i] == Expl {
          msgs.push(args[i])
        }
      }
      if p == "%abort" && msgs.length() == 1 {
        ("abort(" + self.typed_check(env, msgs[0], NString) + ")", NAny)
      } else if p == "%panic" {
        ("panic()", NAny)
      } else {
        raise NotTyped
      }
    }
    // MoonBit's `physical_equal`, at any type
    GPrim("%physical_equal", 3) if args.length() == 3 => {
      let (ca, ta) = self.typed(env, args[1])
      let cb = self.typed_check(env, args[2], ta)
      ("physical_equal(" + ca + ", " + cb + ")", NBool)
    }
    GPrim("%ptr_deq", 3) if args.length() == 3 && self.enum_ok("Known") => {
      let (ca, ta) = self.typed(env, args[1])
      let cb = self.typed_check(env, args[2], ta)
      self.need_enum("Known")
      // `physical_equal(-0.0, 0.0)`, though they are not equal: only for the
      // types that cannot be `Double` for MoonBit
      let same = if self.ptr_deq_known(args) &&
        ta
        is (NEnum(_, _)
        | NNat(_)
        | NString
        | NForeign("Array", _)
        | NForeign("Json", _)) {
        "physical_equal(" + ca + ", " + cb + ")"
      } else {
        "{ let _ = \{ca}; let _ = \{cb}; false }"
      }
      (
        "(if \{same} { " +
        self.con_expr("Known", "Known::Proved", []) +
        " } else { " +
        self.con_expr("Known", "Known::Unknown", []) +
        " })",
        NEnum("Known", []),
      )
    }
    GPrim(p, k) if args.length() == k && p.has_prefix("%array_") =>
      self.typed_array(env, p, args)
    GPrim(p, k) if args.length() == k => {
      let (tpl, tys, res) = match native_prims.get(p) {
        Some(x) => x
        None => raise NotTyped
      }
      let icits = binder_icits(g.ty, k)
      let expl : Array[@tt.Tm] = []
      for i = 0; i < k; i = i + 1 {
        if icits[i] == Expl {
          expl.push(args[i])
        }
      }
      (subst_args(tpl, self.prim_args(env, expl, tys)), res)
    }
    GFunc(_, _, _) if self.async_instance(n, g.ty, args) => {
      if !self.ensure_async(n) {
        raise NotTyped
      }
      let saved = self.async_vars
      self.async_vars = true
      let sig = self.native_sig(n)
      self.async_vars = saved
      let sig = match sig {
        Some(s) if args.length() == s.params.length() => s
        _ => raise NotTyped
      }
      let inst : Array[NTy] = Array::make(sig.ntvars, NAny)
      for i = 0; i < args.length(); i = i + 1 {
        match sig.tparams[i] {
          Some(k) => inst[k] = self.type_arg(env, args[i])
          None => ()
        }
      }
      let ps : Array[@tt.Tm] = []
      let tys : Array[NTy] = []
      for i = 0; i < args.length(); i = i + 1 {
        match sig.params[i] {
          Some(nt) => {
            ps.push(args[i])
            tys.push(subst_nty(nt, inst))
          }
          None => ()
        }
      }
      let cs = self.typed_args(env, ps, tys)
      self.may_raise = true
      (self.gid(n) + "_ta(" + cs.join(", ") + ")", subst_nty(sig.result, inst))
    }
    GFunc(_, _, _) =>
      match self.native_sig(n) {
        Some(sig) if args.length() == sig.params.length() => {
          // instantiate the type parameters from the type arguments
          let inst : Array[NTy] = Array::make(sig.ntvars, NAny)
          for i = 0; i < args.length(); i = i + 1 {
            match sig.tparams[i] {
              Some(k) => inst[k] = self.type_arg(env, args[i])
              None => ()
            }
          }
          // a recursion at larger and larger types has no end of instances
          if inst.iter().any(grows) && @tt.calls_global(n, self.cur_fn) {
            raise NotTyped
          }
          let ps : Array[@tt.Tm] = []
          let tys : Array[NTy] = []
          for i = 0; i < args.length(); i = i + 1 {
            match sig.params[i] {
              Some(nt) => {
                ps.push(args[i])
                tys.push(subst_nty(nt, inst))
              }
              None => ()
            }
          }
          let res = subst_nty(sig.result, inst)
          for bd in sig.bounds {
            if !self.satisfies(inst[bd.0], bd.1) {
              raise NotTyped
            }
          }
          let cs = self.typed_args(env, ps, tys)
          let id = self.gid(n)
          if !self.typed_set.contains(n) || self.fn_raises(n) {
            self.may_raise = true
          }
          if self.typed_set.contains(n) && sig.bounds.length() > 0 {
            if inst.contains(NAny) {
              raise NotTyped
            }
            // the type parameters may only occur in the bounds
            (
              "(" + id + "_t(" + cs.join(", ") + ") : " + self.mbt_ty(res) + ")",
              res,
            )
          } else if self.typed_set.contains(n) {
            (id + "_t(" + cs.join(", ") + ")", res)
          } else if !self.wrappable(sig) || @tt.is_async_global(n) {
            // (an async function has no uniform version)
            raise NotTyped
          } else {
            // through the uniform version: only with concrete types
            if has_var(res) || tys.iter().any(has_var) {
              raise NotTyped
            }
            let vs = cs.mapi((i, c) => self.to_value(tys[i], c, None))
            (self.of_value(res, id + "(" + vs.join(", ") + ")", None), res)
          }
        }
        _ => raise NotTyped
      }
    _ => raise NotTyped
  }
}

///|
/// The arguments of a primitive (inserted in its template).
fn Gen::prim_args(
  self : Gen,
  env : Array[TLocal],
  args : Array[@tt.Tm],
  tys : Array[NTy],
) -> Array[String] raise NotTyped {
  // `1 + if c { a } else { b }` is not MoonBit
  self
  .typed_args(env, args, tys)
  .map(c => {
    if c.has_prefix("if ") || c.has_prefix("match ") {
      "(" + c + ")"
    } else {
      c
    }
  })
}

///|
/// A call of an imported MoonBit function from typed code: a direct MoonBit
/// call (no conversion), for scalar types, type parameters and functions.
/// `StringView` arguments and results are converted from and to `String`;
/// an optional argument `x? : T` given as `Some(e)` is passed as `x=e`, and
/// omitted when it is `None`.
fn Gen::typed_ffi(
  self : Gen,
  env : Array[TLocal],
  name : String,
  prim : String,
  ty : @tt.Tm,
  args : Array[@tt.Tm],
) -> (String, NTy) raise NotTyped {
  let labels = @tt.param_labels(name).unwrap_or([])
  // the declared types (with `NVar`s), and the type arguments
  let ctx : Array[TyCtx] = []
  let inst : Array[NTy] = []
  let conv : Array[String] = []
  let mut t = ty
  let mut expl = 0
  // a declared type, instantiated; its datatypes must be MoonBit types
  let decl_ty = (a : @tt.Tm) => {
    match self.native_ty_in(ctx, a) {
      Some(nt) if mbt_only(nt) => Some(subst_nty(nt, inst))
      _ => None
    }
  }
  for i = 0; i < args.length(); i = i + 1 {
    match t {
      Pi(_, Impl, _, U(_), b) if !@tt.only_in_rows(b) => {
        ctx.push(TyIs(NVar(inst.length())))
        inst.push(self.type_arg(env, args[i]))
        t = b
      }
      // an effect variable (tt/effects.mbt)
      Pi(_, Impl, _, U(_), b) => {
        ctx.push(TyOther)
        t = b
      }
      Pi(_, Inst, _, a, b) => {
        // a `#mbt` bound: MoonBit finds the impl
        match bound_of(ctx, a) {
          Some((k, tr)) if self.satisfies(inst[k], tr) => ()
          _ => raise NotTyped
        }
        ctx.push(TyOther)
        t = b
      }
      Pi(_, Expl, _, a, b) => {
        let label = if expl < labels.length() { labels[expl] } else { None }
        expl = expl + 1
        let unit_only = a is Global("Unit") &&
          i == args.length() - 1 &&
          expl == 1
        if !unit_only {
          match label {
            Some((l, true)) => {
              // `x? : T`: the argument is `Some(e)` or `None`
              let inner = match a {
                App(Global("Option"), x, _) => x
                _ => raise NotTyped
              }
              let (h, xs) = flatten_app(args[i])
              match h {
                Global("Option::None") => ()
                Global("Option::Some") if xs.length() == 2 => {
                  let nt = match decl_ty(inner) {
                    Some(nt) => nt
                    None => raise NotTyped
                  }
                  conv.push(l + "=" + self.typed_check(env, xs[1], nt))
                }
                _ => raise NotTyped
              }
            }
            _ => {
              let code = if a is Global("StringView") {
                self.typed_check(env, args[i], NString) + "[:]"
              } else {
                match decl_ty(a) {
                  Some(nt) => self.typed_check(env, args[i], nt)
                  None => raise NotTyped
                }
              }
              conv.push(
                match label {
                  Some((l, _)) => l + "=" + code
                  None => code
                },
              )
            }
          }
        }
        ctx.push(TyOther)
        t = b
      }
      _ => raise NotTyped
    }
  }
  let (res_tm, raises) = match t {
    Raises(r, e) => (r, @tt.tm_effect(e).1 is Some(_))
    _ => (t, false)
  }
  let target = prim.unsafe_substring(start=5, end=prim.length())
  let call = match self.ffi_call(target, conv) {
    Ok(c) => c
    Err(_) => raise NotTyped
  }
  let (call, res) = if res_tm is Global("StringView") {
    (call + ".to_string()", NString)
  } else {
    match decl_ty(res_tm) {
      Some(nt) => (call, nt)
      None => raise NotTyped
    }
  }
  if raises {
    self.may_raise = true
    (
      "(try { " + call + " } catch { err => raise CRaise(foreign_error(err)) })",
      res,
    )
  } else {
    (call, res)
  }
}

///|
/// A native pattern; `names` receives the slots (in slot order).
fn Gen::typed_pat(
  self : Gen,
  p : @tt.CPat,
  ty : NTy,
  names : Array[TLocal],
  conds : Array[String],
) -> String raise NotTyped {
  match p {
    // a test on the `BigInt` (see `Gen::nat_pat`)
    CPCon(c, _) if self.nat_con(c) is Some(_) => {
      guard ty is NNat(_) else { raise NotTyped }
      let n = self.name("n")
      let (k, exact) = self.nat_pat(p, j => {
        names.push(
          match j {
            Some(0) => TVar(n, ty)
            Some(j) => TVar("(\{n} - \{j}N)", ty)
            None => TNone
          },
        )
      })
      conds.push(n + (if exact { " == " } else { " >= " }) + "\{k}N")
      var_marker + n + end_marker
    }
    CPVar(x) => {
      let n = self.name(x)
      names.push(TVar(n, ty))
      var_marker + n + end_marker
    }
    CPWild => {
      let n = self.name("w")
      names.push(TVar(n, ty))
      var_marker + n + end_marker
    }
    // a proof, which is erased
    CPCon(c, _) if @tt.is_proof_global(c) => {
      for _ in 0..<@tt.pats_slots([p]) {
        names.push(TNone)
      }
      "_"
    }
    CPCon(c, ps) => {
      let (d, targs) = match ty {
        NEnum(d, targs) => (d, targs)
        _ => raise NotTyped
      }
      let fields = match self.con_fields(c) {
        Some(f) => f
        None => raise NotTyped
      }
      let n = self.name(native_con(c))
      names.push(TVar(n, ty))
      let subs : Array[String] = []
      for j = 0; j < ps.length(); j = j + 1 {
        match fields[j] {
          Some(ft) =>
            subs.push(self.typed_pat(ps[j], subst_nty(ft, targs), names, conds))
          None =>
            // an erased field: only variables bind it (see erase.mbt)
            names.push(TNone)
        }
      }
      let args = if subs.length() == 0 {
        ""
      } else {
        "(" + subs.join(", ") + ")"
      }
      ignore(args)
      "(" + self.con_pat(d, c, subs) + as_marker + n + end_marker + ")"
    }
    CPLit(l) => {
      let n = self.name("lit")
      names.push(TVar(n, ty))
      let lp = match (l, ty) {
        (LInt(k), NInt) =>
          if k < 0 {
            "(" + k.to_string() + ")"
          } else {
            k.to_string()
          }
        (LStr(s), NString) => s.escape()
        (LChar(c), NChar) => char_lit(c)
        (LBool(b), NBool) => b.to_string()
        // (`(())` is not a MoonBit pattern)
        (LUnit, NUnit) => "_"
        _ => raise NotTyped
      }
      "(" + lp + as_marker + n + end_marker + ")"
    }
  }
}

///|
/// MoonBit does not allow `match if ...`, `while match ...`: parentheses.
fn paren_block(c : String) -> String {
  if c.has_prefix("if ") || c.has_prefix("match ") {
    "(" + c + ")"
  } else {
    c
  }
}

///|
/// A native expression used as a statement.
fn stmt(code : String, t : NTy) -> String {
  match t {
    NUnit | NAny => code
    _ => "ignore(" + code + ")"
  }
}

///|
/// Translate a term of the typed fragment.
fn Gen::typed(
  self : Gen,
  env : Array[TLocal],
  t : @tt.Tm,
) -> (String, NTy) raise NotTyped {
  self.typed_term(env, t) catch {
    NotTyped => {
      // the innermost term that fails is the culprit
      if self.diagnose && self.culprit is None {
        self.culprit = Some(self.explain(env, t))
      }
      raise NotTyped
    }
  }
}

///|
fn Gen::typed_term(
  self : Gen,
  env : Array[TLocal],
  t : @tt.Tm,
) -> (String, NTy) raise NotTyped {
  match t {
    Var(ix) =>
      match env[env.length() - 1 - ix] {
        TVar(n, ty) | TMut(n, ty) => (n, ty)
        _ => raise NotTyped
      }
    Lit(LInt(k)) =>
      (if k < 0 { "(" + k.to_string() + ")" } else { k.to_string() }, NInt)
    ArrayLit(es) if es.length() > 0 => {
      let (c0, t0) = self.typed(env, es[0])
      let cs = [c0, ..es[1:].to_owned().map(x => self.typed_check(env, x, t0))]
      ("[" + cs.join(", ") + "]", NForeign("Array", [t0]))
    }
    Lit(LDouble(d)) => (double_lit(d), NDouble)
    Lit(LInt64(n)) => ("(" + n.to_string() + "L)", NInt64)
    Lit(LUInt(n)) => (n.to_string() + "U", NUInt)
    Lit(LUInt64(n)) => (n.to_string() + "UL", NUInt64)
    Lit(LByte(b)) => (byte_lit(b), NByte)
    Lit(LFloat(f)) => ("(" + double_lit(f.to_double()) + " : Float)", NFloat)
    Lit(LStr(s)) => (s.escape(), NString)
    Lit(LChar(c)) => (char_lit(c), NChar)
    Lit(LBool(b)) => (b.to_string(), NBool)
    Lit(LUnit) => ("()", NUnit)
    Global(_) => self.typed_app(env, t)
    App(_, _, _) => self.typed_app(env, t)
    // a proof is not computed
    Let(_, _, PropU, b) => self.typed(tpush(env, TNone), b)
    Let(x, ty, v, b) => {
      // a lambda (or a top-level function as a value) gets its parameter
      // types from the type of the `let`
      let (cv, tv) = if v is (Lam(_, Expl, _, _) | ArrayLit(_)) ||
        is_global_fn(v) {
        let nt = self.type_arg(env, ty)
        (self.typed_check(env, v, nt), nt)
      } else {
        self.typed(env, v)
      }
      let n = self.name(x)
      let (cb, tb) = self.typed(tpush(env, TVar(n, tv)), b)
      (
        "{\nlet " + n + " : " + self.mbt_ty(tv) + " = " + cv + "\n" + cb + "\n}",
        tb,
      )
    }
    LetMut(x, _, v, b) => {
      let (cv, tv) = self.typed(env, v)
      let n = self.name(x)
      let (cb, tb) = self.typed(tpush(env, TMut(n, tv)), b)
      (
        "{\nlet mut " +
        n +
        " : " +
        self.mbt_ty(tv) +
        " = " +
        cv +
        "\n" +
        cb +
        "\n}",
        tb,
      )
    }
    Assign(ix, v) =>
      match env[env.length() - 1 - ix] {
        TMut(n, ty) => {
          let cv = self.typed_check(env, v, ty)
          ("{\n" + n + " = " + cv + "\n}", NUnit)
        }
        _ => raise NotTyped
      }
    // `try { e } catch { C(x, _) => ...; _ => ... }`: errors are
    // `CRaise(v)`; a clause tests the constructor of the error and binds
    // its fields (from the `Value`)
    Try(b, cls) => {
      let outer = self.may_raise
      self.may_raise = false
      let (cb, tb) = self.typed(env, b)
      if !self.may_raise {
        // nothing to catch
        self.may_raise = outer
        return (cb, tb)
      }
      // (errors not caught are raised again)
      self.may_raise = true
      let err = self.name("err")
      let mut ty = tb
      let arms : Array[String] = []
      for cl in cls {
        let lets = StringBuilder()
        let (cond, env2) = match cl.pats {
          [CPWild | CPVar(_)] => ("true", tpush(env, TNone))
          [CPCon(c, ps)] if ps.iter().all(p => p is (CPWild | CPVar(_))) => {
            let fields = match self.con_fields(c) {
              Some(f) => f
              None => raise NotTyped
            }
            let mut env2 = tpush(env, TNone)
            // the index of the field among the fields of the `Value`
            let mut k = 0
            for j = 0; j < ps.length(); j = j + 1 {
              let erased = self.er.con_erased(c, j)
              match (ps[j], fields[j]) {
                (CPVar(x), Some(ft)) if !erased => {
                  let n = self.name(x)
                  lets.write_string(
                    "let " +
                    n +
                    " = " +
                    self.of_value(
                      ft,
                      "con_fields(" + err + ")[" + k.to_string() + "]",
                      None,
                    ) +
                    "\n",
                  )
                  env2 = tpush(env2, TVar(n, ft))
                }
                _ => env2 = tpush(env2, TNone)
              }
              if !erased {
                k = k + 1
              }
            }
            ("con_name(" + err + ") == Some(" + c.escape() + ")", env2)
          }
          _ => raise NotTyped
        }
        let cond = match cl.cond {
          Some(g) => {
            let (cg, tg) = self.typed(env2, g)
            ignore(unify_t(tg, NBool))
            cond + " && {\n" + lets.to_string() + cg + "\n}"
          }
          None => cond
        }
        let (code, t) = self.typed(env2, cl.body)
        ty = unify_t(ty, t)
        arms.push("if " + cond + " {\n" + lets.to_string() + code + "\n}")
      }
      let handler = if arms.length() == 0 {
        "raise CRaise(" + err + ")"
      } else {
        arms.join(" else ") + " else {\nraise CRaise(" + err + ")\n}"
      }
      (
        "(try {\n" +
        cb +
        "\n} catch {\nCRaise(" +
        err +
        ") => " +
        handler +
        "\ne => raise e\n})",
        ty,
      )
    }
    Match(ss, cls) =>
      match if_parts(ss, cls) {
        Some((c, a, b)) => {
          let (cc, tc) = self.typed(env, c)
          ignore(unify_t(tc, NBool))
          // MoonBit does not allow `if if ...` or `if match ...`
          let cc = if cc.has_prefix("if ") || cc.has_prefix("match ") {
            "(" + cc + ")"
          } else {
            cc
          }
          let env2 = tpush(env, TNone)
          let (ca, ta) = self.typed(env2, a)
          let (cb, tb) = self.typed(env2, b)
          (
            "if " + cc + " {\n" + ca + "\n} else {\n" + cb + "\n}",
            unify_t(ta, tb),
          )
        }
        None => {
          let scr : Array[(String, NTy)] = []
          for s in ss {
            scr.push(self.typed(env, s))
          }
          let buf = StringBuilder()
          let subject = if scr.length() == 1 {
            paren_block(scr[0].0)
          } else {
            "(" + scr.map(x => x.0).join(", ") + ")"
          }
          buf.write_string("match " + subject + " {\n")
          let mut ty = NAny
          for cl in cls {
            let names : Array[TLocal] = []
            let conds : Array[String] = []
            let ps : Array[String] = []
            for k = 0; k < cl.pats.length(); k = k + 1 {
              ps.push(self.typed_pat(cl.pats[k], scr[k].1, names, conds))
            }
            let mut env2 = env
            for nm in names {
              env2 = tpush(env2, nm)
            }
            let (cb, tb) = self.typed(env2, cl.body)
            ty = unify_t(ty, tb)
            match cl.cond {
              Some(g) => {
                let (cg, tg) = self.typed(env2, g)
                ignore(unify_t(tg, NBool))
                conds.push("(" + cg + ")")
              }
              None => ()
            }
            let when = if conds.is_empty() {
              ""
            } else {
              " if " + conds.join(" && ")
            }
            let lhs = if ps.length() == 1 {
              ps[0]
            } else {
              "(" + ps.join(", ") + ")"
            }
            buf.write_string(
              resolve_bindings(lhs, cb + when) + when + " => " + cb + "\n",
            )
          }
          buf.write_string("_ => rt_stop(\"no match\")\n}")
          (buf.to_string(), ty)
        }
      }
    While(c, b, step) => {
      let (cc, tc) = self.typed(env, c)
      ignore(unify_t(tc, NBool))
      let cc = paren_block(cc)
      let (cs, ts) = self.typed(env, step)
      // `continue` must still run the step
      let saved = self.cur_step
      self.cur_step = if step is Lit(LUnit) { None } else { Some(stmt(cs, ts)) }
      let body = Ok(self.typed(env, b)) catch { e => Err(e) }
      self.cur_step = saved
      let (cb, tb) = match body {
        Ok(x) => x
        Err(e) => raise e
      }
      (
        "while " + cc + " {\n" + stmt(cb, tb) + "\n" + stmt(cs, ts) + "\n}",
        NUnit,
      )
    }
    Break => ("break", NAny)
    Continue =>
      match self.cur_step {
        Some(s) => ("{\n" + s + "\ncontinue\n}", NAny)
        None => ("continue", NAny)
      }
    Return(v) => {
      let (cv, tv) = self.typed(env, v)
      match self.cur_result {
        Some(r) => ignore(unify_t(r, tv))
        None => raise NotTyped
      }
      // (not an expression without the braces: `let x = return y`)
      ("{\nreturn " + cv + "\n}", NAny)
    }
    // errors are `Value`s (`CRaise(v)`), as in uniform code
    Raise(v) => {
      let (cv, tv) = self.typed(env, v)
      if !self.convertible(tv, false) {
        raise NotTyped
      }
      self.may_raise = true
      ("raise CRaise(" + self.to_value(tv, cv, None) + ")", NAny)
    }
    Seq(a, b) => {
      let (ca, ta) = self.typed(env, a)
      let (cb, tb) = self.typed(env, b)
      ("{\n" + stmt(ca, ta) + "\n" + cb + "\n}", tb)
    }
    Defer(a, b) => {
      // the errors of the deferred code are dropped
      let outer = self.may_raise
      self.may_raise = false
      let (ca, ta) = self.typed(env, a)
      let deferred = if self.may_raise {
        "defer (try { " + stmt(ca, ta) + " } catch { _ => () })"
      } else {
        "defer " + paren_block(stmt(ca, ta))
      }
      self.may_raise = outer
      let (cb, tb) = self.typed(env, b)
      ("{\n" + deferred + "\n" + cb + "\n}", tb)
    }
    _ => raise NotTyped
  }
}

///|
/// The native translation of a function, if it is in the typed fragment.
fn Gen::typed_fn(
  self : Gen,
  name : String,
  async_version~ : Bool = false,
) -> String? {
  let sig = match self.native_sig(name) {
    Some(s) => s
    None => return None
  }
  let body = match body_of(name) {
    Some(b) => b
    _ => return None
  }
  let mut env : Array[TLocal] = []
  let params : Array[String] = []
  let mut b = body
  for i = 0; i < sig.params.length(); i = i + 1 {
    match b {
      Lam(x, _, _, rest) => {
        match (sig.params[i], sig.tparams[i]) {
          (Some(nt), _) => {
            let p = self.name(x)
            params.push(p + " : " + self.mbt_ty(nt))
            env = tpush(env, TVar(p, nt))
          }
          (None, Some(k)) => env = tpush(env, TType(NVar(k)))
          (None, None) => env = tpush(env, TNone)
        }
        b = rest
      }
      _ => return None
    }
  }
  self.cur_fn = name
  self.cur_result = Some(sig.result)
  self.cur_bounds = sig.bounds
  self.may_raise = false
  // checked against the result type (a lambda or `[]` needs it)
  let res = Ok((self.typed_check(env, b, sig.result), sig.result)) catch {
    err => Err(err)
  }
  self.cur_result = None
  self.cur_bounds = []
  // decided by the analysis (`compute_typed`, dry): when emitting, other
  // code made on the way (enums, conversions) would count too
  let raises = if self.dry { self.may_raise } else { self.fn_raises(name) }
  if self.dry && !async_version && !@tt.is_async_global(name) {
    self.raising.set(name, raises)
  }
  match res {
    Ok((code, ty)) =>
      match unify_nty(ty, sig.result) {
        Some(_) => {
          let id = self.gid(name)
          let gen = if sig.ntvars == 0 {
            ""
          } else {
            "[" + self.tvars_with_bounds(sig.ntvars, sig.bounds) + "]"
          }
          Some(
            (if @tt.is_async_global(name) || async_version {
              "async fn"
            } else {
              "fn"
            }) +
            gen +
            " " +
            id +
            (if async_version { "_ta(" } else { "_t(" }) +
            params.join(", ") +
            ") -> " +
            self.mbt_result(sig.result) +
            (if raises || async_version || @tt.is_async_global(name) {
              " raise {\n"
            } else {
              " {\n"
            }) +
            code +
            "\n}\n",
          )
        }
        None => None
      }
    Err(_) => None
  }
}

///|
/// The definitions of a typed function: its native version, the uniform
/// wrapper (type parameters instantiated to `Value`) and its value.
fn Gen::typed_def(self : Gen, name : String) -> String {
  let code = self.typed_fn(name).unwrap()
  let sig = self.native_sig(name).unwrap()
  let id = self.gid(name)
  let n = sig.params.length()
  let params : Array[String] = []
  let conv : Array[String] = []
  let pass : Array[String] = []
  for i = 0; i < n; i = i + 1 {
    match sig.params[i] {
      Some(nt) => {
        let p = "a" + i.to_string()
        params.push(p + " : Value")
        conv.push(self.of_value(nt, p, None))
        pass.push(p)
      }
      None => ()
    }
  }
  let call = self.to_value(sig.result, id + "_t(" + conv.join(", ") + ")", None)
  "\n/// " +
  name +
  "\n" +
  code +
  "\nfn " +
  id +
  "(" +
  params.join(", ") +
  ") -> Value raise {\n  " +
  call +
  "\n}\n\nfn " +
  id +
  "_v() -> Value {\n  " +
  curried(n, id + "(" + pass.join(", ") + ")") +
  "\n}\n"
}

///|
/// Decide which functions get a native translation: start with all
/// functions with a native signature and remove those whose body is not in
/// the fragment, until nothing changes (callers depend on callees).
fn Gen::compute_typed(self : Gen) -> Unit {
  for name, g in @tt.globals {
    if self.native_sig(name) is Some(_) {
      self.typed_set.push(name)
    } else if is_native_const_candidate(name, g) &&
      self.native_ty_in([], g.ty) is Some(_) {
      // a global `let` of a native type (assumed native, as functions are)
      self.native_consts.push(name)
    }
  }
  for tr in @tt.mbt_types.keys() {
    if is_mbt_trait(tr) {
      for i in @tt.instances_of(tr) {
        match self.impl_info(i) {
          // MoonBit has the impls of imports and of its own `derive`s
          Some(_) if @tt.external_instances.contains(i) => ()
          Some((_, _, self_t, _)) if impl_allowed(tr, self_t) =>
            self.mbt_impls.push(i)
          _ => ()
        }
      }
    }
  }
  // assumed not to raise, until found to (as typed functions are assumed
  // native)
  for n in self.typed_set {
    self.raising.set(n, false)
  }
  for c in self.native_consts {
    self.raising.set(c, false)
  }
  let mut changed = true
  while changed {
    changed = false
    let keep : Array[String] = []
    for n in self.typed_set {
      let before = self.raising.get(n)
      if self.typed_fn(n) is Some(_) {
        keep.push(n)
        if self.raising.get(n) != before {
          changed = true
        }
      } else {
        self.raising.remove(n)
        changed = true
      }
    }
    self.typed_set.clear()
    for n in keep {
      self.typed_set.push(n)
    }
    // instances whose methods are not in the fragment are not MoonBit impls
    let keep_impls : Array[String] = []
    for i in self.mbt_impls {
      if self.impl_code(i) is Some(_) {
        keep_impls.push(i)
      } else {
        changed = true
      }
    }
    self.mbt_impls.clear()
    for i in keep_impls {
      self.mbt_impls.push(i)
    }
    // native constants: their definitions are native, and those that cannot
    // be converted (arrays: both representations must see the same one) are
    // used by native code only
    let keep_consts : Array[String] = []
    for c in self.native_consts {
      let before = self.raising.get(c)
      match self.typed_const(c) {
        Some((_, nt)) if self.convertible(nt, false) ||
          !self.used_by_uniform_code(c) => {
          keep_consts.push(c)
          if self.raising.get(c) != before {
            changed = true
          }
        }
        _ => {
          self.raising.remove(c)
          changed = true
        }
      }
    }
    self.native_consts.clear()
    for c in keep_consts {
      self.native_consts.push(c)
    }
  }
}

///|
fn is_native_const_candidate(name : String, g : @tt.GEntry) -> Bool {
  name != "main" &&
  func_arity(name) is None &&
  !@tt.is_async_global(name) &&
  !@tt.is_proof_global(name) &&
  g.kind is GFunc(Some(_), _, _)
}

///|
/// Is the constant `c` used by code that stays in the uniform
/// representation?
fn Gen::used_by_uniform_code(self : Gen, c : String) -> Bool {
  let names : Map[String, Bool] = Map([])
  names.set(c, true)
  for name, g in @tt.globals {
    guard g.kind is GFunc(Some(_), _, _) &&
      name != c &&
      body_of(name) is Some(body) else {
      continue
    }
    let uniform = if self.typed_set.contains(name) {
      // with bounds, the uniform version is translated too
      !(self.native_sig(name) is Some(sig) && self.wrappable(sig))
    } else if self.native_consts.contains(name) {
      false
    } else if func_arity(name) is None && self.typed_const_any(name) {
      // a constant (or `main`) whose definition is native
      false
    } else {
      true
    }
    if uniform && @tt.tm_mentions_any(body, names) {
      return true
    }
  }
  false
}

///|
/// Is the definition of the constant `n` (of any type) in the native
/// fragment?
fn Gen::typed_const_any(self : Gen, n : String) -> Bool {
  self.typed_const(n) is Some(_)
}

///|
/// A function type of one `Unit` parameter is a MoonBit function without
/// parameters (MoonBit++ `() -> T` is `(Unit) -> T`).
fn unit_only(ps : Array[NTy]) -> Bool {
  ps is [NUnit]
}

///|
/// The parameter types of a native function type.
fn Gen::mbt_params(self : Gen, ps : Array[NTy]) -> String {
  if unit_only(ps) {
    ""
  } else {
    ps.map(p => self.mbt_ty(p)).join(", ")
  }
}

///|
/// Does the type `t` have a function whose effects end with a variable?
fn type_has_row_var(t : @tt.Tm) -> Bool {
  match t {
    Raises(a, e) => row_has_var(e) || type_has_row_var(a)
    Pi(_, _, _, a, b) => type_has_row_var(a) || type_has_row_var(b)
    App(f, a, _) => type_has_row_var(f) || type_has_row_var(a)
    _ => false
  }
}

///|
/// Do the effects `e` of a codomain end with an effect variable?
fn row_has_var(e : @tt.Tm) -> Bool {
  match e {
    App(App(Global("%Effs"), row, _), _, _) => {
      let mut r = row
      while r is App(App(Global("%Row"), _, _), rest, _) {
        r = rest
      }
      flatten_app(r).0 is Var(_)
    }
    _ => false
  }
}

///|
/// Does `t` mention the global `g`?
fn tm_mentions(t : @tt.Tm, g : String) -> Bool {
  match t {
    Global(n) => n == g
    App(f, a, _) => tm_mentions(f, g) || tm_mentions(a, g)
    _ => false
  }
}

///|
/// Is this call of `n` (type `ty`) one where its effect variable is async
/// (given an async callback, or in an async version passing its own)?
fn Gen::async_instance(
  self : Gen,
  n : String,
  ty : @tt.Tm,
  args : Array[@tt.Tm],
) -> Bool {
  let mut t = ty
  for i = 0; i < args.length(); i = i + 1 {
    match t {
      Pi(_, Impl, _, U(_), b) => {
        if @tt.only_in_rows(b) {
          if tm_mentions(args[i], "%AsyncE") {
            return true
          }
          if self.async_vars && flatten_app(args[i]).0 is Var(_) {
            return true
          }
        }
        t = b
      }
      Pi(_, _, _, _, b) => t = b
      _ => return false
    }
  }
  ignore(n)
  false
}

///|
/// Make the async version `f_ta` of the effect polymorphic function `n`:
/// its function parameters with effect variables are async functions.
fn Gen::ensure_async(self : Gen, n : String) -> Bool {
  if self.async_fns.contains(n) || self.async_busy.contains(n) {
    return true
  }
  self.async_busy.push(n)
  let saved = self.async_vars
  self.async_vars = true
  let code = self.typed_fn(n, async_version=true)
  self.async_vars = saved
  self.async_busy.retain(x => x != n)
  match code {
    Some(c) => {
      if !self.dry {
        self.async_fns.set(n, c)
      }
      true
    }
    None => false
  }
}

///|
/// A primitive on arrays: `args` are the type of the elements, then the
/// arguments.
fn Gen::typed_array(
  self : Gen,
  env : Array[TLocal],
  p : String,
  args : Array[@tt.Tm],
) -> (String, NTy) raise NotTyped {
  // the type of the elements: from the array argument when there is one
  let elem = if args.length() > 1 && p != "%array_make" && p != "%array_new" {
    match self.typed(env, args[1]).1 {
      NForeign("Array", [e]) => e
      _ => raise NotTyped
    }
  } else {
    self.type_arg(env, args[0])
  }
  if elem is NAny {
    raise NotTyped
  }
  let at = NForeign("Array", [elem])
  let arr = () => self.typed_check(env, args[1], at)
  match (p, args.length()) {
    ("%array_make", 3) => {
      let cs = self.typed_args(env, [args[1], args[2]], [NInt, elem])
      ("Array::make(" + cs[0] + ", " + cs[1] + ")", at)
    }
    ("%array_new", _) => ("(Array::new() : " + self.mbt_ty(at) + ")", at)
    ("%array_length", 2) => (arr() + ".length()", NInt)
    // out of bounds, the program stops with the error of the uniform code,
    // without raising (no error propagation at each access)
    ("%array_get", 3) => {
      let i = self.typed_check(env, args[2], NInt)
      ("rt_index(" + arr() + ", " + i + ")", elem)
    }
    ("%array_set", 4) => {
      let i = self.typed_check(env, args[2], NInt)
      let x = self.typed_check(env, args[3], elem)
      ("rt_index_set(" + arr() + ", " + i + ", " + x + ")", NUnit)
    }
    ("%array_push", 3) => {
      let x = self.typed_check(env, args[2], elem)
      (arr() + ".push(" + x + ")", NUnit)
    }
    _ => raise NotTyped
  }
}

///|
/// A top-level function, possibly given its implicit arguments only.
fn is_global_fn(t : @tt.Tm) -> Bool {
  let mut h = t
  while h is App(f, _, Impl | Inst) {
    h = f
  }
  match h {
    Global(n) =>
      match @tt.globals.get(n) {
        Some({ kind: GFunc(_, _, _), .. }) => method_of(n) is None
        _ => false
      }
    _ => false
  }
}

///|
/// The result type of a function type: in parentheses when it is itself a
/// function type.
fn Gen::mbt_result(self : Gen, r : NTy) -> String {
  match r {
    NFun(_, _) | NAsyncFun(_, _) => "(" + self.mbt_ty(r) + ")"
    _ => self.mbt_ty(r)
  }
}

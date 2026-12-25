// ---------------------------------------------------------------------------
// Declarations

///|
/// After `fn`: `[impl] name(params) -> ret raise E { body }`.
fn Parser::fn_rest(
  self : Parser,
  pos : Pos,
  is_lemma : Bool,
  is_async~ : Bool = false,
) -> FnDecl raise ParseError {
  let mut impl_bs = self.impl_binders()
  let mut name = self.ident()
  while self.accept("::") {
    name = name + "::" + self.ident()
  }
  let levels = self.level_params()
  if is_lemma && self.at("[") {
    impl_bs = impl_bs + self.impl_binders()
  }
  let params = if self.at("(") { Some(self.params(false)) } else { None }
  let ret = if self.accept("->") { Some(self.expr()) } else { None }
  let raises = self.effect_opt(is_async)
  let body = if self.accept("=") {
    match self.peek().tok {
      TStr([SPStr(s)]) => {
        ignore(self.advance())
        BodyExtern(s)
      }
      _ => BodyExpr(self.expr())
    }
  } else {
    BodyExpr(self.block())
  }
  self.levels = levels
  { pos, name, impl_params: impl_bs, params, ret, raises, body, is_lemma, }
}

///|
fn Parser::con_decls(self : Parser) -> Array[ConDecl] raise ParseError {
  self.expect("{")
  let cs : Array[ConDecl] = []
  while !self.at("}") {
    if self.accept(";") {
      continue
    }
    let pos = self.pos()
    let name = self.ident()
    let impl_bs = self.impl_binders()
    let params = if self.is_same_line("(") { self.params(false) } else { [] }
    let ret = if self.accept(":") { Some(self.expr()) } else { None }
    cs.push({ pos, name, impl_params: impl_bs, params, ret, })
    if !self.at("}") {
      self.end_stmt()
    }
  }
  self.expect("}")
  cs
}

///|
fn Decl::without_pub(self : Decl) -> Decl {
  match self {
    DPub(d) | DDerive(_, d) | DLimit(_, _, d) | DUnfoldAttr(_, _, d) =>
      d.without_pub()
    d => d
  }
}

///|
/// `derive(A, B)` after a type declaration.
fn Parser::derives(self : Parser) -> Array[(Pos, String)] raise ParseError {
  let out : Array[(Pos, String)] = []
  if self.is_same_line("derive") {
    ignore(self.advance())
    self.expect("(")
    while !self.at(")") && self.peek().tok != TEOF {
      let p = self.pos()
      out.push((p, self.ident()))
      if !self.accept(",") {
        break
      }
    }
    self.expect(")")
  }
  out
}

///|
fn with_derives(d : Decl, ds : Array[(Pos, String)]) -> Decl {
  if ds.length() == 0 {
    d
  } else {
    DDerive(ds, d)
  }
}

///|
fn Parser::decl(self : Parser) -> Decl raise ParseError {
  let pos = self.pos()
  if self.accept("#") {
    let attr = self.ident()
    // `#timelimit(60)` or `#timelimit(none)`
    if attr == "timelimit" {
      self.expect("(")
      let lpos = self.pos()
      let limit = match self.advance().tok {
        TInt(n) if n > 0 => Some(n)
        TIdent("none") => None
        _ =>
          raise ParseError(
            lpos, "a time limit is a positive number of seconds or `none`",
          )
      }
      self.expect(")")
      return DLimit(pos, limit, self.decl())
    }
    // `#partial`
    if attr == "partial" {
      let d = self.decl()
      if !(d.inner() is (DFn(_) | DDef(_, _, _, _, _) | DImpl(_))) {
        raise ParseError(pos, "#partial applies to functions and impls")
      }
      return DUnfoldAttr(pos, Partial, d)
    }
    // `#opaque`, `#opaque(sealed)`, `#unfold(f, g)`
    if attr == "opaque" || attr == "unfold" {
      let a : UnfoldAttr = if attr == "opaque" {
        if self.is_same_line("(") {
          ignore(self.advance())
          if self.ident() != "sealed" {
            raise ParseError(pos, "expected #opaque or #opaque(sealed)")
          }
          self.expect(")")
          Sealed
        } else {
          Opaque
        }
      } else {
        self.expect("(")
        let names = self.unfold_names()
        self.expect(")")
        Unfolds(names)
      }
      let d = self.decl()
      if !(d.inner() is (DFn(_) | DDef(_, _, _, _, _))) {
        raise ParseError(pos, "#" + attr + " applies to functions and lemmas")
      }
      return DUnfoldAttr(pos, a, d)
    }
    if attr == "extension" {
      raise ParseError(
        pos, "#extension(..) must come before the declarations of the file",
      )
    }
    // `#mbt` or `#mbt("name")`
    if attr != "mbt" {
      self.fail(
        "unknown attribute (only #mbt, #timelimit, #opaque, #unfold and #partial are supported)",
      )
    }
    let name = if self.is_same_line("(") {
      ignore(self.advance())
      let n = match self.advance().tok {
        TStr([SPStr(s)]) => s
        _ => self.fail("expected the MoonBit name as a string")
      }
      self.expect(")")
      Some(n)
    } else {
      None
    }
    let d = self.decl()
    match d.without_pub() {
      DEnum({ is_error: false, .. })
      | DStruct(_)
      | DTrait(_)
      | DFn({ is_lemma: false, .. }) => ()
      _ =>
        raise ParseError(
          pos, "#mbt applies to enums, structs, traits and functions",
        )
    }
    return DMbt(pos, name, false, d)
  }
  if self.at("pub") {
    self.skip_visibility()
    return DPub(self.decl_body())
  }
  self.skip_visibility()
  self.decl_body()
}

///|
/// A declaration after its attributes and visibility.
fn Parser::decl_body(self : Parser) -> Decl raise ParseError {
  let pos = self.pos()
  self.levels = None
  let d = self.decl_without_levels()
  match self.levels {
    Some(ls) => {
      self.levels = None
      DUnfoldAttr(pos, Levels(ls), d)
    }
    None => d
  }
}

///|
/// A declaration, whose universe levels are left in `self.levels`.
fn Parser::decl_without_levels(self : Parser) -> Decl raise ParseError {
  let pos = self.pos()
  if self.accept("fn") {
    return DFn(self.fn_rest(pos, false))
  }
  // `effect Name[T] { … }` (`effect` is not a keyword)
  if self.peek().tok == TIdent("effect") && self.peek_at(1).tok is TIdent(_) {
    ignore(self.advance())
    return DEffect(self.effect_rest(pos))
  }
  if self.at("async") && self.at_k(1, "fn") {
    ignore(self.advance())
    ignore(self.advance())
    return DFn(self.fn_rest(pos, false, is_async=true))
  }
  if self.accept("lemma") {
    // `lemma name[T](x : A) -> P { ... }` or `lemma name[T] : P = e`
    let impl_bs = self.impl_binders()
    let name = self.ident()
    let levels = self.level_params()
    let impl_bs = impl_bs + self.impl_binders()
    if self.accept(":") {
      let ty = self.expr()
      self.expect("=")
      let body = self.expr()
      self.levels = levels
      return DDef(pos, name, impl_bs, Some(ty), body)
    }
    let params = if self.at("(") { Some(self.params(false)) } else { None }
    let ret = if self.accept("->") { Some(self.expr()) } else { None }
    let body = if self.accept("=") { self.expr() } else { self.block() }
    self.levels = levels
    return DFn({
      pos,
      name,
      impl_params: impl_bs,
      params,
      ret,
      raises: None,
      body: BodyExpr(body),
      is_lemma: true,
    })
  }
  if self.accept("let") || self.accept_ident("const") {
    let name = self.ident()
    let levels = self.level_params()
    let ty = if self.accept(":") { Some(self.expr()) } else { None }
    self.expect("=")
    let body = self.expr()
    self.levels = levels
    return DDef(pos, name, [], ty, body)
  }
  // `typealias T = U`, `typealias U as T`
  if self.accept_ident("typealias") {
    let first = self.expr()
    if self.accept("as") {
      let name = self.ident()
      return DDef(pos, name, [], Some(EType(pos)), first)
    }
    let (name, bs) = match first {
      EVar(_, n) => (n, [])
      EApp(_, EVar(_, n), Some(ps), None) => (n, exprs_to_impl_binders(ps))
      _ => self.fail("expected the name of the alias")
    }
    self.expect("=")
    return DDef(pos, name, bs, Some(EType(pos)), self.expr())
  }
  // `type T U`: a tuple struct with one field
  if self.peek().tok == TIdent("type") && self.peek_at(1).tok is TIdent(_) {
    ignore(self.advance())
    let name = self.ident()
    let impl_bs = self.impl_binders()
    let ty = self.expr()
    let ds = self.derives()
    return with_derives(
      DStruct({
        pos,
        name,
        impl_params: impl_bs,
        params: None,
        fields: [(pos, "0", ty)],
      }),
      ds,
    )
  }
  // `test "name" { .. }`: a function run by `moonpp test`
  if self.peek().tok == TIdent("test") {
    ignore(self.advance())
    let display = match self.peek().tok {
      TStr([SPStr(s)]) => {
        ignore(self.advance())
        s
      }
      _ => ""
    }
    test_counter.val = test_counter.val + 1
    let name = "__test_" + test_counter.val.to_string()
    test_names.set(name, display)
    return DFn({
      pos,
      name,
      impl_params: [],
      params: None,
      ret: Some(EVar(pos, "Unit")),
      raises: Some(EVar(pos, "Error")),
      body: BodyExpr(self.block()),
      is_lemma: false,
    })
  }
  if self.accept("enum") {
    let name = self.ident()
    let levels = self.level_params()
    let impl_bs = self.impl_binders()
    let params = if self.at("(") { Some(self.params(false)) } else { None }
    let sig = if self.accept(":") { Some(self.expr()) } else { None }
    let cons = self.con_decls()
    let ds = self.derives()
    self.levels = levels
    return with_derives(
      DEnum({
        pos,
        name,
        impl_params: impl_bs,
        params,
        sig,
        cons,
        is_error: false,
      }),
      ds,
    )
  }
  if self.accept("suberror") {
    let name = self.ident()
    let cons = if self.at("{") {
      self.con_decls()
    } else if self.at_stmt_end() || self.is_same_line("derive") {
      [{ pos, name, impl_params: [], params: [], ret: None, }]
    } else {
      let ty = self.expr()
      [
        {
          pos,
          name,
          impl_params: [],
          params: [{ pos, name: "_", ty: Some(ty), kind: Positional, }],
          ret: None,
        },
      ]
    }
    self.skip_derive()
    return DEnum({
      pos,
      name,
      impl_params: [],
      params: None,
      sig: None,
      cons,
      is_error: true,
    })
  }
  if self.accept("struct") {
    let name = self.ident()
    let levels = self.level_params()
    let impl_bs = self.impl_binders()
    let params = if self.at("(") { Some(self.params(false)) } else { None }
    // `struct P(Int, Int)`: a tuple struct, with the fields `0`, `1`, ...
    if !self.at("{") {
      let fields : Array[(Pos, String, Expr)] = []
      let ps = params.unwrap_or([])
      for k = 0; k < ps.length(); k = k + 1 {
        let ty = match ps[k].ty {
          Some(t) => t
          None => EVar(ps[k].pos, ps[k].name)
        }
        fields.push((ps[k].pos, k.to_string(), ty))
      }
      let ds = self.derives()
      self.levels = levels
      return with_derives(
        DStruct({ pos, name, impl_params: impl_bs, params: None, fields, }),
        ds,
      )
    }
    self.expect("{")
    let fields : Array[(Pos, String, Expr)] = []
    while !self.at("}") {
      if self.accept(";") {
        continue
      }
      // `mut x : T`: the type is marked `%Mut[T]`
      let is_mut = self.accept("mut")
      let fpos = self.pos()
      let f = self.ident()
      self.expect(":")
      let ty = self.expr()
      fields.push(
        (
          fpos,
          f,
          if is_mut {
            EApp(fpos, EVar(fpos, "%Mut"), Some([ty]), None)
          } else {
            ty
          },
        ),
      )
      if !self.at("}") {
        self.end_stmt()
      }
    }
    self.expect("}")
    let ds = self.derives()
    self.levels = levels
    return with_derives(
      DStruct({ pos, name, impl_params: impl_bs, params, fields, }),
      ds,
    )
  }
  if self.accept("trait") {
    let name = self.ident()
    let levels = self.level_params()
    let self_kind = if self.accept("(") {
      let s = self.ident()
      if s != "Self" {
        self.fail("expected 'Self'")
      }
      self.expect(":")
      let k = self.expr()
      self.expect(")")
      Some(k)
    } else {
      None
    }
    let supers : Array[String] = []
    if self.accept(":") {
      supers.push(self.qual_ident())
      while self.accept("+") {
        supers.push(self.qual_ident())
      }
    }
    self.expect("{")
    let methods : Array[TraitMethod] = []
    while !self.at("}") {
      if self.accept(";") {
        continue
      }
      let mpos = self.pos()
      ignore(self.accept("fn"))
      let impl_bs = self.impl_binders()
      let m = self.ident()
      let ps = self.params(false)
      self.expect("->")
      let ret = self.expr()
      let raises = self.effect_opt(false)
      if self.accept("=") {
        self.expect("_")
      }
      methods.push({
        pos: mpos,
        name: m,
        impl_params: impl_bs,
        params: ps,
        ret,
        raises,
      })
      if !self.at("}") {
        self.end_stmt()
      }
    }
    self.expect("}")
    self.levels = levels
    return DTrait({ pos, name, self_kind, supers, methods, })
  }
  if self.accept("impl") {
    let impl_bs = self.impl_binders()
    let tr = self.qual_ident()
    // `impl Tr with m(..) { }`: the default of a method (for `%Default`)
    let ty = if self.at("with") {
      EVar(pos, "%Default")
    } else {
      self.expect("for")
      self.expr()
    }
    // `impl Tr for T`: all methods are the defaults
    if !self.at("with") {
      return DImpl({
        pos,
        impl_params: impl_bs,
        trait_name: tr,
        for_ty: ty,
        meth: "",
        params: [],
        body: EVar(pos, "_"),
      })
    }
    self.expect("with")
    let m = self.ident()
    let ps = self.params(true)
    if self.accept("->") {
      ignore(self.pipe())
    }
    ignore(self.raises_opt())
    let body = self.block()
    return DImpl({
      pos,
      impl_params: impl_bs,
      trait_name: tr,
      for_ty: ty,
      meth: m,
      params: ps,
      body,
    })
  }
  self.fail("expected a declaration")
}

///|
/// The language extensions that `#extension(name)` at the start of a file
/// switches on.
fn Parser::extensions(
  self : Parser,
) -> Array[(Pos, String, Bool)] raise ParseError {
  let out : Array[(Pos, String, Bool)] = []
  while true {
    if self.accept(";") {
      continue
    }
    if !(self.at("#") && self.peek_at(1).tok is TIdent("extension")) {
      break
    }
    ignore(self.advance())
    ignore(self.advance())
    self.expect("(")
    while !self.at(")") {
      out.push(self.extension())
      if !self.accept(",") {
        break
      }
    }
    self.expect(")")
  }
  out
}

///|
/// `name`, `name(on)` or `name(off)`.
fn Parser::extension(self : Parser) -> (Pos, String, Bool) raise ParseError {
  let pos = self.pos()
  // (a keyword may be part of a name: `type-in-type`)
  let word = () => {
    match self.advance().tok {
      TIdent(x) | TSym(x) if x.iter().all(is_ident_char) => x
      _ => raise ParseError(pos, "expected the name of an extension")
    }
  }
  let mut name = word()
  while self.accept("-") {
    name = name + "-" + word()
  }
  if !self.accept("(") {
    return (pos, name, true)
  }
  let vpos = self.pos()
  let on = match self.advance().tok {
    TIdent("on") => true
    TIdent("off") => false
    _ => raise ParseError(vpos, "expected `on` or `off`")
  }
  self.expect(")")
  (pos, name, on)
}

///|
/// The extension switch `text` (`"cubical"`, `"termination(off)"`) of the
/// configuration of a package.
pub fn parse_extension(text : String) -> (Pos, String, Bool) raise ParseError {
  let p = { toks: tokenize(text), i: 0, levels: None, }
  let x = p.extension()
  if p.peek().tok != TEOF {
    p.fail("expected the name of an extension")
  }
  x
}

///|
/// The extensions switched on or off by the file `src`.
pub fn parse_extensions(
  src : String,
  line0~ : Int32 = 1,
) -> Array[(Pos, String, Bool)] raise ParseError {
  { toks: tokenize(src, line0~), i: 0, levels: None, }.extensions()
}

///|
pub fn parse_program(
  src : String,
  line0~ : Int32 = 1,
) -> Array[Decl] raise ParseError {
  let p = { toks: tokenize(src, line0~), i: 0, levels: None, }
  let ds : Array[Decl] = []
  ignore(p.extensions())
  while p.peek().tok != TEOF {
    if p.accept(";") {
      continue
    }
    ds.push(p.decl())
  }
  ds
}

///|
pub fn parse_expr(src : String) -> Expr raise ParseError {
  let p = { toks: tokenize(src), i: 0, levels: None, }
  let e = p.expr()
  if p.peek().tok != TEOF {
    p.fail("unexpected token")
  }
  e
}

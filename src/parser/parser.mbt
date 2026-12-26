///|
struct Parser {
  toks : Array[Token]
  mut i : Int32
  /// The universe levels of the declaration just parsed (`f.{u, v}`).
  mut levels : Array[(Pos, String)]?
}

///|
fn Parser::peek(self : Parser) -> Token {
  self.toks[self.i]
}

///|
fn Parser::peek_at(self : Parser, k : Int32) -> Token {
  let j = self.i + k
  if j < self.toks.length() {
    self.toks[j]
  } else {
    self.toks[self.toks.length() - 1]
  }
}

///|
fn Parser::pos(self : Parser) -> Pos {
  self.peek().pos
}

///|
fn Parser::advance(self : Parser) -> Token {
  let t = self.toks[self.i]
  if self.i < self.toks.length() - 1 {
    self.i = self.i + 1
  }
  t
}

///|
fn Parser::at(self : Parser, s : String) -> Bool {
  self.peek().tok == TSym(s)
}

///|
fn Parser::at_k(self : Parser, k : Int32, s : String) -> Bool {
  self.peek_at(k).tok == TSym(s)
}

///|
/// The current token is `s` and on the same line as the previous one.
fn Parser::is_same_line(self : Parser, s : String) -> Bool {
  self.at(s) && !self.peek().nl
}

///|
fn Parser::accept(self : Parser, s : String) -> Bool {
  if self.at(s) {
    ignore(self.advance())
    true
  } else {
    false
  }
}

///|
fn tok_desc(t : Tok) -> String {
  match t {
    TIdent(s) => "identifier '" + s + "'"
    TInt(n) => "number " + n.to_string()
    TDouble(d) => "number " + d.to_string()
    TLit(_) => "literal"
    TStr(_) => "string literal"
    TChar(_) => "character literal"
    TSym(s) => "'" + s + "'"
    TEOF => "end of file"
  }
}

///|
fn[T] Parser::fail(self : Parser, msg : String) -> T raise ParseError {
  raise ParseError(self.pos(), msg + ", found " + tok_desc(self.peek().tok))
}

///|
fn Parser::expect(self : Parser, s : String) -> Unit raise ParseError {
  if !self.accept(s) {
    self.fail("expected '" + s + "'")
  }
}

///|
fn Parser::ident(self : Parser) -> String raise ParseError {
  match self.peek().tok {
    TIdent(s) => {
      ignore(self.advance())
      s
    }
    _ => self.fail("expected an identifier")
  }
}

///|
/// A name, or `@pkg.Name` from an imported package.
fn Parser::qual_ident(self : Parser) -> String raise ParseError {
  if self.accept("@") {
    let pkg = self.pkg_name()
    self.expect(".")
    "@" + pkg + "." + self.ident()
  } else {
    self.ident()
  }
}

///|
fn Parser::is_ident(self : Parser) -> Bool {
  self.peek().tok is TIdent(_)
}

///|
/// A statement or item ends here: `;`, `}`, end of file or a newline.
fn Parser::at_stmt_end(self : Parser) -> Bool {
  self.at(";") || self.at("}") || self.peek().tok == TEOF || self.peek().nl
}

///|
fn Parser::end_stmt(self : Parser) -> Unit raise ParseError {
  if self.accept(";") {
    return
  }
  if self.at_stmt_end() {
    return
  }
  self.fail("expected a newline or ';'")
}

///|
/// Skip `pub`, `priv`, `pub(all)` etc.
fn Parser::skip_visibility(self : Parser) -> Unit {
  if self.at("pub") || self.at("priv") {
    ignore(self.advance())
    if self.is_same_line("(") {
      ignore(self.advance())
      while !self.at(")") && self.peek().tok != TEOF {
        ignore(self.advance())
      }
      ignore(self.advance())
    }
  }
}

///|
fn Parser::skip_derive(self : Parser) -> Unit raise ParseError {
  if self.is_same_line("derive") {
    ignore(self.advance())
    self.expect("(")
    while !self.at(")") && self.peek().tok != TEOF {
      ignore(self.advance())
    }
    self.expect(")")
  }
}

// ---------------------------------------------------------------------------
// Binders

///|
/// `[x, y : A, M : Monad]`
fn Parser::impl_binders(self : Parser) -> Array[Binder] raise ParseError {
  let bs : Array[Binder] = []
  if !self.accept("[") {
    return bs
  }
  while !self.at("]") {
    let pos = self.pos()
    let name = if self.accept("_") { "_" } else { self.ident() }
    let ty = if self.accept(":") { Some(self.expr()) } else { None }
    bs.push({ pos, name, ty, kind: Positional, })
    if !self.accept(",") {
      break
    }
  }
  self.expect("]")
  bs
}

///|
/// Parameters `(x : A, y, B)`: an item is `name : type`, a bare name (whose
/// type is inferred) when `names_only`, and otherwise an anonymous type.
fn Parser::params(
  self : Parser,
  names_only : Bool,
) -> Array[Binder] raise ParseError {
  self.expect("(")
  let bs : Array[Binder] = []
  while !self.at(")") {
    let pos = self.pos()
    if self.is_ident() && (self.at_k(1, "~") || self.at_k(1, "?")) {
      // tagged parameters: `x~ : T`, `x~ : T = default`, `x? : T`
      let name = self.ident()
      let labelled = self.accept("~")
      if !labelled {
        self.expect("?")
      }
      self.expect(":")
      let ty = self.expr()
      let kind : ParamKind = if !labelled {
        Optional
      } else if self.accept("=") {
        Labelled(Some(self.expr()))
      } else {
        Labelled(None)
      }
      bs.push({ pos, name, ty: Some(ty), kind, })
    } else if (self.is_ident() || self.at("_")) && self.at_k(1, ":") {
      let name = if self.accept("_") { "_" } else { self.ident() }
      ignore(self.advance())
      bs.push({ pos, name, ty: Some(self.expr()), kind: Positional, })
    } else if names_only {
      let name = if self.accept("_") { "_" } else { self.ident() }
      bs.push({ pos, name, ty: None, kind: Positional, })
    } else {
      bs.push({ pos, name: "_", ty: Some(self.expr()), kind: Positional, })
    }
    if !self.accept(",") {
      break
    }
  }
  self.expect(")")
  bs
}

///|
/// Turn the elements of a parenthesised list into Pi binders.
fn exprs_to_binders(es : Array[Expr]) -> Array[Binder] {
  es.map(e => {
    match e {
      EAnn(p, EVar(_, x), t) =>
        { pos: p, name: x, ty: Some(t), kind: Positional, }
      EAnn(p, EHole(_), t) =>
        { pos: p, name: "_", ty: Some(t), kind: Positional, }
      _ => { pos: e.pos(), name: "_", ty: Some(e), kind: Positional, }
    }
  })
}

///|
/// Turn the elements of a parenthesised list into lambda parameters.
fn exprs_to_params(es : Array[Expr]) -> Array[Binder] raise ParseError {
  es.map(e => {
    match e {
      EVar(p, x) => { pos: p, name: x, ty: None, kind: Positional, }
      EHole(p) => { pos: p, name: "_", ty: None, kind: Positional, }
      EAnn(p, EVar(_, x), t) =>
        { pos: p, name: x, ty: Some(t), kind: Positional, }
      EAnn(p, EHole(_), t) =>
        { pos: p, name: "_", ty: Some(t), kind: Positional, }
      _ => raise ParseError(e.pos(), "invalid lambda parameter")
    }
  })
}

///|
/// Turn the elements of a `[...]` list into implicit binders.
fn exprs_to_impl_binders(es : Array[Expr]) -> Array[Binder] raise ParseError {
  es.map(e => {
    match e {
      EVar(p, x) => { pos: p, name: x, ty: None, kind: Positional, }
      EHole(p) => { pos: p, name: "_", ty: None, kind: Positional, }
      EAnn(p, EVar(_, x), t) =>
        { pos: p, name: x, ty: Some(t), kind: Positional, }
      EAnn(p, EHole(_), t) =>
        { pos: p, name: "_", ty: Some(t), kind: Positional, }
      _ => raise ParseError(e.pos(), "invalid implicit binder")
    }
  })
}

// ---------------------------------------------------------------------------
// Expressions

///|
pub fn Parser::expr(self : Parser) -> Expr raise ParseError {
  let e = self.arrow()
  // `e catch { arms }`: a `try` without the keyword
  if self.is_same_line("catch") {
    let pos = self.pos()
    ignore(self.advance())
    let arms = self.arms()
    return ETry(pos, e, arms, self.noraise_opt())
  }
  e
}

///|
fn Parser::raises_opt(self : Parser) -> Expr? raise ParseError {
  if self.is_same_line("raise") {
    ignore(self.advance())
    // `raise?` (error polymorphism) is treated as not raising
    if self.accept("?") {
      return None
    }
    if self.at("{") ||
      self.at("=") ||
      self.at_stmt_end() ||
      self.at(",") ||
      self.at(")") ||
      self.at("]") {
      Some(EVar(self.pos(), "Error"))
    } else {
      Some(self.pipe())
    }
  } else {
    None
  }
}

///|
/// The effect after a result type: `raise E`, `noraise` or nothing, and for
/// an `async` function the async effect `%Async[E]` (`E` is `Error` by
/// default, as async functions raise by default, and `%NoRaise` for
/// `noraise`).
fn Parser::effect_opt(self : Parser, is_async : Bool) -> Expr? raise ParseError {
  let pos = self.pos()
  let row0 = self.row_opt()
  let no_raise = self.is_same_line("noraise")
  if no_raise {
    ignore(self.advance())
  }
  let mut r = if no_raise { None } else { self.raises_opt() }
  // `nocancel` (an async function that cannot be cancelled) does not change
  // how it is called
  if is_async && self.peek().tok is TIdent("nocancel") && !self.peek().nl {
    ignore(self.advance())
  }
  let mut is_async = is_async
  // `!Raise[E]` is `raise E`, `!Async` is `async`
  let row = match row0 {
    Some(rw) => {
      let (rest, err, a) = split_builtin_effects(rw)
      if err is Some(_) {
        r = err
      }
      is_async = is_async || a
      // `!pure` stays an (empty) annotation: no inferred effect variable
      if rest is EVar(_, "%RowNil") && (err is Some(_) || a) {
        None
      } else {
        Some(rest)
      }
    }
    None => None
  }
  match row {
    Some(row) => {
      if is_async {
        raise ParseError(pos, "an async function cannot have other effects yet")
      }
      return Some(
        EApp(
          pos,
          EVar(pos, "%Effs"),
          Some([row, r.unwrap_or(EVar(pos, "%NoRaise"))]),
          None,
        ),
      )
    }
    None => ()
  }
  if !is_async {
    return r
  }
  let err : Expr = if no_raise {
    EVar(pos, "%NoRaise")
  } else {
    r.unwrap_or(EVar(pos, "Error"))
  }
  Some(EApp(pos, EVar(pos, "%Async"), Some([err]), None))
}

///|
/// The effects after a result type: `!E1 + E2 + e`, as the row
/// `%Row[E1, %Row[E2, e]]` (`%RowNil` at the end when there is no effect
/// variable). A lowercase name is an effect variable, except `pure`, the
/// effect without operations, which is left out.
fn Parser::row_opt(self : Parser) -> Expr? raise ParseError {
  if !self.is_same_line("!") {
    return None
  }
  let pos = self.pos()
  ignore(self.advance())
  let items : Array[Expr] = []
  let mut tail : Expr? = None
  while true {
    let ipos = self.pos()
    let item = self.unary()
    match item {
      EVar(_, "pure") => ()
      EVar(_, x) if x.length() > 0 && x[0] >= 'a' && x[0] <= 'z' => {
        if tail is Some(_) {
          raise ParseError(
            ipos, "an effect row has at most one effect variable",
          )
        }
        tail = Some(item)
      }
      _ => items.push(item)
    }
    if !self.accept("+") {
      break
    }
  }
  let mut row = tail.unwrap_or(EVar(pos, "%RowNil"))
  for i = items.length() - 1; i >= 0; i = i - 1 {
    row = EApp(pos, EVar(pos, "%Row"), Some([items[i], row]), None)
  }
  Some(row)
}

///|
/// `Raise[E]` (`Raise`: `Raise[Error]`) and `Async` in a row: the errors and
/// the async effect, kept apart from the row (see `effect_opt`). Returns the
/// other items, the error type and whether `Async` is there.
fn split_builtin_effects(row : Expr) -> (Expr, Expr?, Bool) {
  let items : Array[Expr] = []
  let mut err : Expr? = None
  let mut is_async = false
  let mut r = row
  while r is EApp(_, EVar(_, "%Row"), Some([item, rest]), _) {
    match item {
      EApp(_, EVar(_, "Raise"), Some([e]), _) => err = Some(e)
      EVar(p, "Raise") => err = Some(EVar(p, "Error"))
      EVar(_, "Async") => is_async = true
      _ => items.push(item)
    }
    r = rest
  }
  let mut out = r
  for i = items.length() - 1; i >= 0; i = i - 1 {
    out = EApp(r.pos(), EVar(r.pos(), "%Row"), Some([items[i], out]), None)
  }
  (out, err, is_async)
}

///|
/// The result type of a lambda with its effect.
fn lam_ret(pos : Pos, ret : Expr?, eff : Expr?) -> Expr? {
  match eff {
    Some(e) => Some(EEff(pos, ret.unwrap_or(EHole(pos)), e))
    None => ret
  }
}

///|
fn Parser::arrow(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  let is_async = self.at("async") && self.at_k(1, "(")
  if is_async {
    ignore(self.advance())
  }
  let parenthesised = self.at("(")
  let lhs = self.pipe()
  if !self.at("->") {
    if is_async {
      self.fail("expected `->` in an async function type")
    }
    return lhs
  }
  ignore(self.advance())
  let cod = self.arrow()
  let raises = self.effect_opt(is_async)
  let binders = match lhs {
    ETuple(_, es) if parenthesised => exprs_to_binders(es)
    // `(T[X]) -> Y`: the parentheses wrap the call-like `T[X]` in a block
    EBlock(_, [SExpr(_, e)]) if parenthesised => exprs_to_binders([e])
    ELit(_, LUnit) if parenthesised => []
    _ => exprs_to_binders([lhs])
  }
  EPi(pos, [], Some(binders), cod, raises)
}

///|
fn Parser::pipe(self : Parser) -> Expr raise ParseError {
  let mut lhs = self.binary(0)
  while self.at("|>") {
    let pos = self.pos()
    ignore(self.advance())
    let rhs = self.binary(0)
    lhs = match rhs {
      EApp(p, f, impl_args, Some(args)) =>
        EApp(p, f, impl_args, Some([lhs, ..args]))
      EMethod(p, e, m, impl_args, args) =>
        EMethod(p, e, m, impl_args, [lhs, ..args])
      _ => EApp(pos, rhs, None, Some([lhs]))
    }
  }
  lhs
}

///|
fn bin_prec(op : String) -> Int32 {
  match op {
    // as in MoonBit: bitwise operators bind looser than comparisons
    "||" => 1
    "&&" => 2
    "|" => 3
    "^" => 4
    "&" => 5
    "==" | "!=" | "===" | "<" | ">" | "<=" | ">=" | "is" => 6
    "..<" | "..=" => 7
    "<<" | ">>" => 8
    "+" | "-" => 9
    "*" | "/" | "%" => 10
    _ => -1
  }
}

///|
fn Parser::binary(self : Parser, min_prec : Int32) -> Expr raise ParseError {
  let mut lhs = self.unary()
  while true {
    let t = self.peek()
    let op = match t.tok {
      TSym(s) => s
      _ => break
    }
    let prec = bin_prec(op)
    if prec < 0 || prec < min_prec {
      break
    }
    // A line starting with `-` begins a new statement.
    if t.nl && op == "-" {
      break
    }
    ignore(self.advance())
    if op == "is" {
      lhs = EIs(t.pos, lhs, self.pattern())
      continue
    }
    let rhs = self.binary(prec + 1)
    lhs = if op == "..<" || op == "..=" {
      ERange(t.pos, lhs, rhs, op == "..=")
    } else {
      EBin(t.pos, op, lhs, rhs)
    }
  }
  lhs
}

///|
fn Parser::unary(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  if self.accept("-") {
    match self.peek().tok {
      TInt(n) => {
        ignore(self.advance())
        return self.postfix(ELit(pos, LInt(-n)))
      }
      TDouble(d) => {
        ignore(self.advance())
        return self.postfix(ELit(pos, LDouble(-d)))
      }
      TLit(LInt64(n)) => {
        ignore(self.advance())
        return self.postfix(ELit(pos, LInt64(-n)))
      }
      TLit(LFloat(f)) => {
        ignore(self.advance())
        return self.postfix(ELit(pos, LFloat(-f)))
      }
      _ => ()
    }
    return EUn(pos, "-", self.unary())
  }
  if self.accept("!") {
    return EUn(pos, "!", self.unary())
  }
  // `&Show`: a trait object type
  if self.accept("&") {
    return EUn(pos, "&", self.unary())
  }
  if self.accept("<-") {
    return EBind(pos, self.unary())
  }
  self.postfix(self.primary())
}

///|
fn Parser::args(self : Parser, close : String) -> Array[Expr] raise ParseError {
  with_condition(false, () => self.args_in(close))
}

///|
fn Parser::args_in(
  self : Parser,
  close : String,
) -> Array[Expr] raise ParseError {
  let es : Array[Expr] = []
  while !self.at(close) {
    // tagged arguments are for calls; in `[...]`, `T?` is a type, and
    // `T raise E`, `T!Eff` are types of code (`Code[T raise E]`)
    es.push(
      if close == ")" {
        self.arg()
      } else {
        let pos = self.pos()
        let e = self.expr()
        match self.effect_opt(false) {
          Some(eff) => EEff(pos, e, eff)
          None => e
        }
      },
    )
    if !self.accept(",") {
      break
    }
  }
  self.expect(close)
  es
}

///|
/// A call argument: an expression or a tagged argument `label=e`, `label~`,
/// `label?=e`, `label?`.
fn Parser::arg(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  match self.peek().tok {
    TIdent(x) if self.at_k(1, "=") => {
      ignore(self.advance())
      ignore(self.advance())
      ETagged(pos, x, self.expr(), false)
    }
    TIdent(x) if self.at_k(1, "~") => {
      ignore(self.advance())
      ignore(self.advance())
      ETagged(pos, x, EVar(pos, x), false)
    }
    TIdent(x) if self.at_k(1, "?") && self.at_k(2, "=") => {
      ignore(self.advance())
      ignore(self.advance())
      ignore(self.advance())
      ETagged(pos, x, self.expr(), true)
    }
    TIdent(x) if self.at_k(1, "?") && (self.at_k(2, ",") || self.at_k(2, ")")) => {
      ignore(self.advance())
      ignore(self.advance())
      ETagged(pos, x, EVar(pos, x), true)
    }
    _ => self.expr()
  }
}

///|
fn Parser::postfix(self : Parser, e0 : Expr) -> Expr raise ParseError {
  let mut e = e0
  while true {
    let pos = self.pos()
    if self.is_same_line("(") {
      ignore(self.advance())
      let args = self.args(")")
      e = match e {
        EApp(p, f, Some(impl_args), None) =>
          EApp(p, f, Some(impl_args), Some(args))
        _ => EApp(pos, e, None, Some(args))
      }
    } else if self.is_same_line("[") {
      ignore(self.advance())
      let args = self.args("]")
      e = EApp(pos, e, Some(args), None)
    } else if self.is_same_line("?") {
      // `T?` is `Option[T]` (tagged arguments `x?=e` are parsed by `arg`)
      ignore(self.advance())
      e = EApp(pos, EVar(pos, "Option"), Some([e]), None)
    } else if e is EVar(_, _) && self.at(".") && self.at_k(1, "{") {
      ignore(self.advance())
      ignore(self.advance())
      e = ELevels(pos, e, self.levels_until("}"))
    } else if self.at(".") && !self.at_k(1, ".") {
      ignore(self.advance())
      match self.peek().tok {
        TInt(n) => {
          ignore(self.advance())
          e = EField(pos, e, n.to_string())
        }
        _ => {
          // field and method calls are at the position of their name
          let npos = self.pos()
          let name = self.ident()
          if self.is_same_line("[") || self.is_same_line("(") {
            let impl_args = if self.is_same_line("[") {
              ignore(self.advance())
              Some(self.args("]"))
            } else {
              None
            }
            if impl_args is Some(idx) && !self.is_same_line("(") {
              // `e.f[i]`: index into a field
              e = EApp(pos, EField(npos, e, name), Some(idx), None)
            } else {
              self.expect("(")
              let args = self.args(")")
              e = EMethod(npos, e, name, impl_args, args)
            }
          } else {
            e = EField(npos, e, name)
          }
        }
      }
    } else if self.at("..") && self.peek_at(1).tok is TIdent(_) {
      // `x..f(a)..g()`: method calls on `x`, whose value is `x`
      let tmp = "__cascade_" + pos.line.to_string() + "_" + pos.col.to_string()
      let stmts : Array[Stmt] = [SLet(pos, PVar(pos, tmp), None, e)]
      while self.at("..") && self.peek_at(1).tok is TIdent(_) {
        ignore(self.advance())
        let npos = self.pos()
        let name = self.ident()
        self.expect("(")
        let args = self.args(")")
        stmts.push(
          SExpr(npos, EMethod(npos, EVar(npos, tmp), name, None, args)),
        )
      }
      stmts.push(SExpr(pos, EVar(pos, tmp)))
      e = EBlock(pos, stmts)
    } else {
      break
    }
  }
  e
}

///|
/// An element of a parenthesised or bracketed list: `e` or `e : T`.
/// (`(e : T)` in parentheses is an expression, as `[(x : T), y]`; the binder
/// `x : T` has none.)
fn Parser::ann_elem(self : Parser) -> Expr raise ParseError {
  let paren = self.at("(")
  let e = self.expr()
  if paren && e is EAnn(p, _, _) {
    return EBlock(p, [SExpr(p, e)])
  }
  if self.at(":") {
    let pos = self.pos()
    ignore(self.advance())
    EAnn(pos, e, self.expr())
  } else {
    e
  }
}

///|
fn Parser::block(self : Parser) -> Expr raise ParseError {
  with_condition(false, () => self.block_in())
}

///|
fn Parser::block_in(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  self.expect("{")
  let stmts : Array[Stmt] = []
  while !self.at("}") {
    if self.accept(";") {
      continue
    }
    stmts.push(self.stmt())
    if !self.at("}") {
      self.end_stmt()
    }
  }
  self.expect("}")
  EBlock(pos, stmts)
}

///|
fn Parser::is_struct_literal(self : Parser) -> Bool {
  // `{ x: ...`, `{ x, ...` or `{ x }` with a following field list
  if !self.at("{") {
    return false
  }
  match self.peek_at(1).tok {
    TIdent(_) => self.at_k(2, ":") || self.at_k(2, ",")
    TSym("..") => true
    _ => false
  }
}

///|
fn Parser::struct_literal(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  self.expect("{")
  let fields : Array[(String, Expr)] = []
  // `{ ..base, x: e }`: the base is the field `..`
  if self.accept("..") {
    fields.push(("..", self.expr()))
    ignore(self.accept(","))
  }
  while !self.at("}") {
    let fpos = self.pos()
    let name = self.ident()
    let e = if self.accept(":") { self.expr() } else { EVar(fpos, name) }
    fields.push((name, e))
    if !self.accept(",") {
      break
    }
  }
  self.expect("}")
  EStruct(pos, fields)
}

///|
fn Parser::lambda_body(self : Parser) -> Expr raise ParseError {
  if self.at("{") && !self.is_struct_literal() {
    self.block()
  } else {
    self.expr()
  }
}

///|
/// At `[`: is it a system `[i = i0 => u, ..]`? (A `=` before the first `=>`:
/// `[x => x]` is an array of functions.)
fn Parser::is_system(self : Parser) -> Bool {
  let mut depth = 0
  let mut found = false
  for k = 1; ; k = k + 1 {
    match self.peek_at(k).tok {
      TSym("(") => depth = depth + 1
      TSym(")") => {
        if depth == 0 {
          return false
        }
        depth = depth - 1
      }
      TSym("=") => found = true
      TSym("=>") if depth == 0 => return found
      TSym("," | "]" | "[" | "{" | "}" | ";") if depth == 0 => return false
      TEOF => return false
      _ => ()
    }
  }
}

///|
/// `[face => e, ..]`
fn Parser::system(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  self.expect("[")
  let clauses : Array[(Expr, Expr)] = []
  while !self.at("]") {
    let f = self.face()
    self.expect("=>")
    clauses.push((f, self.expr()))
    if !self.accept(",") {
      break
    }
  }
  self.expect("]")
  ESys(pos, clauses)
}

///|
/// `i = i0 && (j = i1 || k = i0)`, as an element of the interval.
fn Parser::face(self : Parser) -> Expr raise ParseError {
  let mut f = self.face_conj()
  while self.at("||") {
    let p = self.pos()
    ignore(self.advance())
    f = EBin(p, "||", f, self.face_conj())
  }
  f
}

///|
fn Parser::face_conj(self : Parser) -> Expr raise ParseError {
  let mut f = self.face_atom()
  while self.at("&&") {
    let p = self.pos()
    ignore(self.advance())
    f = EBin(p, "&&", f, self.face_atom())
  }
  f
}

///|
fn Parser::face_atom(self : Parser) -> Expr raise ParseError {
  let e = if self.at("(") {
    ignore(self.advance())
    let f = self.face()
    self.expect(")")
    f
  } else {
    self.unary()
  }
  let p = self.pos()
  if self.accept("=") {
    match self.ident() {
      "i0" => EUn(p, "!", e)
      "i1" => e
      _ => raise ParseError(p, "a face is `i = i0` or `i = i1`")
    }
  } else {
    e
  }
}

///|
fn Parser::primary(self : Parser) -> Expr raise ParseError {
  let t = self.peek()
  let pos = t.pos
  match t.tok {
    TInt(n) => {
      ignore(self.advance())
      ELit(pos, LInt(n))
    }
    TChar(c) => {
      ignore(self.advance())
      ELit(pos, LChar(c))
    }
    TDouble(d) => {
      ignore(self.advance())
      ELit(pos, LDouble(d))
    }
    TLit(l) => {
      ignore(self.advance())
      ELit(pos, l)
    }
    TSym("@") => {
      // `@pkg.name`: a name from an imported package
      ignore(self.advance())
      let pkg = self.pkg_name()
      self.expect(".")
      let mut name = "@" + pkg + "." + self.ident()
      while self.at("::") {
        ignore(self.advance())
        name = name + "::" + self.ident()
      }
      EVar(pos, name)
    }
    TStr(parts) => {
      ignore(self.advance())
      match parts {
        [SPStr(s)] => ELit(pos, LStr(s))
        _ => {
          let out : Array[InterpPart] = []
          for p in parts {
            match p {
              SPStr(s) => out.push(IStr(s))
              SPExpr(src, line, col) => {
                let sub = {
                  toks: tokenize(src, line0=line, col0=col),
                  i: 0,
                  levels: None,
                }
                let e = sub.expr()
                if sub.peek().tok != TEOF {
                  sub.fail("unexpected token in interpolation")
                }
                out.push(IExpr(e))
              }
            }
          }
          EInterp(pos, out)
        }
      }
    }
    // `perform Op(args)` (`perform` is not a keyword)
    TIdent("perform") if self.peek_at(1).tok is TIdent(_) => {
      ignore(self.advance())
      let op = self.qual_ident()
      let args = if self.is_same_line("(") {
        ignore(self.advance())
        self.args(")")
      } else {
        []
      }
      EPerform(pos, op, args)
    }
    // `unfold(f, g) { e }` (`unfold` is not a keyword)
    TIdent("unfold") if self.at_unfold_block() => {
      ignore(self.advance())
      self.expect("(")
      let names = self.unfold_names()
      self.expect(")")
      EUnfold(pos, names, self.block())
    }
    // `code { e }`: the code of `e` (`code` is not a keyword; see
    // doc/mbtpp/staging.md). It is `%quote(() => e)`: code is a thunk.
    TIdent("code") if !in_condition.val &&
      self.at_k(1, "{") &&
      !self.peek_at(1).nl => {
      ignore(self.advance())
      let body = self.block()
      EApp(
        pos,
        EVar(pos, "%quote"),
        None,
        Some([ELam(pos, [], [], None, body)]),
      )
    }
    // `${ e }`, `$x`: the splice of the code `e`, `%splice(e)`
    TSym("$") => {
      ignore(self.advance())
      let e = if self.at("{") {
        self.block()
      } else {
        let p = self.pos()
        let mut name = self.ident()
        while self.at("::") {
          ignore(self.advance())
          name = name + "::" + self.ident()
        }
        EVar(p, name)
      }
      EApp(pos, EVar(pos, "%splice"), None, Some([e]))
    }
    TIdent(_) if self.at_labelled_loop() => {
      let label = self.loop_label()
      if self.at("loop") {
        self.loop_expr(pos, Some(label))
      } else {
        EBlock(pos, [self.loop_stmt(pos, Some(label))])
      }
    }
    TIdent(x) => {
      ignore(self.advance())
      if self.at("=>") {
        ignore(self.advance())
        return ELam(
          pos,
          [],
          [{ pos, name: x, ty: None, kind: Positional, }],
          None,
          self.lambda_body(),
        )
      }
      let mut name = x
      while self.at("::") {
        ignore(self.advance())
        name = name + "::" + self.ident()
      }
      EVar(pos, name)
    }
    TSym("_") => {
      ignore(self.advance())
      if self.accept("=>") {
        return ELam(
          pos,
          [],
          [{ pos, name: "_", ty: None, kind: Positional, }],
          None,
          self.lambda_body(),
        )
      }
      EHole(pos)
    }
    TSym("true") => {
      ignore(self.advance())
      ELit(pos, LBool(true))
    }
    TSym("false") => {
      ignore(self.advance())
      ELit(pos, LBool(false))
    }
    TSym("Type") => {
      ignore(self.advance())
      if self.is_same_line("(") {
        ignore(self.advance())
        let l = self.level()
        self.expect(")")
        ETypeAt(pos, l)
      } else {
        EType(pos)
      }
    }
    TSym("Prop") => {
      ignore(self.advance())
      EProp(pos)
    }
    TSym("(") => {
      ignore(self.advance())
      let es : Array[Expr] = []
      let mut trailing = false
      while !self.at(")") {
        es.push(with_condition(false, () => self.ann_elem()))
        trailing = false
        if !self.accept(",") {
          break
        }
        trailing = true
      }
      self.expect(")")
      if self.at("=>") {
        ignore(self.advance())
        return ELam(pos, [], exprs_to_params(es), None, self.lambda_body())
      }
      if es.length() == 0 {
        ELit(pos, LUnit)
      } else if es.length() == 1 && !trailing {
        // `(xs[i])(x)` calls the element: not `f[T](x)`; `((A, B)) -> C` has
        // one parameter
        match es[0] {
          ETuple(_, _) as e if self.at("->") => EBlock(pos, [SExpr(pos, e)])
          EApp(_, _, Some(_), None) as e => EBlock(pos, [SExpr(pos, e)])
          e => e
        }
      } else {
        ETuple(pos, es)
      }
    }
    TSym("[") if self.is_system() => self.system()
    TSym("[") => {
      ignore(self.advance())
      let es : Array[Expr] = []
      while !self.at("]") {
        es.push(with_condition(false, () => self.ann_elem()))
        if !self.accept(",") {
          break
        }
      }
      self.expect("]")
      if self.is_same_line("(") || self.at("->") {
        let impl_bs = exprs_to_impl_binders(es)
        let expl = if self.at("(") {
          let ps = self.pipe()
          match ps {
            ETuple(_, xs) => Some(exprs_to_binders(xs))
            ELit(_, LUnit) => Some([])
            EBlock(_, [SExpr(_, e)]) => Some(exprs_to_binders([e]))
            _ => Some(exprs_to_binders([ps]))
          }
        } else {
          None
        }
        self.expect("->")
        let cod = self.arrow()
        let raises = self.effect_opt(false)
        return EPi(pos, impl_bs, expl, cod, raises)
      }
      for e in es {
        if e is EAnn(p, _, _) {
          raise ParseError(p, "unexpected ':' in array literal")
        }
      }
      EArray(pos, es)
    }
    TSym("{") =>
      if self.is_struct_literal() {
        self.struct_literal()
      } else if self.is_map_literal() {
        self.map_literal()
      } else {
        self.block()
      }
    TSym("fn") | TSym("async") => {
      let is_async = self.accept("async")
      self.expect("fn")
      let impl_bs = self.impl_binders()
      let ps = self.params(true)
      let ret = if self.accept("->") { Some(self.expr()) } else { None }
      let eff = self.effect_opt(is_async)
      ELam(pos, impl_bs, ps, lam_ret(pos, ret, eff), self.block())
    }
    TSym("if") => self.if_expr()
    TSym("match") => self.match_expr()
    TSym("try") => {
      ignore(self.advance())
      if self.accept("?") {
        return ETryQ(pos, self.expr())
      }
      let body = if self.at("{") { self.block() } else { self.arrow() }
      self.expect("catch")
      let arms = self.arms()
      ETry(pos, body, arms, self.noraise_opt())
    }
    TSym("raise") => {
      ignore(self.advance())
      ERaise(pos, self.expr())
    }
    TSym("return") => {
      ignore(self.advance())
      if self.at_stmt_end() {
        EReturn(pos, None)
      } else {
        EReturn(pos, Some(self.expr()))
      }
    }
    TSym("break") => {
      ignore(self.advance())
      let label = self.label_ref()
      if self.at_stmt_end() || self.at(",") || self.at(")") {
        EBreak(pos, label, None)
      } else {
        EBreak(pos, label, Some(self.expr()))
      }
    }
    TSym("continue") => {
      ignore(self.advance())
      let label = self.label_ref()
      let args : Array[Expr] = []
      if !(self.at_stmt_end() || self.at(")")) {
        args.push(self.expr())
        while self.accept(",") {
          args.push(self.expr())
        }
      }
      EContinue(pos, label, args)
    }
    // loops are expressions too (`let x = for ... { break v } nobreak { d }`)
    TSym("while" | "for") => EBlock(pos, [self.loop_stmt(pos, None)])
    TSym("loop") => self.loop_expr(pos, None)
    TSym("monad") => {
      ignore(self.advance())
      EMonad(pos, self.block())
    }
    TSym("proof") => {
      ignore(self.advance())
      EProof(pos, self.tactics())
    }
    TSym("forall") => {
      ignore(self.advance())
      let names : Array[(Pos, String)] = []
      while !self.at(":") && !self.at(",") {
        let p = self.pos()
        let name = if self.accept("_") { "_" } else { self.ident() }
        names.push((p, name))
      }
      let ty = if self.accept(":") { Some(self.expr()) } else { None }
      self.expect(",")
      let body = self.expr()
      let bs = names.map(pn => { pos: pn.0, name: pn.1, ty, kind: Positional, })
      EPi(pos, [], Some(bs), body, None)
    }
    _ => self.fail("expected an expression")
  }
}

///|
/// `noraise { arms }` after the handlers of a `try`.
fn Parser::noraise_opt(self : Parser) -> Array[Arm]? raise ParseError {
  if self.accept("noraise") {
    Some(self.arms())
  } else {
    None
  }
}

///|
fn Parser::if_expr(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  self.expect("if")
  let c = self.cond_expr()
  let t = self.block()
  if self.accept("else") {
    let e = if self.at("if") { self.if_expr() } else { self.block() }
    EIf(pos, c, t, Some(e))
  } else {
    EIf(pos, c, t, None)
  }
}

///|
fn Parser::match_expr(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  self.expect("match")
  let scrut = self.cond_expr()
  let as_name = if self.accept("as") { Some(self.ident()) } else { None }
  let in_ty = if self.accept("in") { Some(self.expr()) } else { None }
  let ret = if self.accept("return") { Some(self.expr()) } else { None }
  let mr = if as_name is None && in_ty is None && ret is None {
    None
  } else {
    Some({ as_name, in_ty, ret, })
  }
  EMatch(pos, scrut, mr, self.arms())
}

///|
fn Parser::arms(self : Parser) -> Array[Arm] raise ParseError {
  self.expect("{")
  let arms : Array[Arm] = []
  while !self.at("}") {
    if self.accept(";") {
      continue
    }
    let pos = self.pos()
    let pat = self.pattern()
    let cond = if self.accept("if") { Some(self.guard_expr()) } else { None }
    let rhs = if self.accept("=>") {
      Some(
        if self.at("{") && !self.is_struct_literal() && !self.is_map_literal() {
          self.block()
        } else {
          self.expr_or_assign()
        },
      )
    } else {
      None
    }
    arms.push({ pos, pat, cond, rhs, })
    if !self.at("}") {
      self.end_stmt()
    }
  }
  self.expect("}")
  arms
}

///|
/// The package alias after `@`: a keyword is a valid alias (`@async`).
fn Parser::pkg_name(self : Parser) -> String raise ParseError {
  match self.peek().tok {
    TSym(s) if s.length() > 0 && s.get_char(0).unwrap().is_ascii_alphabetic() => {
      ignore(self.advance())
      s
    }
    _ => self.ident()
  }
}

///|
/// The guard of a match arm, up to the arm's `=>` (so that `x if a == b =>`
/// is not read as the lambda `b => ...`).
fn Parser::guard_expr(self : Parser) -> Expr raise ParseError {
  let mut k = self.i
  let mut depth = 0
  while k < self.toks.length() {
    match self.toks[k].tok {
      TSym("(" | "[" | "{") => depth = depth + 1
      TSym(")" | "]" | "}") => depth = depth - 1
      TSym("=>") if depth == 0 => break
      TEOF => break
      _ => ()
    }
    k = k + 1
  }
  let sub : Parser = {
    toks: [
      ..self.toks[self.i:k].to_owned(),
      { tok: TEOF, pos: self.toks[k].pos, nl: true, },
    ],
    i: 0,
    levels: None,
  }
  let e = sub.expr()
  if sub.peek().tok != TEOF {
    sub.fail("unexpected token in a guard")
  }
  self.i = k
  e
}

///|
/// The names of the `test` blocks: the function -> the test's name.
pub let test_names : Map[String, String] = Map([])

///|
let test_counter : Ref[Int32] = Ref(0)

///|
/// Accept an identifier that is not a keyword of MoonBit++ (`const`).
fn Parser::accept_ident(self : Parser, s : String) -> Bool {
  if self.peek().tok == TIdent(s) {
    ignore(self.advance())
    true
  } else {
    false
  }
}

///|
/// `{ "a": 1, ... }`: a literal key and `:`.
fn Parser::is_map_literal(self : Parser) -> Bool {
  self.at("{") &&
  (match self.peek_at(1).tok {
    TStr(_) | TInt(_) | TChar(_) | TLit(_) | TDouble(_) => true
    TSym("true" | "false" | "-") => true
    _ => false
  }) &&
  (self.at_k(2, ":") || self.at_k(3, ":"))
}

///|
/// `{ k: v, ... }`: `Map::from_array([(k, v), ...])`.
fn Parser::map_literal(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  self.expect("{")
  let pairs : Array[Expr] = []
  while !self.at("}") {
    let kpos = self.pos()
    let k = self.unary()
    self.expect(":")
    let v = self.expr()
    pairs.push(ETuple(kpos, [k, v]))
    if !self.accept(",") {
      break
    }
  }
  self.expect("}")
  EApp(pos, EVar(pos, "Map::from_array"), None, Some([EArray(pos, pairs)]))
}

///|
/// An expression, or an assignment (`x = e`, `a[i] += e`) as the body of an
/// arm.
fn Parser::expr_or_assign(self : Parser) -> Expr raise ParseError {
  let pos = self.pos()
  let e = self.expr()
  for op in ["=", "+=", "-=", "*=", "/="] {
    if self.at(op) {
      ignore(self.advance())
      return EBlock(pos, [SAssign(pos, e, op, self.expr())])
    }
  }
  e
}

///|
/// `effect Name[params] { Op(params) -> ret; ctl Op(params) -> ret }`, after
/// `effect`.
fn Parser::effect_rest(self : Parser, pos : Pos) -> EffectDecl raise ParseError {
  let name = self.ident()
  let params = self.impl_binders()
  self.expect("{")
  let ops : Array[EffOpDecl] = []
  while !self.at("}") {
    if self.accept(";") {
      continue
    }
    let opos = self.pos()
    let ctl = self.peek().tok == TIdent("ctl") &&
      self.peek_at(1).tok is TIdent(_)
    if ctl {
      ignore(self.advance())
    }
    let op = self.ident()
    let ps = if self.at("(") { self.params(false) } else { [] }
    let ret = if self.accept("->") { self.pipe() } else { EVar(opos, "Unit") }
    ops.push({ pos: opos, name: op, params: ps, ret, ctl, })
    if !self.at("}") {
      self.end_stmt()
    }
  }
  self.expect("}")
  { pos, name, params, ops, }
}

///|
/// The names of `#unfold(…)`, `unfold(…) { e }` and the `unfold` tactic:
/// `f, g, T::m`.
fn Parser::unfold_names(self : Parser) -> Array[(Pos, String)] raise ParseError {
  let names : Array[(Pos, String)] = []
  while true {
    let p = self.pos()
    let mut name = self.ident()
    while self.accept("::") {
      name = name + "::" + self.ident()
    }
    names.push((p, name))
    if !self.accept(",") {
      break
    }
  }
  names
}

///|
/// At `unfold(f, g) {`?
fn Parser::at_unfold_block(self : Parser) -> Bool {
  if in_condition.val || !self.at_k(1, "(") {
    return false
  }
  let mut k = 2
  while true {
    match self.peek_at(k).tok {
      TIdent(_) | TSym("::") | TSym(",") => k = k + 1
      TSym(")") => return self.at_k(k + 1, "{") && !self.peek_at(k + 1).nl
      _ => return false
    }
  }
  false
}

///|
/// Parsing a condition (`if c {`, `match e {`, ...), where `unfold(f) {` is
/// a call followed by the block of the `if`. Between brackets it is an
/// unfolding again.
let in_condition : Ref[Bool] = Ref(false)

///|
fn[T] with_condition(
  b : Bool,
  f : () -> T raise ParseError,
) -> T raise ParseError {
  let saved = in_condition.val
  in_condition.val = b
  defer {
    in_condition.val = saved
  }
  f()
}

///|
fn Parser::cond_expr(self : Parser) -> Expr raise ParseError {
  with_condition(true, () => self.expr())
}

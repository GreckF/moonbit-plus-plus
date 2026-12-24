///|
/// Universe levels: `Type(l)`, `f.{l1, l2}` (see doc/mbtpp/safe.md).

///|
/// `0`, `u`, `u + 1`, `max(u, v)`, `_`.
fn Parser::level(self : Parser) -> LevelExpr raise ParseError {
  let mut l = self.level_atom()
  while self.accept("+") {
    match self.peek().tok {
      TInt(n) if n >= 0 => l = LvSucc(l, self.level_number(n))
      _ => self.fail("a universe level can only be increased by a number")
    }
  }
  l
}

///|
/// The number `n` in a universe level. Levels are computed with `Int32`: a
/// limit keeps them from overflowing.
fn Parser::level_number(self : Parser, n : Int32) -> Int32 raise ParseError {
  if n > 1000 {
    self.fail("a universe level cannot be greater than 1000")
  }
  ignore(self.advance())
  n
}

///|
fn Parser::level_atom(self : Parser) -> LevelExpr raise ParseError {
  let pos = self.pos()
  match self.peek().tok {
    TInt(n) if n >= 0 => LvNum(self.level_number(n))
    TSym("_") => {
      ignore(self.advance())
      LvHole
    }
    TSym("(") => {
      ignore(self.advance())
      let l = self.level()
      self.expect(")")
      l
    }
    TIdent("max") if self.at_k(1, "(") => {
      ignore(self.advance())
      ignore(self.advance())
      LvMax(self.levels_until(")"))
    }
    TIdent(x) => {
      ignore(self.advance())
      LvName(pos, x)
    }
    _ => self.fail("expected a universe level")
  }
}

///|
/// Levels separated by commas, and the bracket that ends them.
fn Parser::levels_until(
  self : Parser,
  close : String,
) -> Array[LevelExpr] raise ParseError {
  let out : Array[LevelExpr] = []
  while !self.at(close) {
    out.push(self.level())
    if !self.accept(",") {
      break
    }
  }
  self.expect(close)
  out
}

///|
/// The universe levels `.{u, v}` after the name of a declaration.
fn Parser::level_params(
  self : Parser,
) -> Array[(Pos, String)]? raise ParseError {
  if !(self.at(".") && self.at_k(1, "{")) {
    return None
  }
  ignore(self.advance())
  ignore(self.advance())
  let out : Array[(Pos, String)] = []
  while !self.at("}") {
    let p = self.pos()
    let x = self.ident()
    if out.iter().any(y => y.1 == x) {
      raise ParseError(p, "the universe level " + x + " is declared twice")
    }
    out.push((p, x))
    if !self.accept(",") {
      break
    }
  }
  self.expect("}")
  Some(out)
}

///|
/// A local function: it has the universe levels of the declaration it is in.
fn Parser::local_fn(
  self : Parser,
  pos : Pos,
  is_async : Bool,
) -> FnDecl raise ParseError {
  let fd = self.fn_rest(pos, false, is_async~)
  if self.levels is Some(_) {
    raise ParseError(
      pos, "a local function takes no universe levels (it can use those of the declaration it is in)",
    )
  }
  fd
}

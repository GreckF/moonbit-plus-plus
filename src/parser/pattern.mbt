// ---------------------------------------------------------------------------
// Patterns

///|
fn is_upper(s : String) -> Bool {
  match s.get_char(0) {
    Some(c) => c >= 'A' && c <= 'Z'
    None => false
  }
}

///|
/// The arguments of a constructor pattern `C[impl](expl)`.
fn Parser::con_pattern_args(
  self : Parser,
  pos : Pos,
  name : String,
) -> Pat raise ParseError {
  let impl_ps = if self.is_same_line("[") {
    ignore(self.advance())
    let ps : Array[Pat] = []
    while !self.at("]") {
      ps.push(self.pattern())
      if !self.accept(",") {
        break
      }
    }
    self.expect("]")
    Some(ps)
  } else {
    None
  }
  let ps : Array[Pat] = []
  if self.is_same_line("(") {
    ignore(self.advance())
    while !self.at(")") {
      // `..`: the other arguments match anything
      if self.at("..") {
        let lpos = self.pos()
        ignore(self.advance())
        ps.push(PLabel(lpos, "..", PWild(lpos)))
      } else if self.is_ident() && self.at_k(1, "~") {
        // `x~` and `x=p`: a labelled field
        let lpos = self.pos()
        let l = self.ident()
        ignore(self.advance())
        ps.push(PLabel(lpos, l, PVar(lpos, l)))
      } else if self.is_ident() && self.at_k(1, "=") {
        let lpos = self.pos()
        let l = self.ident()
        ignore(self.advance())
        ps.push(PLabel(lpos, l, self.pattern()))
      } else {
        ps.push(self.pattern())
      }
      if !self.accept(",") {
        break
      }
    }
    self.expect(")")
  }
  PCon(pos, name, impl_ps, ps)
}

///|
/// `p | q`, `p as x` (`as` binds loosest).
fn Parser::pattern(self : Parser) -> Pat raise ParseError {
  let mut p = self.pattern_atom()
  while self.at("|") {
    let pos = self.pos()
    ignore(self.advance())
    p = POr(pos, p, self.pattern_atom())
  }
  while self.at("as") {
    let pos = self.pos()
    ignore(self.advance())
    p = PAs(pos, p, self.ident())
  }
  p
}

///|
fn Parser::pattern_atom(self : Parser) -> Pat raise ParseError {
  let pos = self.pos()
  let p = self.pattern_atom1()
  // `lo..=hi`, `lo..<hi`
  if self.at("..=") || self.at("..<") {
    let incl = self.at("..=")
    ignore(self.advance())
    let bound = (q : Pat) => {
      match q {
        PLit(_, l) => Some(Some(l))
        PWild(_) => Some(None)
        _ => None
      }
    }
    let lo = match bound(p) {
      Some(l) => l
      None => raise ParseError(p.pos(), "a range pattern is between literals")
    }
    let q = self.pattern_atom1()
    let hi = match bound(q) {
      Some(l) => l
      None => raise ParseError(q.pos(), "a range pattern is between literals")
    }
    return PRange(pos, lo, hi, incl)
  }
  p
}

///|
fn Parser::pattern_atom1(self : Parser) -> Pat raise ParseError {
  let t = self.peek()
  let pos = t.pos
  match t.tok {
    // `{ x, y: p, .. }`
    TSym("{") => {
      ignore(self.advance())
      let fields : Array[(String, Pat)] = []
      let mut open = false
      while !self.at("}") {
        if self.accept("..") {
          open = true
          ignore(self.accept(","))
          break
        }
        let fpos = self.pos()
        let f = self.ident()
        let p = if self.accept(":") { self.pattern() } else { PVar(fpos, f) }
        fields.push((f, p))
        if !self.accept(",") {
          break
        }
      }
      self.expect("}")
      PStruct(pos, fields, open)
    }
    // `[p, q, ..rest, r]`
    TSym("[") => {
      ignore(self.advance())
      let before : Array[Pat] = []
      let after : Array[Pat] = []
      let mut rest : String?? = None
      while !self.at("]") {
        let dpos = self.pos()
        if self.accept("..") {
          if rest is Some(_) {
            raise ParseError(dpos, "an array pattern has at most one `..`")
          }
          rest = if self.is_ident() {
            Some(Some(self.ident()))
          } else {
            Some(None)
          }
        } else if rest is Some(_) {
          after.push(self.pattern())
        } else {
          before.push(self.pattern())
        }
        if !self.accept(",") {
          break
        }
      }
      self.expect("]")
      PArray(pos, before, rest, after)
    }
    TSym("_") => {
      ignore(self.advance())
      PWild(pos)
    }
    TInt(n) => {
      ignore(self.advance())
      PLit(pos, LInt(n))
    }
    TLit(l) => {
      ignore(self.advance())
      PLit(pos, l)
    }
    TDouble(d) => {
      ignore(self.advance())
      PLit(pos, LDouble(d))
    }
    TSym("-") => {
      ignore(self.advance())
      match self.peek().tok {
        TInt(n) => {
          ignore(self.advance())
          PLit(pos, LInt(-n))
        }
        TLit(LInt64(n)) => {
          ignore(self.advance())
          PLit(pos, LInt64(-n))
        }
        TDouble(d) => {
          ignore(self.advance())
          PLit(pos, LDouble(-d))
        }
        TLit(LFloat(f)) => {
          ignore(self.advance())
          PLit(pos, LFloat(-f))
        }
        _ => self.fail("expected a number")
      }
    }
    TStr([SPStr(s)]) => {
      ignore(self.advance())
      PLit(pos, LStr(s))
    }
    TChar(c) => {
      ignore(self.advance())
      PLit(pos, LChar(c))
    }
    TSym("true") => {
      ignore(self.advance())
      PLit(pos, LBool(true))
    }
    TSym("false") => {
      ignore(self.advance())
      PLit(pos, LBool(false))
    }
    TSym("@") => {
      // `@pkg.Type::Ctor(..)`: a constructor of an imported type
      ignore(self.advance())
      let pkg = self.pkg_name()
      self.expect(".")
      let mut name = "@" + pkg + "." + self.ident()
      while self.at("::") {
        ignore(self.advance())
        name = name + "::" + self.ident()
      }
      self.con_pattern_args(pos, name)
    }
    TSym("(") => {
      ignore(self.advance())
      let ps : Array[Pat] = []
      let mut trailing = false
      while !self.at(")") {
        ps.push(self.pattern())
        trailing = false
        if !self.accept(",") {
          break
        }
        trailing = true
      }
      self.expect(")")
      if ps.length() == 0 {
        PLit(pos, LUnit)
      } else if ps.length() == 1 && !trailing {
        ps[0]
      } else {
        PTuple(pos, ps)
      }
    }
    TIdent(x) => {
      ignore(self.advance())
      let mut name = x
      while self.at("::") {
        ignore(self.advance())
        name = name + "::" + self.ident()
      }
      if !is_upper(x) && !name.contains("::") {
        return PVar(pos, name)
      }
      self.con_pattern_args(pos, name)
    }
    _ => self.fail("expected a pattern")
  }
}

// ---------------------------------------------------------------------------
// Statements

///|
fn Parser::stmt(self : Parser) -> Stmt raise ParseError {
  let pos = self.pos()
  if self.accept("let") {
    if self.accept("mut") {
      let name = self.ident()
      let ty = if self.accept(":") { Some(self.expr()) } else { None }
      self.expect("=")
      return SLetMut(pos, name, ty, self.expr())
    }
    let pat = self.pattern()
    if self.accept("<-") {
      return SLetBind(pos, pat, self.expr())
    }
    let ty = if self.accept(":") { Some(self.expr()) } else { None }
    self.expect("=")
    return SLet(pos, pat, ty, self.expr())
  }
  if self.at("fn") && (self.peek_at(1).tok is TIdent(_) || self.at_k(1, "[")) {
    ignore(self.advance())
    return SFn(pos, self.local_fn(pos, false))
  }
  if self.at("async") &&
    self.at_k(1, "fn") &&
    (self.peek_at(2).tok is TIdent(_) || self.at_k(2, "[")) {
    ignore(self.advance())
    ignore(self.advance())
    return SFn(pos, self.local_fn(pos, true))
  }
  if self.accept("defer") {
    return SDefer(pos, self.expr())
  }
  if self.accept("guard") {
    let c = self.cond_expr()
    let e = if self.accept("else") { Some(self.block()) } else { None }
    return SGuard(pos, c, e)
  }
  if self.at("while") || self.at("for") {
    return self.loop_stmt(pos, None)
  }
  if self.at_labelled_loop() && !self.at_k(3, "loop") {
    let label = self.loop_label()
    return self.loop_stmt(pos, Some(label))
  }
  let e = self.expr()
  for op in ["=", "+=", "-=", "*=", "/="] {
    if self.at(op) {
      ignore(self.advance())
      return SAssign(pos, e, op, self.expr())
    }
  }
  SExpr(pos, e)
}

///|
/// Is a loop with a label next, `label~: for ..`?
fn Parser::at_labelled_loop(self : Parser) -> Bool {
  self.is_ident() &&
  self.at_k(1, "~") &&
  self.at_k(2, ":") &&
  (self.at_k(3, "for") || self.at_k(3, "while") || self.at_k(3, "loop"))
}

///|
/// `label~:` before a loop.
fn Parser::loop_label(self : Parser) -> String raise ParseError {
  let label = self.ident()
  self.expect("~")
  self.expect(":")
  label
}

///|
/// `label~` after `break` or `continue`.
fn Parser::label_ref(self : Parser) -> String? raise ParseError {
  if self.is_ident() && self.at_k(1, "~") && !self.peek().nl {
    let l = self.ident()
    ignore(self.advance())
    Some(l)
  } else {
    None
  }
}

///|
/// `loop a, b { p, q => ... }`
fn Parser::loop_expr(
  self : Parser,
  pos : Pos,
  label : String?,
) -> Expr raise ParseError {
  self.expect("loop")
  let args = [self.expr()]
  while self.accept(",") {
    args.push(self.expr())
  }
  self.expect("{")
  let arms : Array[Arm] = []
  while !self.at("}") {
    if self.accept(";") {
      continue
    }
    let apos = self.pos()
    let ps = [self.pattern()]
    while self.accept(",") {
      ps.push(self.pattern())
    }
    let pat = if ps.length() == 1 { ps[0] } else { PTuple(apos, ps) }
    let cond = if self.accept("if") { Some(self.guard_expr()) } else { None }
    self.expect("=>")
    let rhs = if self.at("{") && !self.is_struct_literal() {
      self.block()
    } else {
      self.expr()
    }
    arms.push({ pos: apos, pat, cond, rhs: Some(rhs), })
    if !self.at("}") {
      self.end_stmt()
    }
  }
  self.expect("}")
  ELoop(pos, label, args, arms)
}

///|
/// A `while` or `for` loop, with its label and `nobreak` block.
fn Parser::loop_stmt(
  self : Parser,
  pos : Pos,
  label : String?,
) -> Stmt raise ParseError {
  let s = self.plain_loop(pos)
  // `nobreak { e }` (older MoonBit: `else { e }`)
  let no_break = if self.at("else") ||
    (self.peek().tok == TIdent("nobreak") && self.at_k(1, "{")) {
    ignore(self.advance())
    Some(self.block())
  } else {
    None
  }
  match (label, no_break) {
    (None, None) => s
    _ => SLoopX(pos, label, s, no_break)
  }
}

///|
fn Parser::plain_loop(self : Parser, pos : Pos) -> Stmt raise ParseError {
  if self.accept("while") {
    let c = self.cond_expr()
    return SWhile(pos, c, self.block())
  }
  self.expect("for")
  // `for x in e`, `for i, x in e`
  if self.is_ident() && (self.at_k(1, "in") || self.at_k(1, ",")) {
    let xs = [self.ident()]
    if self.accept(",") {
      xs.push(self.ident())
    }
    self.expect("in")
    let e = self.cond_expr()
    return SForIn(pos, xs, e, self.block())
  }
  let inits : Array[(String, Expr)] = []
  while !self.at(";") {
    let x = self.ident()
    self.expect("=")
    inits.push((x, self.expr()))
    if !self.accept(",") {
      break
    }
  }
  self.expect(";")
  let cond = if self.at(";") { None } else { Some(self.expr()) }
  self.expect(";")
  let updates : Array[(String, Expr)] = []
  while !self.at("{") {
    let x = self.ident()
    self.expect("=")
    updates.push((x, self.expr()))
    if !self.accept(",") {
      break
    }
  }
  SFor(pos, inits, cond, updates, self.block())
}

// ---------------------------------------------------------------------------
// Tactics

///|
fn Parser::tactics(self : Parser) -> Array[Tactic] raise ParseError {
  self.expect("{")
  let ts : Array[Tactic] = []
  while !self.at("}") {
    if self.accept(";") {
      continue
    }
    let pos = self.pos()
    let name = self.ident()
    let t = match name {
      "intros" | "intro" => {
        let xs : Array[String] = []
        while !self.at_stmt_end() {
          xs.push(if self.accept("_") { "_" } else { self.ident() })
        }
        TIntros(pos, xs)
      }
      "exact" => TExact(pos, self.expr())
      "rfl" => TRfl(pos)
      "destruct" | "cases" => TDestruct(pos, self.ident())
      "rewrite" | "rw" => {
        let rev = self.accept("<-")
        TRewrite(pos, self.expr(), rev)
      }
      "apply" => TApply(pos, self.expr())
      "unfold" => TUnfold(pos, self.unfold_names())
      "assume" | "have" => {
        let x = self.ident()
        self.expect(":")
        TAssume(pos, x, self.expr())
      }
      _ => raise ParseError(pos, "unknown tactic '" + name + "'")
    }
    ts.push(t)
    if !self.at("}") {
      self.end_stmt()
    }
  }
  self.expect("}")
  ts
}

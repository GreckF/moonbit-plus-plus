///|
/// Compiling cubical type theory. Programs without transport are ordinary
/// ones (`@tt.with_plain_globals`). In the others (`kan` is set) types are
/// values: nothing that a type mentions is erased when transport or
/// composition uses that type (see erase.mbt), a datatype is a description of
/// its constructors (`KanData`), and the runtime of cubical_runtime.mbt
/// computes on them.
let kan : Ref[Bool] = Ref(false)

///|
/// Compile (`f`) with types as values, if the program needs them.
fn[T] in_mode(f : () -> T raise?) -> T raise? {
  if @tt.compiles_transport() {
    kan.val = true
    defer {
      kan.val = false
    }
    f()
  } else {
    @tt.with_plain_globals(f)
  }
}

///|
/// The output file of the cubical runtime.
let kan_file : String = "mbtpp_cubical.mbt"

///|
fn is_kan_prim(n : String) -> Bool {
  kan.val && n.has_prefix("%") && @tt.is_cubical_prim(n)
}

///|
/// Which arguments of a primitive the runtime uses (the others are types and
/// ends of paths that it does not need).
fn kan_arg_used(p : String, k : Int32) -> Bool {
  match p {
    "%papp" | "%plam" | "%outS" => k >= 3
    "%glue" => k == 1 || k >= 4
    "%unglue" => k == 1 || k >= 3
    "%inS" | "%conarg" => k >= 2
    _ => true
  }
}

///|
/// A primitive applied to all its arguments.
fn kan_prim(p : String, a : Array[String]) -> String {
  match (p, a) {
    ("%i0", []) => "kan_i0"
    ("%i1", []) => "kan_i1"
    ("%one", []) => "VUnit"
    ("%nil", _) => "apply(kan_system([]), VUnit)"
    ("%imin", [x, y]) => "kan_min(\{x}, \{y})"
    ("%imax", [x, y]) => "kan_max(\{x}, \{y})"
    ("%ineg", [x]) => "kan_neg(\{x})"
    ("%plam", [_, _, _, f]) => f
    ("%papp", [_, _, _, f, r]) => "apply(\{f}, \{r})"
    ("%sys", [phi, u, rest, o]) => "apply(kan_sys(\{phi}, \{u}, \{rest}), \{o})"
    ("%transp", [l, phi, x]) => "kan_transp(kan_line(\{l}), \{phi}, \{x})"
    ("%transpX", [l, phi, x]) => "kan_transp_x(kan_line(\{l}), \{phi}, \{x})"
    ("%transpP", [l, phi, x]) => "kan_transp_p(kan_line(\{l}), \{phi}, \{x})"
    ("%hcomp", [ty, phi, u, x]) =>
      "kan_hcomp(\{ty}, kan_tube(\{phi}, \{u}), \{x})"
    ("%comp", [l, phi, u, x]) =>
      "kan_comp(kan_line(\{l}), kan_tube(\{phi}, \{u}), \{x})"
    ("%Glue", [x, phi, t, e]) => "kan_glue_ty(\{x}, \{phi}, \{t}, \{e})"
    ("%glue", [_, phi, _, _, t, x]) => "kan_glue(\{phi}, \{t}, \{x})"
    ("%unglue", [_, phi, _, e, g]) => "kan_unglue(\{phi}, \{e}, kan_view(\{g}))"
    ("%inS", [_, _, x]) => x
    ("%outS", [_, _, _, x]) => x
    _ => "rt_fail(\"unsupported: \{p}\")"
  }
}

///|
/// The application of a cubical primitive, or of a datatype (as a type).
fn Gen::kan_app(
  self : Gen,
  env : Array[Local],
  n : String,
  args : Array[@tt.Tm],
) -> String? {
  let codes = (k : Int32) => {
    Array::makei(k, j => {
      if kan_arg_used(n, j) {
        self.tm(env, args[j])
      } else {
        "VType"
      }
    })
  }
  let rest = (c : String, k : Int32) => {
    Some(apply_rest(c, args[k:].to_owned().map(a => self.tm(env, a))))
  }
  match (@tt.globals.get(n), n, args) {
    (Some({ kind: GData(_), .. }), _, _) if n.has_prefix("%") && n != "%PathP" =>
      Some("KPoint")
    (_, "%PathP", [l, x, y]) => {
      let c = [l, x, y].map(a => self.tm(env, a)).join(", ")
      Some("kan_path(" + c + ")")
    }
    (Some({ kind: GData(di), .. }), _, _) => {
      let k = di.nparams + di.nindices
      if n == "%PathP" || args.length() < k {
        return None
      }
      rest("KData(" + self.kan_desc(n) + ", [" + codes(k).join(", ") + "])", k)
    }
    (Some({ kind: GPrim(_, _), .. }), "%sys", [phi, u, r]) => {
      let c = [phi, u, r].map(a => self.tm(env, a)).join(", ")
      Some("kan_sys(" + c + ")")
    }
    (_, "%nil", []) => Some("kan_system([])")
    // an argument of a constructor (its number counts the parameters)
    (_, "%conarg", [Lit(LStr(c)), Lit(LInt(k)), x, ..]) =>
      rest(
        match @tt.con_info(c) {
          Some(ci) => "kan_point(\{k - ci.nparams}, " + self.tm(env, x) + ")"
          None => "kan_elem(\{k}, " + self.tm(env, x) + ")"
        },
        3,
      )
    (Some({ kind: GPrim(_, k), .. }), _, _) if is_kan_prim(n) &&
      args.length() >= k =>
      match @tt.code_case(n) {
        Some(ci) => rest(self.kan_match(env, ci, args), k)
        None => rest(kan_prim(n, codes(k)), k)
      }
    _ => None
  }
}

///|
/// The description of a datatype.
fn Gen::kan_desc(self : Gen, d : String) -> String {
  match @tt.data_info(d) {
    Some(di) if di.builtin => "kan_builtin(" + d.escape() + ", \{di.nparams})"
    _ => self.gid(d) + "_d()"
  }
}

///|
/// The terms `f(b)` of the binders of a type (after the first `skip`), and of
/// its result; the variables are `ps[k]` and `xs[k]`.
fn Gen::kan_tele(
  self : Gen,
  n : String,
  nparams : Int32,
  nargs : Int32,
) -> (String, Array[Local], @tt.Tm) {
  let tl = @tt.code_tele(n)
  let mut env : Array[Local] = []
  let mut t = @tt.globals.get(n).unwrap().ty
  let tys = StringBuilder()
  for k = 0; k < nparams + nargs; k = k + 1 {
    guard t is Pi(_, _, _, a, b) else { break }
    if k < nparams {
      env = push_local(env, LVar("ps[\{k}]"))
    } else {
      tys.write_string("\{k - nparams} => (" + self.tm(env, a) + ")\n")
      env = push_local(env, LVar("xs[\{k - nparams}]"))
    }
    t = b
  }
  let uses = tl.uses.map(u => "[" + u.map(j => j.to_string()).join(", ") + "]")
  let code = if nargs == 0 {
    "kan_no_tele"
  } else {
    "{ moves: [" +
    tl.moves.map(m => m.to_string()).join(", ") +
    "], uses: [" +
    uses.join(", ") +
    "], ty: (k, ps, xs) => match k {\n" +
    tys.to_string() +
    "_ => KPoint\n} }"
  }
  (code, env, t)
}

///|
/// The definition of the description of a datatype.
fn Gen::kan_data(self : Gen, d : String, id : String) -> String {
  let di = @tt.data_info(d).unwrap()
  let (indices, _, _) = self.kan_tele(d, di.nparams, di.nindices)
  let cons = di.cons.map(c => {
    let ci = @tt.con_info(c).unwrap()
    let (tele, env, res) = self.kan_tele(c, ci.nparams, ci.nargs)
    let (_, args) = flatten_app(res)
    let result = args[ci.nparams:].to_owned().map(a => self.tm(env, a))
    let xs = Array::makei(ci.nargs, k => "xs[\{k}]")
    let faces = match @tt.path_con_faces(c) {
      Some(fs) => self.kan_faces(env, fs)
      None => "[]"
    }
    "{ name: " +
    c.escape() +
    ", tele: " +
    tele +
    ", result_moves: \{@tt.code_tele(c).result_moves}, result: (ps, xs) => [" +
    result.join(", ") +
    "], faces: (ps, xs) => " +
    faces +
    ", make: xs => value_id(" +
    self.kan_plain_con(c, xs) +
    ") }"
  })
  (
    $|
    $|fn \{id}_d() -> KanData {
    $|  {
    $|    name: \{d.escape()},
    $|    nparams: \{di.nparams},
    $|    nindices: \{di.nindices},
    $|    builtin: false,
    $|    special: \{@tt.is_special(d)},
    $|    indices: \{indices},
    $|    cons: () => [\{cons.join(",\n")}],
    $|  }
    $|}
    $|
  )
}

///|
/// The boundary of a path constructor, under the locals `env`.
fn Gen::kan_faces(
  self : Gen,
  env : Array[Local],
  fs : Array[(@tt.Tm, @tt.Tm)],
) -> String {
  "[" +
  fs
  .map(f => {
    "(" + self.tm(env, f.0) + ", () => value_id(" + self.tm(env, f.1) + "))"
  })
  .join(", ") +
  "]"
}

///|
/// A constructor applied to its own arguments, without its boundary.
fn Gen::kan_plain_con(self : Gen, c : String, xs : Array[String]) -> String {
  match self.nat_con(c) {
    Some((nl, true)) => "VNat(as_nat(" + xs[nl.field] + ") + 1N)"
    Some(_) => "VNat(0N)"
    None => self.con_code(c, xs)
  }
}

///|
/// A path constructor applied to its parameters and arguments (codes that can
/// be repeated).
fn Gen::kan_path_con(
  self : Gen,
  c : String,
  fs : Array[(@tt.Tm, @tt.Tm)],
  xs : Array[String],
) -> String {
  let np = @tt.con_info(c).unwrap().nparams
  "kan_hit(" +
  self.kan_faces(xs.map(x => LVar(x)), fs) +
  ", " +
  self.kan_plain_con(c, xs[np:].to_owned()) +
  ")"
}

///|
fn Gen::kan_idx(self : Gen, p : @tt.CodeIdx) -> String {
  match p {
    XVar => "KVar"
    XAny => "KAny"
    XLit(l) => "KLit(" + lit_code(l) + ")"
    XCon(c, ps) =>
      match self.nat_con(c) {
        Some((nl, true)) => "KSucc(" + self.kan_idx(ps[nl.field]) + ")"
        Some(_) => "KZero"
        None =>
          "KCon(" +
          c.escape() +
          ", [" +
          ps.map(q => self.kan_idx(q)).join(", ") +
          "])"
      }
  }
}

///|
/// A match on a datatype with indices or path constructors: the branches are
/// a native match on the constructor, and `kan_case` of the runtime does what
/// remains.
fn Gen::kan_match(
  self : Gen,
  env : Array[Local],
  ci : @tt.CodeCase,
  args : Array[@tt.Tm],
) -> String {
  let first = 1 + ci.ndeps
  let vars = first + ci.cons.length()
  let code = (j : Int32) => self.tm(env, args[j])
  let list = (from : Int32, n : Int32) => {
    "[" + Array::makei(n, j => code(from + j)).join(", ") + "]"
  }
  let (ys, x, c, zs) = (
    self.name("ys"),
    self.name("x"),
    self.name("c"),
    self.name("zs"),
  )
  let common : Array[Local] = []
  for j = 0; j < ci.nvars; j = j + 1 {
    common.push(LVar("\{ys}[\{j}]"))
  }
  common.push(LVar(x))
  for j = 0; j < ci.ndeps; j = j + 1 {
    common.push(LVar("\{zs}[\{j}]"))
  }
  let branches = StringBuilder()
  branches.write_string("match \{c} {\n")
  for k = 0; k < ci.cons.length(); k = k + 1 {
    let con = ci.cons[k]
    let n = @tt.con_info(con).map(i => i.nargs).unwrap_or(0)
    let names : Array[Local] = []
    let conds : Array[String] = []
    let pat = self.native_pat(
      CPCon(con, Array::makei(n, _ => CPVar("a"))),
      names,
      conds,
    )
    // the slots: the constructor, then its arguments
    let locals = common.copy()
    for a in names[1:] {
      locals.push(a)
    }
    let body = self.kan_branch(env, args[first + k], locals)
    let when = if conds.is_empty() { "" } else { " if " + conds.join(" && ") }
    branches.write_string(
      resolve_bindings(pat, body + when) + when + " => (" + body + ")\n",
    )
    // an equality that is an axiom holds for closed values
    if ci.cons.length() == 1 && n == 0 {
      branches.write_string("VType => (" + body + ")\n")
    }
  }
  branches.write_string("_ => rt_fail(\"no match for \" + show_value(\{c}))\n}")
  let np = @tt.data_info(ci.data).map(d => d.nparams).unwrap_or(0)
  // a type: a function of `ys`, `x` and the first `n` of `zs`, computed when
  // it uses them
  let ty = (k : Int32, n : Int32) => {
    let locals = common[:ci.nvars + 1 + n]
      .to_owned()
      .mapi((j, _) => {
        LVar(
          if j < ci.nvars {
            "\{ys}(\{j})"
          } else if j == ci.nvars {
            "\{x}()"
          } else {
            "\{zs}(\{j - ci.nvars - 1})"
          },
        )
      })
    "(\{ys}, \{x}, \{zs}) => value_id(" +
    self.kan_branch(env, args[k], locals) +
    ")"
  }
  "kan_case({ nparams: \{np}, idx: [" +
  ci.idx.map(p => self.kan_idx(p)).join(", ") +
  "], fixed: \{ci.const_motive}, motive: " +
  ty(0, ci.ndeps) +
  ", deps: [" +
  Array::makei(ci.ndeps, k => ty(1 + k, k)).join(", ") +
  "], branch: (\{ys}, \{x}, \{c}, \{zs}) => " +
  branches.to_string() +
  " }, " +
  list(vars, ci.nvars) +
  ", " +
  code(vars + ci.nvars) +
  ", " +
  list(vars + ci.nvars + 1, ci.ndeps) +
  ")"
}

///|
/// `b` applied to locals.
fn Gen::kan_branch(
  self : Gen,
  env : Array[Local],
  b : @tt.Tm,
  locals : Array[Local],
) -> String {
  let mut e = env
  let mut t = b
  let mut k = 0
  while k < locals.length() && t is Lam(_, _, _, b2) {
    e = push_local(e, locals[k])
    t = b2
    k = k + 1
  }
  apply_rest(self.tm(e, t), locals[k:].to_owned().map(local_code))
}

///|
/// A match that is not an eliminator, on `code`: values made on a face that
/// became true are what they are there.
fn kan_scrutinee(code : String, k : Int32, cls : Array[@tt.Clause]) -> String {
  fn depth(p : @tt.CPat) -> Int32 {
    match p {
      CPVar(_) | CPWild => 0
      CPLit(_) => 1
      CPCon(_, ps) => ps.iter().fold(init=0, (n, q) => int_max(n, depth(q))) + 1
    }
  }

  let n = cls.iter().fold(init=0, (n, cl) => int_max(n, depth(cl.pats[k])))
  let special = cls
    .iter()
    .any(cl => {
      cl.pats[k] is CPCon(c, _) &&
      @tt.con_info(c) is Some(ci) &&
      @tt.is_special(ci.data)
    })
  if n == 0 {
    code
  } else if special {
    "kan_effects(\{code})"
  } else {
    "kan_view_in(\{code}, \{n})"
  }
}

///|
/// The runtime of cubical type theory with what it uses of the Prelude.
fn Gen::kan_runtime(self : Gen) -> String {
  let (fiber, mk, line) = if @tt.has_equivalences() {
    (
      "KData(\{self.kan_desc("Fiber")}, [a, b, f, y])",
      self.con_code("Fiber::mk", ["p", "q"]),
      self.gid(@tt.prelude_fn("Equiv::from_line")) + "(l)",
    )
  } else {
    let no = "abort(\"the composition of types needs the equivalences of the Prelude, which this package replaces\")"
    (no, no, no)
  }
  (
    $|\{kan_src}
    $|
    $|// ---- the Prelude ---------------------------------------------------------------
    $|
    $|///|
    $|fn kan_fiber(a : Value, b : Value, f : Value, y : Value) -> Value {
    $|  \{fiber}
    $|}
    $|
    $|///|
    $|fn kan_fiber_mk(p : Value, q : Value) -> Value {
    $|  \{mk}
    $|}
    $|
    $|///|
    $|fn kan_from_line(l : Value) -> Value raise {
    $|  \{line}
    $|}
    $|
  )
}

///|
fn int_max(a : Int32, b : Int32) -> Int32 {
  if a > b {
    a
  } else {
    b
  }
}

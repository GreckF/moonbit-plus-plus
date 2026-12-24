///|
/// The interface of a MoonBit++ package that a safe package imports, against
/// its source (doc/mbtpp/safe.md). An `.mbti` file says less than the source,
/// or something else: it may be out of date, and `moon info` makes it from the
/// compiled program, where the proofs that a function takes, or that a struct
/// holds, are erased. For the importer,
///
///   pub fn f(x : Int, h : 0 === 1) -> Void
///
/// would be a function `(Int) -> Void`. So a safe package only gets the items
/// that have the same type in the source.

///|
/// For each declaration and each `impl` of an interface (in the order of
/// `@parser.parse_mbti`), why it is not what the source says (`None`: it is).
pub(all) struct Checked {
  decls : Array[String?]
  impls : Array[String?]
  /// For each declaration, and each name of `mentioned_types`: may one who
  /// does not know its definition take it for an abstract type?
  abstract_ok : Array[Array[Bool]]
}

///|
/// The items that safe packages do not import, with the reasons, for the
/// errors. Cleared by `check_package` after the prelude, not by `setup`.
let unchecked_items : Map[String, String] = Map([])

///|
/// Compare the interface `im` with the package just checked, which is its
/// source; `imports` are the imports of that package.
pub fn check_interface(im : Import, imports : Array[Import]) -> Checked {
  let aliases : Map[String, String] = Map([])
  for i in imports {
    aliases.set(i.path, i.pkg_alias)
  }
  let r = @parser.parse_mbti(im.mbti, im.pkg_alias, im.path, aliases, prefix="")
  // the names that the interface gives to types
  for d in r.decls {
    if d is DDef(p, n, bs, ty, body) && !globals.contains(n) {
      elab_def_sig(p, n, bs, ty, body) catch {
        _ => continue
      }
      elab_def_body(p, n, body) catch {
        _ => globals.remove(n)
      }
    }
  }
  // the types of the interface
  let types : Map[String, Bool] = Map([])
  for d in r.decls {
    match d.inner() {
      DEnum({ name, .. })
      | DStruct({ name, .. })
      | DTrait({ name, .. })
      | DOpaque(_, name, _)
      | DDef(_, name, _, _, _) => types.set(name, true)
      _ => ()
    }
  }
  let why = (f : () -> String? raise ElabError) => {
    f() catch {
      ElabError(_, msg) => Some(msg)
    }
  }
  let decls = r.decls.mapi((k, d) => {
    why(() => {
      let x = "%i" + k.to_string()
      match interface_problem(d.inner(), x) {
        None => private_name(x, types)
        w => w
      }
    })
  })
  let impls = r.impls.mapi((k, i) => {
    why(() => {
      let x = "%impl" + k.to_string()
      match interface_impl_problem(i, x) {
        None => private_name(x, types)
        w => w
      }
    })
  })
  // the elaborator does not compare universe levels
  if checks.val.universes {
    in_kernel(() => {
      for k, d in r.decls {
        if decls[k] is None {
          decls[k] = why(() => level_problem(d.inner(), "%i" + k.to_string()))
        }
      }
      for k, i in r.impls {
        if impls[k] is None {
          let n = "impl$" + i.trait_name + "$" + impl_head(i.for_ty)
          impls[k] = why(() => level_problem_fn("%impl" + k.to_string(), n))
        }
      }
    }) catch {
      ElabError(_, msg) => {
        for k in 0..<decls.length() {
          decls[k] = Some(decls[k].unwrap_or(msg))
        }
        for k in 0..<impls.length() {
          impls[k] = Some(impls[k].unwrap_or(msg))
        }
      }
    }
  }
  let abstract_ok = r.decls.map(d => {
    let arities = @parser.decl_type_names(d)
    mentioned_types(d).map(n => {
      match (arities.get(n), globals.get(n)) {
        (Some(k), Some(g)) => k == type_arity(n) && is_plain_type(g, k)
        // a trait
        _ => false
      }
    })
  })
  { decls, impls, abstract_ok, }
}

///|
/// The item `x` of the interface was elaborated with the names of the source.
/// If it mentions one that is not in `types`, those that the interface
/// declares, then the importer does not know it, or takes it for another (of
/// the Prelude).
fn private_name(x : String, types : Map[String, Bool]) -> String? {
  let found : Map[String, Bool] = Map([])
  fn go(t : Tm) -> Unit {
    if t is Global(n) {
      let base = match n.find("::") {
        Some(k) => n.unsafe_substring(start=0, end=k)
        None => n
      }
      // (an instance is searched for by its type)
      if is_user_def(n) &&
        !n.has_prefix("impl$") &&
        !n.has_prefix("%i") &&
        !types.contains(base) {
        found.set(n, true)
      }
    } else {
      ignore(
        tm_map(t, x => {
          go(x)
          x
        }),
      )
    }
  }

  guard globals.get(x) is Some(g) else { return None }
  go(zonk(0, g.ty))
  match g.kind {
    GData(di) =>
      for c in di.cons {
        if globals.get(c) is Some(g) {
          go(zonk(0, g.ty))
        }
      }
    GFunc(Some(b), _, _) => go(zonk(0, b))
    _ => ()
  }
  match found.keys().to_array() {
    [] => None
    [n, ..] =>
      Some("it mentions " + n + ", which is not a type of the interface")
  }
}

///|
/// Why the levels of the declaration `d` of the interface, elaborated under
/// the name `x`, are not those of the source, as the kernel finds them.
fn level_problem(d : @parser.Decl, x : String) -> String? raise ElabError {
  match d {
    DFn(fd) => level_problem_fn(x, fd.name)
    DDef(_, n, _, _, _) => {
      k_signature(x, with_body=true)
      k_body(x)
      level_problem_fn(x, n, body=true)
    }
    DEnum(ed) => level_problem_data(x, ed.name)
    DStruct(sd) => level_problem_data(x, sd.name)
    DTrait(td) => level_problem_data(x, td.name)
    // (see `interface_problem`)
    _ => None
  }
}

///|
/// Is the type of `x` an instance of that of `n`?
fn level_problem_fn(
  x : String,
  n : String,
  body~ : Bool = false,
) -> String? raise ElabError {
  k_signature(x)
  k_signature(n)
  let (e, g) = (kentries[x], kentries[n])
  let shown = if body && g.body is Some(b) { b } else { g.ty }
  let other = "in its source, " +
    (if body { "it is " } else { "its type is " }) +
    show_tm([], shown)
  let from = level_goals.length()
  let first = metas.length()
  let ls = g.levels.map(_ => fresh_level())
  let same = (a : Tm, b : Tm) => {
    k_cxt(x).unify(eval([], a), eval([], subst_levels(b, g.levels, ls)))
  }
  try {
    same(e.ty, g.ty)
    if body {
      guard (e.body, g.body) is (Some(a), Some(b)) else { return Some(other) }
      same(a, b)
    }
    solve_level_goals(from, first, [], None)
  } catch {
    _ => return Some(other)
  }
  None
}

///|
/// Do the datatypes `x` and `n` have the same types at the same levels? Their
/// level parameters may have other names.
fn level_problem_data(x : String, n : String) -> String? raise ElabError {
  k_signature(x)
  k_signature(n)
  let other = Some("its source has other universe levels")
  let (e, g) = (kentries[x], kentries[n])
  guard e.levels.length() == g.levels.length() &&
    (elab_data(x), elab_data(n)) is (Some(d1), Some(d2)) else {
    return other
  }
  let from = level_goals.length()
  let first = metas.length()
  let ls = g.levels.map(_ => fresh_level())
  let at = (t : Tm) => eval([], subst_levels(t, g.levels, ls))
  try {
    k_cxt(x).unify(eval([], e.ty), at(g.ty))
    for k = 0; k < d1.cons.length(); k = k + 1 {
      let (c1, c2) = (d1.cons[k], d2.cons[k])
      guard elab_globals[c1].kind is GCon(ci) else { continue }
      if !same_fields(
          eval([], kentries[c1].ty),
          at(kentries[c2].ty),
          ci.nparams + ci.nargs,
        ) {
        return other
      }
    }
    solve_level_goals(from, first, [], None)
  } catch {
    _ => return other
  }
  let seen : Array[Level] = []
  for l in ls {
    let l = l.resolve()
    guard l is LMax(0, [(LParam(_), 0)]) && !seen.contains(l) else {
      return other
    }
    seen.push(l)
  }
  None
}

///|
fn elab_data(n : String) -> DataInfo? {
  match elab_globals.get(n) {
    Some({ kind: GData(di), .. }) => Some(di)
    _ => None
  }
}

///|
/// Why the declaration `d` of the interface is not what the source says. It
/// is elaborated under the name `x`, with the names of the source, and the
/// types are compared.
fn interface_problem(d : @parser.Decl, x : String) -> String? raise ElabError {
  let not_defined = Some("its source does not define it")
  match d {
    DFn(fd) => {
      guard globals.get(fd.name) is Some(g) else { return not_defined }
      elab_fn_sig({ ..fd, name: x, })
      if same_type(globals[x].vty, g.vty) {
        None
      } else {
        Some("in its source, its type is " + show_tm([], g.ty))
      }
    }
    // nothing is known of the values of an abstract type, but the importer
    // takes it for a type of this kind, in the first universe
    DOpaque(_, n, k) => {
      guard globals.get(n) is Some(g) else { return not_defined }
      if is_plain_type(g, k) {
        None
      } else {
        Some("in its source, its type is " + show_tm([], kernel_type(g)))
      }
    }
    DDef(p, n, bs, ty, body) => {
      guard globals.get(n) is Some(_) else { return not_defined }
      elab_def_sig(p, x, bs, ty, body)
      elab_def_body(p, x, body)
      if same_type(global_val(x), global_val(n)) {
        None
      } else {
        Some("its source defines it as another type")
      }
    }
    DEnum(ed) => {
      elab_enum({ ..ed, name: x, })
      for c in ed.cons {
        elab_con(x, c, ed.is_error)
      }
      same_data(x, ed.name)
    }
    DStruct(sd) => {
      elab_struct_decl({ ..sd, name: x, })
      if sd.fields
        .iter()
        .any(f => {
          mut_fields.contains(x + "::" + f.1) !=
          mut_fields.contains(sd.name + "::" + f.1)
        }) {
        return Some("its source has other `mut` fields")
      }
      same_data(x, sd.name)
    }
    DTrait(td) => {
      elab_trait({ ..td, name: x, })
      same_data(x, td.name)
    }
    _ => not_defined
  }
}

///|
/// The type of `g`, with the levels that the kernel found.
fn kernel_type(g : GEntry) -> Tm {
  match kentries.get(g.name) {
    Some(e) => e.ty
    None => g.ty
  }
}

///|
/// Is `g` a type with `k` implicit type parameters, in the first universe
/// when they are?
fn is_plain_type(g : GEntry, k : Int32) -> Bool {
  let mut ty = kernel_type(g)
  let params : Map[String, Bool] = Map([])
  for _ in 0..<k {
    guard ty is Pi(_, Impl, _, U(l), b) else { return false }
    if l is LMax(_, atoms) {
      for a in atoms {
        if a.0 is LParam(x) {
          params.set(x, true)
        }
      }
    }
    ty = b
  }
  match ty {
    U(LAny) => true
    U(LMax(n, atoms)) =>
      n == 0 &&
      atoms.iter().all(a => a.1 == 0 && a.0 is LParam(x) && params.contains(x))
    _ => false
  }
}

///|
fn interface_impl_problem(
  i : @parser.MbtiImpl,
  x : String,
) -> String? raise ElabError {
  let key = "impl$" + i.trait_name + "$" + impl_head(i.for_ty)
  guard globals.get(key) is Some(g) else {
    return Some("its source does not define it")
  }
  elab_impl_sig(x, {
    pos: i.pos,
    impl_params: i.params,
    trait_name: i.trait_name,
    for_ty: i.for_ty,
    meth: "",
    params: [],
    body: EVar(i.pos, "_"),
  })
  if same_type(globals[x].vty, g.vty) {
    None
  } else {
    Some("in its source, it is for " + show_tm([], g.ty))
  }
}

///|
fn same_type(a : Val, b : Val) -> Bool {
  unify([], a, b) catch {
    _ => return false
  }
  true
}

///|
/// Do the datatypes (structs, traits) `a` and `b` have the same parameters,
/// and constructors with the same names and the same fields?
fn same_data(a : String, b : String) -> String? {
  guard data_info(a) is Some(x) && data_info(b) is Some(y) else {
    return Some("its source does not define it")
  }
  if x.is_trait != y.is_trait ||
    x.is_error != y.is_error ||
    x.is_prop != y.is_prop ||
    x.nparams != y.nparams ||
    x.nindices != y.nindices ||
    x.fields != y.fields ||
    x.cons.map(short_name) != y.cons.map(short_name) ||
    !same_type(globals[a].vty, globals[b].vty) {
    return Some("its source defines it otherwise")
  }
  for k = 0; k < x.cons.length(); k = k + 1 {
    let (c1, c2) = (x.cons[k], y.cons[k])
    guard con_info(c1) is Some(i1) && con_info(c2) is Some(i2) else {
      return Some("its source defines it otherwise")
    }
    if i1.nargs != i2.nargs ||
      i1.nimpl != i2.nimpl ||
      !same_fields(globals[c1].vty, globals[c2].vty, i1.nparams + i1.nargs) {
      return Some(
        "its source has other types for " +
        (if x.fields is Some(_) { "its fields" } else { short_name(c1) }),
      )
    }
  }
  None
}

///|
/// Do the first `n` binders of two types have the same types?
fn same_fields(a : Val, b : Val, n : Int32) -> Bool {
  let mut ts : LTypes = []
  let mut a = a
  let mut b = b
  for k = 0; k < n; k = k + 1 {
    guard (force(a), force(b)) is (VPi(_, i, _, s, f), VPi(_, j, _, t, g)) &&
      i == j else {
      return false
    }
    unify(ts, s, t) catch {
      _ => return false
    }
    ts = types_push(ts, Some(s))
    a = inst(f, v_var(k))
    b = inst(g, v_var(k))
  }
  true
}

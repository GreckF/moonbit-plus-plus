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
  /// For the types that each declaration mentions: may one who does not know
  /// its definition take it for an abstract type?
  abstract_ok : Array[Map[String, Bool]]
  /// What the declarations and the impls mean in the source: their types, and
  /// those of their constructors, where the names of definitions say in which
  /// package these are (`full_name`).
  decl_types : Array[Array[Tm]]
  impl_types : Array[Array[Tm]]
}

///|
/// The items that safe packages do not import, with the reasons, for the
/// errors. Cleared by `check_package` after the prelude, not by `setup`.
let unchecked_items : Map[String, String] = Map([])

///|
/// Compare the interface `im` with the package just checked, which is its
/// source.
pub fn check_interface(im : Import) -> Checked {
  let aliases : Map[String, String] = Map([])
  for a, path in import_paths {
    aliases.set(path, a)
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
  // the types and the functions of the interface
  let types : Map[String, Bool] = Map([])
  for d in r.decls {
    match d.inner() {
      DEnum({ name, .. })
      | DStruct({ name, .. })
      | DTrait({ name, .. })
      | DOpaque(_, name, _)
      | DDef(_, name, _, _, _)
      | DFn({ name, .. }) => types.set(name, true)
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
      let x = item_name(k)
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
          decls[k] = why(() => level_problem(d.inner(), item_name(k)))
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
    let ok : Map[String, Bool] = Map([])
    for n in mentioned_types(d) {
      ok.set(
        n,
        match (arities.get(n), globals.get(n)) {
          (Some(k), Some(g)) => k == type_arity(n) && is_plain_type(g, k)
          // a trait
          _ => false
        },
      )
    }
    ok
  })
  let decl_types = r.decls.mapi((k, d) => {
    guard decls[k] is None else { return [] }
    let (ts, problem) = item_types(item_name(k), declared_name(d), im.path)
    decls[k] = problem
    ts
  })
  let impl_types = r.impls.mapi((k, i) => {
    guard impls[k] is None else { return [] }
    let n = "impl$" + i.trait_name + "$" + impl_head(i.for_ty)
    let (ts, problem) = item_types("%impl" + k.to_string(), n, im.path)
    impls[k] = problem
    ts
  })
  // (the importer has these names otherwise)
  let abstract_ok = abstract_ok.map(ok => {
    let out : Map[String, Bool] = Map([])
    for n, b in ok {
      out.set(full_name(n, im.path, is_user_def), b)
    }
    out
  })
  { decls, impls, abstract_ok, decl_types, impl_types, }
}

///|
/// The name under which the declaration `k` of an interface is elaborated.
fn item_name(k : Int32) -> String {
  "%item" + k.to_string()
}

///|
fn declared_name(d : @parser.Decl) -> String {
  match decl_global_names(d) {
    [n, ..] => n
    [] => ""
  }
}

///|
/// The path of the package that an import alias means (also for the packages
/// that the interfaces mention). Cleared by `load_imports`.
let import_paths : Map[String, String] = Map([])

///|
/// Which package the imported globals come from whose names do not say it:
/// the instances, and the methods of the types of other packages. Cleared by
/// `load_imports`.
let imported_from : Map[String, String] = Map([])

///|
/// `n` is imported from the package `path`. (`""`: it is not known which one
/// a use of `n` means.)
fn imported_name(n : String, path : String) -> Unit {
  if !n.has_prefix("@") {
    let twice = imported_from.contains(n) ||
      globals.contains(n) ||
      st.thunks.contains(n)
    imported_from.set(n, if twice { "" } else { path })
  }
}

///|
/// The name `n` of a global, as used in the package `path` (`own` says which
/// names are its own), with the path of the package that defines it:
/// `@u/lib.T::f`. An instance `impl$Tr$T` has the full names of its trait and
/// of its type, and the path. The names of the Prelude are as they are.
fn full_name(n : String, path : String, own : (String) -> Bool) -> String {
  if n.contains("$") {
    let parts = n.split("$").map(p => full_name(p.to_owned(), path, own))
    let m = parts.join("$")
    guard n.has_prefix("impl$") else { return m }
    return match imported_from.get(n) {
      Some(p) => m + "$" + p
      None => if own(n) { m + "$" + path } else { m }
    }
  }
  if n.strip_prefix("&") is Some(tr) {
    return "&" + full_name(tr.to_owned(), path, own)
  }
  if n.has_prefix("@") {
    guard n.rev_find(".") is Some(k) else { return n }
    let a = n.unsafe_substring(start=1, end=k)
    return "@" +
      import_paths.get(a).unwrap_or(a) +
      n.unsafe_substring(start=k, end=n.length())
  }
  let base = match n.find("::") {
    Some(k) => n.unsafe_substring(start=0, end=k)
    None => n
  }
  match imported_from.get(n) {
    Some(p) => "@" + p + "." + n
    None => if own(base) || own(n) { "@" + path + "." + n } else { n }
  }
}

///|
/// The converse of `full_name`, here.
fn name_here(n : String, aliases : Map[String, String]) -> String {
  if n.contains("$") {
    let parts = n
      .split("$")
      .map(p => name_here(p.to_owned(), aliases))
      .to_array()
    guard parts is ["impl", _, _, ..] else { return parts.join("$") }
    // with the path, or an instance of the Prelude
    let origin = parts[parts.length() - 1]
    let short = parts[:parts.length() - 1].join("$")
    let whole = parts.join("$")
    return if imported_from.get(short) == Some(origin) {
      short
    } else if imported_from.contains(whole) {
      // (not the one of the Prelude)
      whole + "$"
    } else {
      whole
    }
  }
  if n.strip_prefix("&") is Some(tr) {
    return "&" + name_here(tr.to_owned(), aliases)
  }
  guard n.has_prefix("@") && n.rev_find(".") is Some(k) else { return n }
  let p = n.unsafe_substring(start=1, end=k)
  let short = n.unsafe_substring(start=k + 1, end=n.length())
  if imported_from.get(short) == Some(p) {
    short
  } else {
    "@" + aliases.get(p).unwrap_or(p) + "." + short
  }
}

///|
/// The types of the global `x` (which is the item `n` of an interface), of
/// its constructors, and what it is if it is an alias; or why another package
/// cannot use it.
fn item_types(x : String, n : String, path : String) -> (Array[Tm], String?) {
  guard globals.get(x) is Some(g) else { return ([], None) }
  let out : Array[Tm] = [g.ty]
  match g.kind {
    GData(di) => {
      let boxes = di.fields
        .unwrap_or([])
        .map(f => mut_fields.contains(x + "::" + f))
      for c in di.cons {
        guard globals.get(c) is Some(g) else { continue }
        match unboxed(g.ty, di.nparams, boxes) {
          Some(t) => out.push(t)
          None =>
            return (
              [],
              Some("the type of one of its fields mentions a `mut` field"),
            )
        }
      }
    }
    GFunc(Some(b), _, _) => out.push(b)
    _ => ()
  }
  let full = (m : String) => {
    if m == x {
      full_name(n, path, is_user_def)
    } else if m.strip_prefix(x + "::") is Some(f) {
      full_name(n + "::" + f.to_owned(), path, is_user_def)
    } else {
      full_name(m, path, is_user_def)
    }
  }
  letrec rename = (t : Tm) => {
    match t {
      Global(m) => Global(full(m))
      _ => tm_map(t, rename)
    }
  }
  let ts = out.map(t => zonk(0, t))
  if ts.iter().any(has_metas) {
    return ([], Some("its type is not completely known"))
  }
  (ts.map(rename), None)
}

///|
/// The type of the constructor of a struct, where a `mut` field `x : T`,
/// which is `x : Array[T]` in the package of the struct (`boxes`), has the
/// type `T` that the other packages give it; `None` if another type mentions
/// it.
fn unboxed(t : Tm, nparams : Int32, boxes : Array[Bool]) -> Tm? {
  guard boxes.contains(true) else { return Some(t) }
  letrec go = (t : Tm, k : Int32) => {
    match t {
      Pi(x, i, g, a, b) => {
        let mut a = a
        if k >= nparams && boxes.get(k - nparams) is Some(true) {
          if a is App(Global("Array"), e, _) {
            a = e
          }
          if tm_occurs(b, 0) {
            return None
          }
        }
        go(b, k + 1).map(b => Pi(x, i, g, a, b))
      }
      _ => Some(t)
    }
  }
  go(t, 0)
}

///|
/// The items of the imported interfaces that do not mean here what they mean
/// in their package, and why. Cleared by `load_imports`.
let other_meaning : Map[String, String] = Map([])

///|
/// An interface is a text, and what a name in it means depends on where it is
/// read: a method, an instance or a trait object of the source may be
/// another one for the importer, or one of the Prelude, if the interface does
/// not mention the first one. So what the item `x` was elaborated to is
/// compared with what the source says (`types`, see `item_types`); `aliases`
/// are the import aliases of the packages.
fn check_meaning(
  x : String,
  types : Array[Tm],
  aliases : Map[String, String],
) -> Unit {
  guard globals.get(x) is Some(g) && !types.is_empty() else { return }
  letrec rename = (t : Tm) => {
    match t {
      Global(m) => Global(name_here(m, aliases))
      _ => tm_map(t, rename)
    }
  }
  let here : Array[Tm] = [g.ty]
  match g.kind {
    GData(di) =>
      for c in di.cons {
        if globals.get(c) is Some(g) {
          here.push(g.ty)
        }
      }
    // (an alias; the methods of an instance are external functions here)
    GFunc(Some(b), _, _) if types.length() > 1 => here.push(b)
    _ => ()
  }
  let same = here.length() == types.length() &&
    here
    .iter()
    .zip(types.iter())
    .all(p => same_type(eval([], p.0), eval([], rename(p.1))))
  if !same {
    let there = rename(types[0])
    other_meaning.set(
      x,
      "its interface does not say what it means in its package" +
      (if here.length() == 1 {
        ": its type there is " + show_tm([], there)
      } else {
        ""
      }),
    )
  }
}

///|
/// The definitions of the package must not use, not even through what they
/// use, an imported item that means something else (`other_meaning`).
fn check_uses_of_imports() -> Unit raise ElabError {
  guard !other_meaning.is_empty() else { return }
  for n, _ in globals {
    if !is_user_def(n) {
      continue
    }
    let seen : Map[String, Bool] = Map([(n, true)])
    let todo = [n]
    while todo.pop() is Some(m) {
      if other_meaning.get(m) is Some(why) {
        raise ElabError(
          def_pos(n),
          show_def(n) +
          " uses " +
          m +
          ", which cannot be imported: " +
          why +
          safe_hint("safe"),
        )
      }
      guard globals.get(m) is Some(g) else { continue }
      let used : Map[String, Bool] = Map([])
      collect_globals(g.ty, used)
      match g.kind {
        GFunc(Some(b), _, _) => collect_globals(b, used)
        GData(di) =>
          for c in di.cons {
            used.set(c, true)
          }
        GCon(ci) => used.set(ci.data, true)
        _ => ()
      }
      for u in used.keys() {
        if !seen.contains(u) {
          seen.set(u, true)
          todo.push(u)
        }
      }
    }
  }
}

///|
/// The item `x` of the interface was elaborated with the names of the source.
/// If it mentions one that is not in `types`, those that the interface
/// declares, then the importer does not know it. (`check_meaning` finds what
/// it takes for something else.)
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
        !n.has_prefix("%item") &&
        !n.has_prefix("%impl") &&
        !types.contains(base) &&
        !types.contains(n) {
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
    [n, ..] => Some("it mentions " + n + ", which is not in the interface")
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
      let labels = (n : String) => {
        param_labels(n).unwrap_or([]).map(l => l.map(l => l.0))
      }
      if labels(x) != labels(fd.name) {
        Some("its source has other labelled parameters")
      } else if same_type(globals[x].vty, g.vty) {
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
        let c = { ..c, ret: c.ret.map(t => with_head(t, ed.name, x)), }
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
/// The type `from[..](..)`, for the datatype `to`.
fn with_head(t : @parser.Expr, from : String, to : String) -> @parser.Expr {
  match t {
    EVar(p, n) if n == from => EVar(p, to)
    EApp(p, h, i, e) => EApp(p, with_head(h, from, to), i, e)
    ELevels(p, h, ls) => ELevels(p, with_head(h, from, to), ls)
    _ => t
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
/// Is `g` a type with `k` implicit type parameters, of any universe levels,
/// in the first universe when they are?
fn is_plain_type(g : GEntry, k : Int32) -> Bool {
  let mut ty = kernel_type(g)
  let params : Map[String, Bool] = Map([])
  // (the importer takes its uses to be the same at all levels)
  if k > 0 && kentries.get(g.name) is Some({ plain: false, .. }) {
    return false
  }
  for _ in 0..<k {
    guard ty is Pi(_, Impl, _, U(l), b) else { return false }
    if l is LMax(_, _) {
      // each at its own level, whatever it is
      guard l is LMax(0, [(LParam(x), 0)]) && !params.contains(x) else {
        return false
      }
      params.set(x, true)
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
/// Do the first `n` binders of two types of constructors have the same types,
/// and do the constructors give elements with the same indices?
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
  // (of the item and of its source, which have other names)
  guard (force(a), force(b)) is (VData(_, xs), VData(_, ys)) &&
    xs.length() == ys.length() else {
    return false
  }
  for k = 0; k < xs.length(); k = k + 1 {
    unify(ts, xs[k].0, ys[k].0) catch {
      _ => return false
    }
  }
  true
}

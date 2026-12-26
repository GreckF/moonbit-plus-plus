///|
/// A declaration of the package with the name of a type or trait of the
/// Prelude replaces it: the Prelude's type, its constructors, fields and
/// methods, and what mentions them (instances, functions, transitively) are
/// removed before the package is checked. (A package defining its own
/// `HashMap`, say, does not get the Prelude's methods on the wrong fields.)
fn prune_prelude(decls : Array[@parser.Decl]) -> Unit {
  let removed : Map[String, Bool] = Map([])
  for d in decls {
    guard decl_global_names(d) is [n, ..] else { continue }
    if globals.get(n) is Some({ kind: GData(di), .. }) && !di.builtin {
      removed.set(n, true)
    }
  }
  if removed.is_empty() {
    return
  }
  let types = removed.keys().collect()
  for g in globals.keys().collect() {
    if types.iter().any(t => g.has_prefix(t + "::")) {
      removed.set(g, true)
    }
  }
  remove_globals(removed)
  for g in removed.keys() {
    replaced_types.set(g, true)
  }
  // the Prelude's `Nat` functions run natively only if they are its own
  if removed.contains("Nat") {
    prelude_nat.val = false
  }
}

///|
/// The functions of the Prelude (and of the imported packages) that the package
/// replaces and that the rest of them still uses: under another name. (The
/// proofs of the Prelude are about its own functions: with a `==` of the
/// package on `Int`, `Int::eq_sound` would prove `0 === 1`.)
let kept_fns : Map[String, String] = @percheck.map()

///|
/// The Prelude's function `n`, for terms made by the checker.
pub fn prelude_fn(n : String) -> String {
  kept_fns.get(n).unwrap_or(n)
}

///|
/// The name in the Prelude of the global `n`, if it is the Prelude's: the
/// package may have its own definition with a name of the Prelude, whose
/// definition is then under another name (`kept_fns`), or removed. What is
/// special about a definition of the Prelude must be asked with this.
pub fn prelude_name(n : String) -> String? {
  match n.strip_suffix(kept_suffix) {
    Some(m) => Some(m.to_owned())
    None => if is_user_def(n) { None } else { Some(n) }
  }
}

///|
/// The native operation of the Prelude's function `n` on `Nat`.
pub fn nat_native(n : String) -> (String, Int32)? {
  guard prelude_nat.val &&
    nat_natives.contains(n.replace(old=kept_suffix, new="")) else {
    return None
  }
  prelude_name(n).bind(m => nat_natives.get(m))
}

///|
/// Constant (never changed).
let kept_suffix : String = "$prelude"

///|
/// Keep the functions that the package replaces (`kept_fns`).
fn keep_prelude_fns(decls : Array[@parser.Decl]) -> Unit {
  let names : Map[String, Bool] = Map([])
  for d in decls {
    for n in decl_global_names(d) {
      if globals.get(n) is Some({ kind: GFunc(_, _, _) | GPrim(_, _), .. }) {
        names.set(n, true)
      }
    }
  }
  if names.is_empty() {
    return
  }
  let users : Array[String] = []
  for g, e in globals {
    if tm_mentions_any(e.ty, names) ||
      (e.kind is GFunc(Some(b), _, _) && tm_mentions_any(b, names)) {
      users.push(g)
    }
  }
  // the names mentioned, with the local functions of the replaced ones
  // (`f$go$1`), which the new definition may have too
  for n in names.keys() {
    for g in globals.keys().collect() {
      if g == n || g.has_prefix(n + "$") {
        kept_fns.set(g, g + kept_suffix)
      }
    }
  }
  fn go(t : Tm) -> Tm {
    match t {
      Global(g) if kept_fns.get(g) is Some(k) => Global(k)
      _ => tm_map(t, go)
    }
  }
  let entry = (name : String, e : GEntry) => {
    let ty = go(e.ty)
    let kind = match e.kind {
      GFunc(Some(b), i, n) => GFunc(Some(go(b)), i, n)
      k => k
    }
    globals.set(name, { name, ty, vty: eval([], ty), kind, })
  }
  for g in users {
    if !kept_fns.contains(g) {
      entry(g, globals[g])
    }
  }
  for g, k in kept_fns {
    let e = globals[g]
    @percheck.rename(g, k)
    entry(k, e)
  }
  let kept = (n : String) => kept_fns.get(n).unwrap_or(n)
  for g, ns in unfold_deps {
    unfold_deps.set(g, ns.map(kept))
  }
  for g, ls in st.labels {
    st.labels.set(
      g,
      ls.map(l => if l is LDefault(x, f) { LDefault(x, kept(f)) } else { l }),
    )
  }
  for c, pc in path_cons {
    path_cons.set(c, { ..pc, faces: pc.faces.map(f => (go(f.0), go(f.1))), })
  }
  for g in raw_bodies.keys().collect() {
    raw_bodies.set(g, go(raw_bodies[g]))
  }
  for g in marked_bodies.keys().collect() {
    marked_bodies.set(g, go(marked_bodies[g]))
  }
  for m, f in translated {
    translated.set(m, (kept(f.0), f.1))
  }
  // (made from the types)
  constants.clear()
  tele_cache.clear()
}

///|
/// A name has one definition in a package: what was checked with one would
/// be used with another. So a method cannot have the name of a field (the
/// projection) or of a constructor of its type, and the types built into the
/// language cannot be replaced.
fn check_names(decls : Array[@parser.Decl]) -> Unit raise ElabError {
  let made : Map[String, String] = Map([])
  for d in decls {
    // (the methods of an impl are declared one by one: see `check_decls`)
    let names = match d.inner() {
      DImpl(_) => continue
      inner => named_parts(inner)
    }
    for k, x in names {
      let (p, n, what) = x
      if k == 0 &&
        data_info(n) is Some({ builtin: true, .. }) &&
        !(d.inner() is DOpaque(_, _, _)) {
        raise ElabError(
          p,
          n + " is built into the language, and cannot be declared again",
        )
      }
      let before = match made.get(n) {
        Some(w) => Some(w)
        None => if k == 0 { prelude_part(n) } else { None }
      }
      match before {
        Some("") => raise ElabError(p, n + " is declared twice")
        Some(w) =>
          raise ElabError(
            p,
            n +
            " is already the name of " +
            w +
            ": " +
            (if what == "" { "the " + decl_kind(d.inner()) } else { what }) +
            " needs another name",
          )
        None => made.set(n, what)
      }
    }
  }
}

///|
/// The names that a declaration defines, with what they are (empty for the
/// declaration itself).
fn named_parts(d : @parser.Decl) -> Array[(Pos, String, String)] {
  let mk = (p : Pos, n : String) => (p, n + "::mk", "the constructor of " + n)
  match d {
    DFn(fd) => [(fd.pos, fd.name, "")]
    DDef(p, n, _, _, _) | DOpaque(p, n, _) => [(p, n, "")]
    DEnum(ed) =>
      [
        (ed.pos, ed.name, ""),
        ..ed.cons.map(c => (c.pos, ed.name + "::" + c.name, "a constructor")),
      ]
    DStruct(sd) =>
      [
        (sd.pos, sd.name, ""),
        mk(sd.pos, sd.name),
        ..sd.fields.map(f => (f.0, sd.name + "::" + f.1, "a field")),
      ]
    DTrait(td) =>
      [
        (td.pos, td.name, ""),
        mk(td.pos, td.name),
        ..td.methods.map(m => {
          (m.pos, td.name + "::" + m.name, "a method of the trait")
        }),
        ..td.supers.map(s => (td.pos, td.name + "::super$" + s, "a supertrait")),
      ]
    DEffect(ed) =>
      [
        (ed.pos, ed.name, ""),
        mk(ed.pos, ed.name),
        ..ed.ops.map(o => (o.pos, ed.name + "::" + o.name, "an operation")),
      ]
    DImpl(_)
    | DMbt(_, _, _, _)
    | DPub(_)
    | DDerive(_, _)
    | DLimit(_, _, _)
    | DUnfoldAttr(_, _, _) => []
  }
}

///|
fn decl_kind(d : @parser.Decl) -> String {
  match d {
    DFn({ is_lemma: true, .. }) => "lemma"
    DFn(_) => "function"
    _ => "definition"
  }
}

///|
/// Is `n` a field or a constructor of a type of the Prelude?
fn prelude_part(n : String) -> String? {
  guard n.rev_find("::") is Some(i) else { return None }
  let d = n.unsafe_substring(start=0, end=i)
  let x = n.unsafe_substring(start=i + 2, end=n.length())
  match globals.get(n) {
    Some({ kind: GCon(_), .. }) => Some("a constructor")
    Some(_) if data_info(d) is Some({ fields: Some(fs), .. }) && fs.contains(x) =>
      Some("a field")
    _ => None
  }
}

///|
/// The Prelude's definitions removed by `prune_prelude`.
let replaced_types : Map[String, Bool] = @percheck.map()

///|
/// Does the package keep the equivalences of the Prelude? The composition of
/// types is made of them.
pub fn has_equivalences() -> Bool {
  ["Contr", "Fiber", "Equiv"].iter().all(n => !replaced_types.contains(n))
}

///|
/// `what` is about the Prelude's type `n`: not if the package has another.
fn needs_prelude_type(
  cxt : Cxt,
  n : String,
  what : String,
) -> Unit raise ElabError {
  if replaced_types.contains(n) {
    cxt.fail(
      what + " needs the type " + n + " of the Prelude, which is replaced here",
    )
  }
}

///|
/// The type or trait whose definition says what `g` is: a constructor, a
/// field, the access to a supertrait.
fn part_of(g : String) -> String? {
  if con_info(g) is Some(ci) {
    Some(ci.data)
  } else if g.find("::super$") is Some(k) {
    Some(g.unsafe_substring(start=0, end=k))
  } else {
    struct_field(g).map(x => x.0)
  }
}

///|
/// Remove the globals `removed` and those that mention them, which are added
/// to it. A type (or a trait) goes with its constructors and fields: what is
/// left would not say what it is.
fn remove_globals(removed : Map[String, Bool]) -> Unit {
  let names : Array[String] = globals.keys().collect()
  // what mentions a removed global, until nothing changes
  let mut changed = true
  while changed {
    changed = false
    for g in names {
      if removed.contains(g) {
        if part_of(g) is Some(d) && !removed.contains(d) {
          removed.set(d, true)
          changed = true
        }
        continue
      }
      let e = globals.get(g).unwrap()
      let body = match e.kind {
        GFunc(Some(b), _, _) => Some(b)
        _ => None
      }
      if tm_mentions_any(e.ty, removed) ||
        body.map(b => tm_mentions_any(b, removed)).unwrap_or(false) {
        removed.set(g, true)
        changed = true
      }
    }
  }
  for g in removed.keys() {
    @percheck.forget(g)
  }
  let keep = (xs : Array[String]) => xs.filter(x => !removed.contains(x))
  for k, v in st.cons_by_short {
    st.cons_by_short.set(k, keep(v))
  }
  for k, v in st.trait_methods {
    st.trait_methods.set(k, keep(v))
  }
  for k, v in st.instances {
    st.instances.set(k, keep(v))
  }
  for k, v in st.instance_heads {
    st.instance_heads.set(k, keep(v))
  }
  for k, v in st.impl_sigs {
    st.impl_sigs.set(k, keep(v))
  }
}

///|
/// Whether `Nat` is the Prelude's (not replaced by the package): only then
/// are the functions of `nat_natives` native.
/// Not reset by `setup`: set by `check_package`.
pub let prelude_nat : Ref[Bool] = Ref(true)

///|
/// Does `t` mention one of the globals of `names`?
pub fn tm_mentions_any(t : Tm, names : Map[String, Bool]) -> Bool {
  let go = (x : Tm) => tm_mentions_any(x, names)
  let cl = (c : Clause) => {
    c.pats.iter().any(p => pat_mentions_any(p, names)) ||
    c.cond.map(go).unwrap_or(false) ||
    go(c.body)
  }
  match t {
    Global(n) => names.contains(n)
    Lam(_, _, _, b) | Return(b) | Raise(b) | Assign(_, b) => go(b)
    App(f, a, _) | Pi(_, _, _, f, a) | Raises(f, a) | Seq(f, a) | Defer(f, a) =>
      go(f) || go(a)
    Let(_, a, v, b) | LetMut(_, a, v, b) | While(a, v, b) =>
      go(a) || go(v) || go(b)
    Match(ss, cls) => ss.iter().any(go) || cls.iter().any(cl)
    Try(b, cls) => go(b) || cls.iter().any(cl)
    ArrayLit(es) => es.iter().any(go)
    Var(_)
    | Meta(_)
    | InsertedMeta(_, _)
    | U(_)
    | PropU
    | Lit(_)
    | Break
    | Continue
    | Native(_) => false
  }
}

///|
fn pat_mentions_any(p : CPat, names : Map[String, Bool]) -> Bool {
  match p {
    CPCon(c, ps) =>
      names.contains(c) || ps.iter().any(q => pat_mentions_any(q, names))
    _ => false
  }
}

///|
/// What the items of a MoonBit++ package mean, for the safe packages that
/// import it (doc/mbtpp/safe.md). They read its interface, an `.mbti` file,
/// which says less than the source, or something else: it may be out of date,
/// `moon info` makes it from the compiled program, where proofs are erased,
/// and what a name in it means depends on where it is read. For the importer,
///
///   pub fn f(x : Int, h : 0 === 1) -> Void
///
/// would be a function `(Int) -> Void`. So the package says what the
/// elaborator (and the kernel) made of each of its definitions, and the
/// importer compares this with what it made of the interface. There is only
/// this comparison: whatever an importer can know about an item must be in
/// its `Meaning`.

///|
/// What a definition means. In the terms, the name of a definition says in
/// which package it is (`full_name`).
pub(all) struct Meaning {
  /// What is compared as it is, and what it says: the fields, the labels, ..
  shape : Array[(String, String)]
  /// The terms, by what they are: the type, the types of the constructors,
  /// the defaults of the labelled parameters, ..
  parts : Map[String, Tm]
  /// The terms that have universe levels, as the kernel found them, and the
  /// levels of the definition.
  leveled : Map[String, Tm]
  levels : Array[String]
  /// How many type parameters it has, if one who does not know its definition
  /// may take it for an abstract type (`is_plain_type`).
  abstract_arity : Int32?
  effects : CallEffects
  /// Why no other package can use it.
  problem : String?
}

///|
/// What calling a function of another package may do.
pub(all) struct CallEffects {
  /// It writes data, or prints (see `acts`).
  acts : Bool
  /// It may give another value each time, or a closure that does.
  reads : Bool
}

///|
/// The items of the imported interfaces that safe packages cannot use, and
/// why. Cleared by `load_imports`.
let unusable : Map[String, String] = Map([])

///|
/// What the functions of the imported packages do when they are called, as
/// their packages say; anything for the others. Cleared by `load_imports`.
let foreign_effects : Map[String, CallEffects] = Map([])

///|
/// The functions whose type got an effect variable from `auto_effects`, and
/// its place among the parameters. Interfaces do not say it.
let auto_effect_vars : Map[String, Int32] = @percheck.map()

///|
/// What the definitions of the package just checked, which is at `path`, mean,
/// and those of other packages that they mention.
pub fn package_meanings(path : String) -> Map[String, Meaning] {
  let out : Map[String, Meaning] = Map([])
  let todo = globals.keys().filter(is_user_def).to_array()
  let seen : Map[String, Bool] = Map([])
  let name = (n : String) => full_name(n, path, is_user_def)
  while todo.pop() is Some(n) {
    if seen.contains(n) {
      continue
    }
    seen.set(n, true)
    guard globals.get(n) is Some(g) && !(g.kind is GCon(_)) else { continue }
    let own = is_user_def(n)
    if !own && !n.has_prefix("@") && !imported_from.contains(n) {
      // (of the Prelude)
      continue
    }
    let m = meaning(n)
    if own {
      for _, t in m.parts {
        let used : Map[String, Bool] = Map([])
        collect_globals(t, used)
        for u in used.keys() {
          todo.push(u)
        }
      }
    }
    let rename = (ts : Map[String, Tm]) => {
      let out : Map[String, Tm] = Map([])
      for k, t in ts {
        out.set(k, rename_globals(t, name))
      }
      out
    }
    out.set(name(n), {
      ..m,
      effects: call_effects(n),
      parts: rename(m.parts),
      leveled: rename(m.leveled),
    })
  }
  out
}

///|
/// What the global `n` means, with the names that are used here.
fn meaning(n : String) -> Meaning {
  let g = globals[n]
  let shape : Array[(String, String)] = []
  let parts : Map[String, Tm] = Map([("type", g.ty)])
  let mut problem : String? = None
  let say = (what : String, xs : Array[String]) => {
    shape.push((what, xs.join(", ")))
  }
  match g.kind {
    GData(di) => {
      let fields = di.fields.unwrap_or([])
      say("kind of definition", [
        if di.is_trait {
          "trait"
        } else if di.is_error {
          "suberror"
        } else if di.fields is Some(_) {
          "struct"
        } else {
          "enum"
        },
        if di.is_prop {
          "Prop"
        } else {
          "Type"
        },
      ])
      say("parameters", [di.nparams.to_string(), di.nindices.to_string()])
      // (the types say which are the supertraits)
      say(
        "fields",
        fields.map(f => if f.has_prefix("super$") { "super" } else { f }),
      )
      say("`mut` fields", fields.filter(f => is_mut_field(n + "::" + f)))
      say(
        "constructors",
        di.cons.map(c => {
          match con_info(c) {
            Some(ci) =>
              short_name(c) +
              "/" +
              ci.nargs.to_string() +
              "/" +
              ci.nimpl.to_string()
            None => short_name(c)
          }
        }),
      )
      say(
        "labels of its constructors",
        di.cons.map(c => show_labels(st.labels.get(c).unwrap_or([]))),
      )
      let boxes = fields.map(f => mut_fields.contains(n + "::" + f))
      for c in di.cons {
        guard globals.get(c) is Some(g) else { continue }
        match unboxed(g.ty, di.nparams, boxes) {
          Some(t) => parts.set(short_name(c), t)
          None =>
            problem = Some(
              "the type of one of its fields mentions a `mut` field",
            )
        }
        if globals.get(path_wrapper(c)) is Some(g) {
          parts.set("the ends of " + short_name(c), g.ty)
        }
      }
    }
    GFunc(Some(b), _, k) =>
      if n.has_prefix("impl$") {
        supertrait_instances(b, parts)
      } else if ends_in_type(g.ty, k) {
        // (an alias)
        parts.set("definition", b)
      }
    _ => ()
  }
  let labels = st.labels.get(n).unwrap_or([])
  if !(g.kind is GData(_)) {
    say("labelled parameters", [show_labels(labels)])
  }
  for l in labels {
    if l is LDefault(x, helper) &&
      globals.get(helper) is Some({ kind: GFunc(Some(b), _, _), .. }) {
      parts.set("the default of " + x, b)
    }
  }
  let leveled = leveled_parts(n, g.kind)
  if auto_effect_vars.get(n) is Some(k) {
    for ts in [parts, leveled] {
      for x in ts.keys().to_array() {
        ts.set(x, without_effects(ts[x], k))
      }
    }
  }
  for x in parts.keys().to_array() {
    let t = zonk(0, parts[x])
    parts.set(x, t)
    if has_metas(t) {
      problem = Some("its type is not completely known")
    }
  }
  let arity = type_arity(n)
  {
    shape,
    parts,
    leveled,
    levels: match kentries.get(n) {
      Some(e) => e.levels
      None => []
    },
    abstract_arity: if is_plain_type(g, arity) {
      Some(arity)
    } else {
      None
    },
    effects: { acts: true, reads: true, },
    problem,
  }
}

///|
/// What the kernel says of the definition `n` (`kind`): the terms of `meaning`
/// that have levels, with all their levels.
fn leveled_parts(n : String, kind : GKind) -> Map[String, Tm] {
  let out : Map[String, Tm] = Map([])
  guard kentries.get(n) is Some(e) else { return out }
  out.set("type", explicit_levels(e.ty))
  match kind {
    GFunc(_, _, k) =>
      if ends_in_type(e.ty, k) && e.body is Some(b) {
        out.set("definition", explicit_levels(b))
      }
    GData(di) => {
      let boxes = di.fields
        .unwrap_or([])
        .map(f => mut_fields.contains(n + "::" + f))
      for c in di.cons {
        if kentries.get(c) is Some(e) &&
          unboxed(explicit_levels(e.ty), di.nparams, boxes) is Some(t) {
          out.set(short_name(c), t)
        }
        if kentries.get(path_wrapper(c)) is Some(e) {
          out.set("the ends of " + short_name(c), explicit_levels(e.ty))
        }
      }
    }
    _ => ()
  }
  out
}

///|
fn show_labels(ls : Array[LabelInfo]) -> String {
  ls
  .map(l => {
    match l {
      LPos => "_"
      LReq(x) => x + "~"
      LDefault(x, _) => x + "~ = .."
      LOpt(x) => x + "?"
    }
  })
  .join(" ")
}

///|
/// Is `ty` the type of a type, or of a function with `k` parameters that gives
/// one?
fn ends_in_type(ty : Tm, k : Int32) -> Bool {
  let mut ty = ty
  for _ in 0..<k {
    guard ty is Pi(_, _, _, _, b) else { return false }
    ty = b
  }
  while ty is Pi(_, _, _, _, b) {
    ty = b
  }
  ty is (U(_) | PropU)
}

///|
/// The instances of the supertraits in `b`, the definition of an instance, as
/// functions of its parameters. (They are searched for again where the
/// interface is read; its methods are foreign functions there.)
fn supertrait_instances(b : Tm, parts : Map[String, Tm]) -> Unit {
  let bs : Array[(String, Icit, Bool)] = []
  let mut t = b
  while t is Lam(x, i, g, b) {
    bs.push((x, i, g))
    t = b
  }
  guard flatten_app(t) is (Global(mk), args) &&
    con_info(mk) is Some(ci) &&
    data_info(ci.data) is Some({ fields: Some(fs), nparams, .. }) else {
    return
  }
  for k, f in fs {
    if f.has_prefix("super$") && args.get(nparams + k) is Some(a) {
      parts.set(
        "the instance of the supertrait " + k.to_string(),
        wrap_lams(bs, a.0),
      )
    }
  }
}

///|
/// `t`, the type of a function (or a function of the same parameters), without
/// its parameter `k`, an effect variable: it stands for no effects.
fn without_effects(t : Tm, k : Int32) -> Tm {
  match t {
    Lam(x, i, g, b) if k > 0 => Lam(x, i, g, without_effects(b, k - 1))
    Lam(_, _, _, b) if k == 0 =>
      without_effects(Pi("_", Impl, false, PropU, b), 0)
    Pi(x, i, g, a, b) if k > 0 => Pi(x, i, g, a, without_effects(b, k - 1))
    Pi(_, _, _, _, b) if k == 0 =>
      drop_pure_rows(
        tm_subst(b, 0, (ix, d) => {
          if ix == 0 {
            Global("%RowNil")
          } else {
            Var(ix - 1 + d)
          }
        }),
      )
    _ => t
  }
}

///|
/// `T` for `T!pure`.
fn drop_pure_rows(t : Tm) -> Tm {
  match t {
    Raises(a, e) if flatten_app(e)
      is (Global("%Effs"), [(Global("%RowNil"), _), (Global("%NoRaise"), _)]) =>
      drop_pure_rows(a)
    _ => tm_map(t, drop_pure_rows)
  }
}

///|
/// What calling `n` may do, for the packages that do not see its body.
fn call_effects(n : String) -> CallEffects {
  if foreign_effects.get(n) is Some(e) {
    return e
  }
  {
    acts: reaches_prim(n, acting_globals, acts),
    reads: reads_state(n) ||
    purity_of(n) != pure ||
    (
      globals[n].kind is GFunc(_, _, _) &&
      !n.has_prefix("impl$") &&
      gives_closure(n)
    ),
  }
}

///|
/// `t`, a term of the kernel, where the levels of the instances are written
/// (`with_levels`).
fn explicit_levels(t : Tm) -> Tm {
  match t {
    Global(n) if kinstances.get(n) is Some((b, ls)) =>
      with_levels(Global(b), ls)
    _ => tm_map(t, explicit_levels)
  }
}

///|
/// The converse, with the definitions of the kernel here.
fn implicit_levels(t : Tm) -> Tm {
  let ls : Array[Level] = []
  let mut f = t
  while f is App(App(Global("%levels"), U(l), _), g, _) {
    ls.push(l)
    f = g
  }
  match f {
    Global(n) =>
      match kentries.get(n) {
        Some(e) if !e.plain =>
          // (where its package does not say its levels, any will do)
          Global(
            k_instance(
              n,
              if ls.length() == e.levels.length() {
                ls
              } else {
                e.levels.map(_ => fresh_level())
              },
            ),
          )
        _ => f
      }
    _ => tm_map(f, implicit_levels)
  }
}

// ---------------------------------------------------------------------------
// Names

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
  if n.strip_prefix("%path:") is Some(c) {
    return "%path:" + full_name(c.to_owned(), path, own)
  }
  if n.has_prefix("impl$") {
    let m = n.split("$").map(p => full_name(p.to_owned(), path, own)).join("$")
    return match imported_from.get(n) {
      Some(p) => m + "$" + p
      None => if own(n) { m + "$" + path } else { m }
    }
  }
  if n.find("super$") is Some(k) {
    // (the instance of a supertrait: a field of a trait)
    let k = k + "super$".length()
    let field = n.unsafe_substring(start=0, end=k)
    let field = match field.strip_suffix("::super$") {
      Some(tr) => full_name(tr.to_owned(), path, own) + "::super$"
      None => field
    }
    return field +
      full_name(n.unsafe_substring(start=k, end=n.length()), path, own)
  }
  if n.find("$") is Some(k) && k > 0 {
    // (made for the function before the `$`)
    return full_name(n.unsafe_substring(start=0, end=k), path, own) +
      n.unsafe_substring(start=k, end=n.length())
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
/// The `full_name` of the item `n` of the interface of the package `path`.
fn item_name(n : String, path : String) -> String {
  let full = (p : String) => full_name(p, path, _ => false)
  if n.has_prefix("impl$") {
    n.split("$").map(p => full(p.to_owned())).join("$") + "$" + path
  } else if n.has_prefix("@") {
    full(n)
  } else {
    "@" + path + "." + n
  }
}

///|
/// The converse of `full_name`, here.
fn name_here(n : String, aliases : Map[String, String]) -> String {
  if n.strip_prefix("%path:") is Some(c) {
    return "%path:" + name_here(c.to_owned(), aliases)
  }
  if n.find("super$") is Some(k) {
    let k = k + "super$".length()
    let field = n.unsafe_substring(start=0, end=k)
    let field = match field.strip_suffix("::super$") {
      Some(tr) => name_here(tr.to_owned(), aliases) + "::super$"
      None => field
    }
    return field +
      name_here(n.unsafe_substring(start=k, end=n.length()), aliases)
  }
  if n.find("$") is Some(k) && k > 0 && !n.has_prefix("impl$") {
    return name_here(n.unsafe_substring(start=0, end=k), aliases) +
      n.unsafe_substring(start=k, end=n.length())
  }
  if n.has_prefix("impl$") {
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

// ---------------------------------------------------------------------------
// The comparison

///|
/// Compare the items of the interfaces with what their packages say (`None`:
/// they do not define it): those that are not the same are `unusable`.
/// `aliases` are the import aliases of the packages.
fn compare_items(
  items : Array[(String, Meaning?)],
  aliases : Map[String, String],
) -> Unit {
  let leveled : Array[(String, Meaning)] = []
  for item in items {
    let (x, source) = item
    if !globals.contains(x) || unusable.contains(x) {
      continue
    }
    let why = match source {
      None => Some("its source does not define it")
      Some({ problem: Some(p), .. }) => Some(p)
      Some(m) => {
        leveled.push((x, m))
        item_difference(x, m, aliases)
      }
    }
    if why is Some(why) {
      unusable.set(x, why)
    }
  }
  compare_levels(leveled, aliases)
}

///|
/// Is `x` a type that the interface does not define?
fn is_abstract_import(x : String) -> Bool {
  data_info(x) is Some({ builtin: true, .. })
}

///|
fn item_difference(
  x : String,
  m : Meaning,
  aliases : Map[String, String],
) -> String? {
  let there = (t : Tm) => rename_globals(t, n => name_here(n, aliases))
  let shown = (what : String) => {
    let t = there(erase_levels(m.leveled.get(what).unwrap_or(m.parts[what])))
    show_tm([], t)
  }
  // the importer takes it for a type of this kind, in the first universe
  if is_abstract_import(x) {
    if m.abstract_arity == Some(type_arity(x)) {
      return None
    }
    return Some("in its source, its type is " + shown_levels(m))
  }
  let here = meaning(x)
  for k, s in here.shape {
    if m.shape.get(k) != Some(s) {
      return Some("its source has other " + s.0)
    }
  }
  for what, t in here.parts {
    let other = match what {
      "type" => "in its source, its type is "
      "definition" => "in its source, it is "
      _ => "in its source, " + what + " has the type "
    }
    guard m.parts.get(what) is Some(t2) else {
      return Some("its source does not say what it is")
    }
    let t2 = there(t2)
    if unknown_global(t2) is Some(n) {
      let shown = match n.split("$").to_array() {
        ["impl", tr, t, ..] => "impl " + tr.to_owned() + " for " + t.to_owned()
        _ => n
      }
      return Some("it mentions " + shown + ", which is not in the interface")
    }
    if !same_type(eval([], t), eval([], t2)) {
      return Some(
        if what.has_prefix("the ") {
          "its source has something else for " + what
        } else {
          other + shown(what)
        },
      )
    }
  }
  None
}

///|
/// The type of `m`, with its levels.
fn shown_levels(m : Meaning) -> String {
  show_tm([], m.leveled.get("type").unwrap_or(m.parts["type"]))
}

///|
/// A global that `t` mentions and that is not defined here.
fn unknown_global(t : Tm) -> String? {
  let used : Map[String, Bool] = Map([])
  collect_globals(t, used)
  used.keys().find_first(n => !globals.contains(n) && !is_k_mark(n))
}

///|
/// The levels of the items `xs` of the interfaces, as the kernel finds them,
/// must be those of the sources: the elaborator does not compare them.
fn compare_levels(
  xs : Array[(String, Meaning)],
  aliases : Map[String, String],
) -> Unit {
  if !checks.val.universes {
    return
  }
  in_kernel(() => {
    for item in xs {
      let (x, m) = item
      if unusable.contains(x) || is_abstract_import(x) {
        continue
      }
      let (group, goals) = (kgroup.copy(), level_goals.length())
      let same = same_levels(x, m, aliases) catch {
        _ => {
          kgroup.clear()
          kgroup.append(group)
          level_goals.truncate(goals)
          false
        }
      }
      if !same {
        unusable.set(
          x,
          "its source has other universe levels: its type there is " +
          shown_levels({
            ..m,
            leveled: {
              "type": rename_globals(
                m.leveled.get("type").unwrap_or(m.parts["type"]),
                n => name_here(n, aliases),
              ),
            },
          }),
        )
      }
    }
  }) catch {
    ElabError(_, msg) =>
      for item in xs {
        if !unusable.contains(item.0) {
          unusable.set(item.0, msg)
        }
      }
  }
}

///|
/// Are the types of `x` instances of those in `m`? A datatype must have the
/// same level parameters: its uses may say them.
fn same_levels(
  x : String,
  m : Meaning,
  aliases : Map[String, String],
) -> Bool raise ElabError {
  k_definitions([x])
  let is_data = elab_globals[x].kind is GData(_)
  let e = kentries[x]
  guard !m.leveled.is_empty() &&
    (!is_data || e.levels.length() == m.levels.length()) else {
    return false
  }
  let from = level_goals.length()
  let first = metas.length()
  let ls = m.levels.map(_ => fresh_level())
  for what, t in leveled_parts(x, elab_globals[x].kind) {
    guard m.leveled.get(what) is Some(t2) else { return false }
    let t2 = rename_globals(t2, n => name_here(n, aliases))
    let t2 = implicit_levels(subst_levels(t2, m.levels, ls))
    k_cxt(x).unify(eval([], implicit_levels(t)), eval([], t2))
  }
  solve_level_goals(from, first, [], None)
  // (in the same order)
  !is_data ||
  ls
  .iter()
  .zip(e.levels.iter())
  .all(p => p.0.resolve() == level_var(LParam(p.1)))
}

///|
/// The definitions of the package must not use, not even through what they
/// use, an imported item that means something else (`unusable`).
fn check_uses_of_imports() -> Unit raise ElabError {
  guard !unusable.is_empty() else { return }
  for n, _ in globals {
    if !is_user_def(n) {
      continue
    }
    let seen : Map[String, Bool] = Map([(n, true)])
    let todo = [n]
    while todo.pop() is Some(m) {
      if unusable.get(m) is Some(why) {
        raise ElabError(
          def_pos(n),
          show_def(n) + " uses " + m + ", which" + cannot_import(why),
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
fn same_type(a : Val, b : Val) -> Bool {
  unify([], a, b) catch {
    _ => return false
  }
  true
}

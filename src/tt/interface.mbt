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
  /// Is it the same at all levels, and do its uses not say them (`KEntry`)?
  plain : Bool
  /// How many type parameters it has, if one who does not know its definition
  /// may take it for an abstract type (`is_plain_type`).
  abstract_arity : Int32?
  effects : CallEffects
  contents : Contents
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
  /// It does so if the methods of the instances it is given do (`Purity`).
  open : Bool
}

///|
/// What the values of a type of another package contain, or of the types that
/// a function of another package gives: what one who does not see its
/// definition must know of it.
pub(all) struct Contents {
  /// Closures whose calls may give different values, apart from those in the
  /// values of its type parameters.
  closures : Bool
  /// `Error`, which may contain any type.
  errors : Bool
}

///|
/// The items of the imported interfaces that safe packages cannot use, and
/// why.
let unusable : Map[String, String] = @percheck.names()

///|
/// What the items of the interfaces mean, as their packages say.
let foreign : Map[String, Meaning] = @percheck.names()

///|
/// The functions whose type got an effect variable from `auto_effects`, and
/// its place among the parameters. Interfaces do not say it.
let auto_effect_vars : Map[String, Int32] = @percheck.names()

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
      contents: contents(n),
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
  match g.kind {
    GData(di) => problem = data_meaning(n, di, shape, parts)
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
    shape.push(("labelled parameters", show_labels(labels)))
  }
  for x in default_helpers(n) {
    if globals.get(x.1) is Some({ kind: GFunc(Some(b), _, _), .. }) {
      parts.set("the default of " + x.0, b)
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
  for x in leveled.keys().to_array() {
    leveled.set(x, drop_effect_args(leveled[x]))
  }
  for x in parts.keys().to_array() {
    let t = drop_effect_args(zonk(0, parts[x]))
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
    plain: kentries.get(n) is Some({ plain: true, .. }),
    abstract_arity: if is_plain_type(g, arity) {
      Some(arity)
    } else {
      None
    },
    effects: { acts: true, reads: true, open: true, },
    contents: { closures: true, errors: true, },
    problem,
  }
}

///|
/// Add what the datatype `n` is to `shape` and `parts`: its fields and
/// constructors. The result says why it has no meaning for an importer.
fn data_meaning(
  n : String,
  di : DataInfo,
  shape : Array[(String, String)],
  parts : Map[String, Tm],
) -> String? {
  let mut problem : String? = None
  let say = (what : String, xs : Array[String]) => {
    shape.push((what, xs.join(", ")))
  }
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
          own_name(c) + "/" + ci.nargs.to_string() + "/" + ci.nimpl.to_string()
        None => own_name(c)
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
      Some(t) => parts.set(own_name(c), t)
      None =>
        problem = Some("the type of one of its fields mentions a `mut` field")
    }
    if globals.get(path_wrapper(c)) is Some(g) {
      parts.set("the ends of " + own_name(c), g.ty)
    }
  }
  problem
}

///|
/// What the kernel says of the definition `n` (`kind`): the terms of `meaning`
/// that have levels, with all their levels.
fn leveled_parts(n : String, kind : GKind) -> Map[String, Tm] {
  let out : Map[String, Tm] = Map([])
  guard kentries.get(n) is Some(e) else { return out }
  out.set("type", explicit_levels(e.ty))
  for x in default_helpers(n) {
    if kentries.get(x.1) is Some({ body: Some(b), levels, .. }) {
      // (its own levels, by their places)
      let own = levels.mapi((k, _) => {
        level_var(LParam(x.0 + "$" + k.to_string()))
      })
      out.set(
        "the default of " + x.0,
        subst_levels(explicit_levels(b), levels, own),
      )
    }
  }
  match kind {
    GFunc(_, _, k) =>
      if e.body is Some(b) {
        if n.has_prefix("impl$") {
          supertrait_instances(explicit_levels(b), out)
        } else if ends_in_type(e.ty, k) {
          out.set("definition", explicit_levels(b))
        }
      }
    GData(di) => {
      let boxes = di.fields
        .unwrap_or([])
        .map(f => mut_fields.contains(n + "::" + f))
      for c in di.cons {
        if kentries.get(c) is Some(e) &&
          unboxed(explicit_levels(e.ty), di.nparams, boxes) is Some(t) {
          out.set(own_name(c), t)
        }
        if kentries.get(path_wrapper(c)) is Some(e) {
          out.set("the ends of " + own_name(c), explicit_levels(e.ty))
        }
      }
    }
    _ => ()
  }
  out
}

///|
/// The labelled parameters of `n` that have a default, with the functions
/// that compute it.
fn default_helpers(n : String) -> Array[(String, String)] {
  st.labels
  .get(n)
  .unwrap_or([])
  .filter_map(l => if l is LDefault(x, f) { Some((x, f)) } else { None })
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
  tm_result(ty, k) is Some(t) && pi_result(t) is (U(_) | PropU)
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
/// `t` without the arguments for the effect variables that functions of the
/// package have without saying so: an interface does not have them.
fn drop_effect_args(t : Tm) -> Tm {
  match t {
    App(_, _, _) => {
      let (h, args) = flatten_app(t)
      let args = args.map(a => (drop_effect_args(a.0), a.1))
      // (its levels may be written before the arguments)
      let mut f = h
      let mut at = 0
      if h is Global("%levels") && args is [_, (g, _), ..] {
        f = g
        at = 2
        while f is App(App(Global("%levels"), _, _), g, _) {
          f = g
        }
      }
      if f is Global(n) &&
        is_user_def(n) &&
        auto_effect_vars.get(n) is Some(k) &&
        at + k < args.length() {
        ignore(args.remove(at + k))
      }
      apps(drop_effect_args(h), args)
    }
    _ => tm_map(t, drop_effect_args)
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
  if foreign.get(n) is Some(m) {
    return m.effects
  }
  let p = purity_of(n)
  {
    acts: reaches_prim(n, acting_globals, acts),
    open: p.open,
    reads: reads_state(n) ||
    p.captures ||
    p.reads ||
    p.unknown ||
    (
      globals[n].kind is GFunc(_, _, _) &&
      !n.has_prefix("impl$") &&
      // (closures of the types that it is given are given to it)
      gives_closure(n, apart=true)
    ),
  }
}

///|
/// What is in the values of the type `n` (or that `n` gives).
fn contents(n : String) -> Contents {
  if foreign.get(n) is Some(m) {
    return m.contents
  }
  { closures: type_holds_closure(n), errors: mentions_error(n), }
}

///|
/// Does the type `n` hold closures, apart from those in the values of its
/// parameters?
fn type_holds_closure(n : String) -> Bool {
  let mut ty = force(globals[n].vty)
  let sp : Spine = []
  while ty is VPi(_, i, _, a, cl) {
    guard type_param(a, sp.length()) is Some(p) else { return true }
    sp.push((p, i))
    ty = force(inst(cl, p))
  }
  !(data_info(n) is Some(_)) || holds_closure(VData(n, sp))
}

///|
/// Do the definition of `n` and what it uses mention `Error`?
fn mentions_error(n : String) -> Bool {
  let seen : Map[String, Bool] = Map([(n, true)])
  let todo = [n]
  while todo.pop() is Some(m) {
    if m == "Error" {
      return true
    }
    if foreign.get(m) is Some(f) {
      if f.contents.errors {
        return true
      }
      continue
    }
    for k in global_uses(m) {
      if !seen.contains(k) {
        seen.set(k, true)
        todo.push(k)
      }
    }
  }
  false
}

///|
/// The globals that the definition `n` mentions.
fn global_uses(n : String) -> Array[String] {
  guard globals.get(n) is Some(g) else { return [] }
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
  used.keys().to_array()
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
/// The converse, with the definitions of the kernel here. (The primitives of
/// cubical type theory have no levels in its terms.) `None` if a definition
/// has other levels here.
fn implicit_levels(t : Tm) -> Tm? {
  let mut other = false
  letrec go = (t : Tm) => {
    let ls : Array[Level] = []
    let mut f = t
    while f is App(App(Global("%levels"), U(l), _), g, _) {
      ls.push(l)
      f = g
    }
    match f {
      Global(n) =>
        match kentries.get(n) {
          Some(e) if !is_cubical_prim(n) => {
            // (where its package does not say its levels, any will do)
            if ls.is_empty() {
              return Global(k_instance(n, e.levels.map(_ => fresh_level())))
            }
            if e.plain || ls.length() != e.levels.length() {
              other = true
              return f
            }
            Global(k_instance(n, ls))
          }
          _ => f
        }
      _ => tm_map(f, go)
    }
  }
  let t = go(t)
  if other {
    None
  } else {
    Some(t)
  }
}

// ---------------------------------------------------------------------------
// Names

///|
/// The path of the package that an import alias means (also for the packages
/// that the interfaces mention).
let import_paths : Map[String, String] = @percheck.map()

///|
/// Which package the imported globals come from whose names do not say it:
/// the instances, and the methods of the types of other packages.
let imported_from : Map[String, String] = @percheck.names()

///|
/// Does `n`, here, mean the item `n` of the interface of the package `path`?
/// The names that do not say their package, those of the methods of the types
/// of other packages, may be taken: by the Prelude, or by a package imported
/// before (then nobody knows which of the two is used).
fn takes_name(n : String, path : String) -> Bool {
  if n.has_prefix("@") {
    return true
  }
  let other = imported_from.get(n)
  if other == Some(path) {
    return true
  }
  if other is None && !globals.contains(n) && !st.thunks.contains(n) {
    imported_from.set(n, path)
    return true
  }
  // (no `full_name` means it)
  imported_from.set(n, "")
  if other is Some(p) && p != "" {
    unusable.set(n, "the packages " + p + " and " + path + " both define it")
  }
  false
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
  compare_levels(leveled, aliases, adopt=true)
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
      return Some(
        "it mentions " + show_def(n) + ", which is not in the interface",
      )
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
  used
  .keys()
  .find_first(n => {
    !globals.contains(n) && !is_k_mark(n) && !(n is ("%call" | "%raise"))
  })
}

///|
/// The levels of the items `xs` of the interfaces, as the kernel finds them,
/// must be those of the sources: the elaborator does not compare them. With
/// `adopt`, a function whose body decides some of them (which an interface does
/// not say) takes those of its source.
fn compare_levels(
  xs : Array[(String, Meaning)],
  aliases : Map[String, String],
  adopt~ : Bool,
) -> Unit {
  if !checks.val.universes {
    return
  }
  let adopted : Array[(String, Meaning)] = []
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
      if !same &&
        adopt &&
        elab_globals[x].kind is (GPrim(_, _) | GFunc(None, _, _)) &&
        m.leveled.contains("type") {
        adopted.push((x, m))
      } else if !same {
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
  // (the package may replace what was checked)
  @percheck.kernel.reset()
  if adopted.is_empty() {
    return
  }
  for item in adopted {
    let (x, m) = item
    let ty = rename_globals(m.leveled["type"], n => name_here(n, aliases))
    globals.set(x, { ..globals[x], ty, vty: eval([], ty), })
    level_params.set(x, m.levels)
  }
  compare_levels(xs, aliases, adopt=false)
}

///|
/// Are the types of `x` instances of those in `m`? A datatype must have the
/// same level parameters: its uses may say them.
fn same_levels(
  x : String,
  m : Meaning,
  aliases : Map[String, String],
) -> Bool raise ElabError {
  k_definitions([x, ..default_helpers(x).map(d => d.1)])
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
    guard implicit_levels(t) is Some(t) &&
      implicit_levels(subst_levels(t2, m.levels, ls)) is Some(t2) else {
      return false
    }
    k_cxt(x).unify(eval([], t), eval([], t2))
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
          show_def(n) + " uses " + show_def(m) + ", which" + cannot_import(why),
        )
      }
      for u in global_uses(m) {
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

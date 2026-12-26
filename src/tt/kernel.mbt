///|
/// The kernel (doc/mbtpp/safe.md): with `type-in-type(off)` or
/// `termination(on)`, the definitions of the package, and those of the
/// Prelude they use, are type checked again, from the terms that the
/// elaborator made (`raw_bodies`). Every universe has a level there; the
/// levels that are not written are found by unification, and those that
/// remain in a type become levels of the definition (as `Type*` in Lean).
///
/// It is a bidirectional type checker for the core language, which uses the
/// evaluator and the unifier of the elaborator, on its own globals: their
/// types and bodies have all their levels (kernel_level.mbt).

///|
/// The definitions in the order in which they got their bodies.
let def_order : Array[String] = @percheck.name_list()

///|
/// The definitions whose types are being checked together (they mention each
/// other).
let kgroup : Array[String] = @percheck.kernel.array()

///|
/// The type of the global `n` as elaborated.
fn raw_type(n : String) -> Tm {
  elab_globals[n].ty
}

///|
/// The body of `n` as elaborated.
fn raw_body(n : String) -> Tm? {
  match raw_bodies.get(n) {
    Some(b) => Some(b)
    None =>
      match elab_globals.get(n) {
        Some({ kind: GFunc(b, _, _), .. }) => b
        _ => None
      }
  }
}

///|
/// The globals that `t` mentions.
fn mentioned(t : Tm, out : Map[String, Bool]) -> Unit {
  tm_each(t, x => {
    if x is Global(n) && elab_globals.contains(n) {
      out.set(n, true)
    }
  })
}

///|
/// What the type of `n` mentions (for a datatype, also the types of its
/// constructors).
fn type_deps(n : String) -> Array[String] {
  let out : Map[String, Bool] = Map([])
  mentioned(raw_type(n), out)
  match elab_globals[n].kind {
    GData(di) =>
      for c in di.cons {
        if elab_globals.contains(c) {
          mentioned(raw_type(c), out)
        }
        if elab_globals.contains(path_wrapper(c)) {
          mentioned(raw_type(path_wrapper(c)), out)
        }
      }
    GCon(ci) => return [ci.data]
    _ =>
      if n.strip_prefix("%path:") is Some(c) &&
        elab_globals[c.to_owned()].kind is GCon(ci) {
        return [ci.data]
      }
  }
  out.keys().filter(x => x != n).to_array()
}

///|
/// Is the body of `n` the same at all levels: does it mention no universe,
/// not even through what it calls?
fn level_free(n : String, visiting : Map[String, Bool]) -> Bool {
  if visiting.contains(n) {
    return visiting[n]
  }
  visiting.set(n, true)
  let mut ok = true
  let scan = (t : Tm) => {
    if has_universe(t) {
      ok = false
    } else {
      let ms : Map[String, Bool] = Map([])
      mentioned(t, ms)
      for m, _ in ms {
        if ok && !level_free(m, visiting) {
          ok = false
        }
      }
    }
  }
  match elab_globals.get(n) {
    Some({ kind: GFunc(_, _, _) | GPrim(_, _), .. } as g) =>
      match raw_body(n) {
        Some(b) => scan(b)
        // (of another package, which knows it: `K.{u}(n : Nat) -> Prop`)
        None =>
          ok = match foreign.get(n) {
            Some(m) => m.plain
            None => !has_universe(pi_result(g.ty))
          }
      }
    // a datatype whose uses do not say their levels
    Some({ kind: GData(_), .. }) =>
      ok = kgroup.contains(n) || (kentries.get(n) is Some(e) && e.plain)
    Some({ kind: GCon(ci), .. }) => ok = level_free(ci.data, visiting)
    _ => ()
  }
  visiting.set(n, ok)
  ok
}

///|
fn has_universe(t : Tm) -> Bool {
  tm_has(t, x => if x is U(_) { Some(true) } else { None })
}

///|
/// Does the level `x` occur in what a constructor of the type `ty` takes
/// after the `n` parameters of its datatype? The parameters do not determine
/// it then: for `enum Hide.{u}[A : Type(u)] { MkHide(A, Type(u)) }` and a
/// proposition `A`, which is in every universe, `Hide[A]` would be one type
/// for all `u`.
fn level_in_fields(ty : Tm, n : Int32, x : String) -> Bool {
  let at = (l : Level) => l.has_var(v => v == LParam(x))
  let mut t = ty
  for _ in 0..<n {
    guard t is Pi(_, _, _, _, b) else { return true }
    t = b
  }
  tm_has(t, y => {
    match y {
      U(l) => Some(at(l))
      Global(g) => Some(kinstances.get(g) is Some((_, ls)) && ls.iter().any(at))
      _ => None
    }
  })
}

///|
/// Do the parameters of a function of type `ty` determine its level `x`:
/// is one of type `Type(x + k)`, or a family of these?
fn level_determined(ty : Tm, x : String) -> Bool {
  let mut t = ty
  while t is Pi(_, _, _, a, b) {
    if pi_result(a) is U(LMax(0, [(LParam(y), _)])) && x == y {
      return true
    }
    t = b
  }
  false
}

// ---------------------------------------------------------------------------
// Signatures

///|
/// Check the type of `n` (and of what its type mentions), once.
fn k_signature(n : String, with_body~ : Bool = false) -> Unit raise ElabError {
  if kentries.contains(n) || kgroup.contains(n) {
    return
  }
  let groups = components([n], v => {
    type_deps(v).filter(w => !kentries.contains(w) && !kgroup.contains(w))
  })
  for g in groups {
    // the levels of a function may be found from its body
    k_group(
      g,
      with_body=g is [f] &&
        !(elab_globals[f].kind is (GData(_) | GCon(_))) &&
        ((with_body && f == n) || !raw_bodies.contains(f)),
    )
  }
}

///|
/// Check the types of `names` together. Their universe levels are the same.
fn k_group(names : Array[String], with_body~ : Bool) -> Unit raise ElabError {
  // (a path constructor comes with its datatype)
  if names.iter().all(n => kentries.contains(n)) {
    return
  }
  let data = names.filter(n => elab_globals[n].kind is GData(_))
  // (a path constructor as a path is checked with the constructor)
  let fns = names.filter(n => {
    !(elab_globals[n].kind is (GData(_) | GCon(_))) &&
    !(n.has_prefix("%path:") && !data.is_empty())
  })
  // a constructor alone: its datatype has it
  if data.is_empty() && fns.is_empty() {
    for n in names {
      if elab_globals[n].kind is GCon(ci) {
        k_signature(ci.data)
      }
    }
    return
  }
  let saved = kgroup.length()
  for n in names {
    kgroup.push(n)
  }
  let from = level_goals.length()
  let first = metas.length()
  let least : Array[Int32] = []
  let types = k_group_types(data, fns, least)
  in_def(names[0], run_later_checks)
  let body = if with_body && raw_body(names[0]) is Some(raw) {
    Some(k_group_body(names[0], raw))
  } else {
    None
  }
  let levels = k_group_levels(names, data, types, from, first, least)
  while kgroup.length() > saved {
    ignore(kgroup.pop())
  }
  let resolved : Map[String, Tm] = Map([])
  for n, t in types {
    resolved.set(n, map_levels(t, l => l.resolve()))
  }
  let body = body.map(t => map_levels(t, l => l.resolve()))
  let seen : Map[String, Bool] = Map([])
  let plain = levels.is_empty() ||
    (
      levels.iter().all(x => level_is_determined(x, data, fns, resolved)) &&
      fns.iter().all(n => level_free(n, seen))
    )
  k_set_group(resolved, body, levels, plain)
  if body is Some(_) {
    install_body(names[0])
  }
  // that the constructors have these boundaries (functions on the datatype
  // need the paths)
  for n, _ in resolved {
    if n.has_prefix("%path:") {
      k_body(n)
    }
  }
}

///|
/// The types of the datatypes `data`, with their constructors, and of the
/// functions `fns`, with levels still to be found; `least` gets those that
/// are to be as low as possible.
fn k_group_types(
  data : Array[String],
  fns : Array[String],
  least : Array[Int32],
) -> Map[String, Tm] raise ElabError {
  let types : Map[String, Tm] = Map([])
  for n in data {
    let c = k_cxt(n)
    let (t, _) = in_def(n, () => k_sort(c, raw_type(n)))
    if elab_globals[n].kind is GData({ builtin: true, .. }) {
      // an opaque type is in the universe of its parameters: it may have
      // elements of these
      in_def(n, () => builtin_level(c, t))
    } else {
      note_result_level(t, least)
      // every error is an `Error`, which is in `Type`
      if elab_globals[n].kind is GData({ is_error: true, .. }) {
        in_def(n, () => k_unify(c, VU(level_zero), eval([], pi_result(t))))
      }
    }
    if elab_globals[n].kind is GData(di) && cubical() {
      in_def(n, () => small_indices(c, n, di, t))
    }
    types.set(n, t)
    set_global(n, { ..elab_globals[n], ty: t, vty: eval([], t), })
  }
  for n in fns {
    let c = k_cxt(n)
    let t = in_def(n, () => {
      if k_is_field(n) {
        k_field(c, n, raw_type(n))
      } else {
        k_sort(c, raw_type(n)).0
      }
    })
    types.set(n, t)
    let kind = match elab_globals[n].kind {
      GFunc(_, i, k) => GFunc(None, i, k)
      k => k
    }
    set_global(n, { name: n, ty: t, vty: eval([], t), kind, })
  }
  for d in data {
    guard elab_globals[d].kind is GData(di) else { continue }
    for con in di.cons {
      guard elab_globals.get(con) is Some(g) else { continue }
      if !kgroup.contains(con) {
        kgroup.push(con)
      }
      let t = in_def(con, () => k_constructor(d, di, con, types[d]))
      types.set(con, t)
      set_global(con, { ..g, ty: t, vty: eval([], t), })
      if path_cons.contains(con) {
        let w = path_wrapper(con)
        let t = in_def(con, () => k_path_con(con, t))
        kgroup.push(w)
        types.set(w, t)
        set_global(w, {
          ..elab_globals[w],
          ty: t,
          vty: eval([], t),
          kind: match elab_globals[w].kind {
            GFunc(_, i, k) => GFunc(None, i, k)
            k => k
          },
        })
      }
    }
  }
  types
}

///|
/// Is `n` the projection of a field of a struct?
fn k_is_field(n : String) -> Bool {
  n.rev_find("::") is Some(k) &&
  elab_globals.get(n.unsafe_substring(start=0, end=k))
  is Some({ kind: GData({ fields: Some(fs), .. }), .. }) &&
  fs.contains(n.unsafe_substring(start=k + 2, end=n.length()))
}

///|
/// `n` at the levels `ls`, all of them, or at new ones if there are none.
fn k_at(c : Cxt, n : String, ls : Array[Level]) -> (Tm, Val) raise ElabError {
  let (t, ty) = k_use(c, n, [])
  if ls.is_empty() || !(t is Global(m) && kinstances.contains(m)) {
    return (t, ty)
  }
  let m = k_instance(n, ls)
  (Global(m), globals[m].vty)
}

///|
/// The type `t` of the field `n`, `[A](self : D[A]) -> T`. If `T` mentions the
/// fields before it, it is the type that is checked in the constructor, for the
/// fields of `self`: there they are variables, which a match may give values.
fn k_field(c : Cxt, n : String, t : Tm) -> Tm raise ElabError {
  guard t is Pi(x, i, g, a, b) else { return k_sort(c, t).0 }
  let a = k_sort(c, a).0
  let av = c.eval(a)
  // (a projection has the levels of the struct, and no others)
  if force(av) is VData(d, _) &&
    kinstances.get(d) is Some((b, ls)) &&
    kentries.get(b) is Some(e) {
    for k, l in ls {
      add_level_goal(l, level_var(LParam(e.levels[k])), false, () => {
        "the levels of " + short_name(n)
      })
    }
  }
  let inner = c.bind(x, av)
  if b is Pi(_, _, _, _, _) && i != Expl {
    return Pi(x, i, g, a, k_field(inner, n, b))
  }
  guard force(av) is VData(d, ps) &&
    (tm_occurs(b, 0) || kinstances.contains(d)) &&
    data_info(d) is Some({ cons: [con], fields: Some(fields), .. }) else {
    return Pi(x, i, g, a, k_sort(inner, b).0)
  }
  let levels = match kinstances.get(d) {
    Some((_, ls)) => ls
    None => []
  }
  let mut cty = force(k_at(inner, k_base(con), levels).1)
  for p in ps {
    guard cty is VPi(_, _, _, dom, cl) else { break }
    // (the parameters are variables; they say the levels)
    if p.0 is VRigid(l, []) {
      k_unify(inner, dom, c.types[l])
    }
    cty = force(inst(cl, p.0))
  }
  for f in fields {
    guard cty is VPi(_, _, _, dom, cl) else { break }
    let f = k_base(d) + "::" + f
    if f == n {
      return Pi(x, i, g, a, inner.quote(dom))
    }
    let of_self = apps(
      k_at(inner, f, levels).0,
      [..ps.map(p => (inner.quote(p.0), Icit::Impl)), (Var(0), Expl)],
    )
    cty = force(inst(cl, inner.eval(of_self)))
  }
  inner.fail("internal error: " + short_name(n) + " is not a field")
}

///|
/// Check the body `raw` of `n`, whose type is checked, but may have levels
/// that are not known yet.
fn k_group_body(n : String, raw : Tm) -> Tm raise ElabError {
  with_kframe(n, () => {
    in_def(n, () => {
      let t = k_def(n, raw, globals[n].vty)
      if !later_checks.is_empty() {
        // (they may mention the function)
        let g = globals[n]
        if g.kind is GFunc(_, i, k) {
          set_global(n, { ..g, kind: GFunc(Some(t), i, k), })
        }
        run_later_checks()
        set_global(n, g)
      }
      t
    })
  })
}

///|
/// The levels of the group `names`: those written, then the ones left to be
/// found, which get names.
fn k_group_levels(
  names : Array[String],
  data : Array[String],
  types : Map[String, Tm],
  from : Int32,
  first : Int32,
  least : Array[Int32],
) -> Array[String] raise ElabError {
  let levels : Array[String] = []
  for n in names {
    let written = if k_is_field(n) &&
      kentries.get(level_owner(n)) is Some({ plain: false, levels, .. }) {
      Some(levels)
    } else if n.has_prefix("%path:") || k_is_field(n) {
      level_params.get(level_owner(n))
    } else {
      level_params.get(n)
    }
    for x in written.unwrap_or([]) {
      if checks.val.universes && !levels.contains(x) {
        levels.push(x)
      }
    }
  }
  // `raise` and `catch` do not say at which level an error is
  let mut has_error = false
  for d in data {
    if elab_globals[d].kind is GData({ is_error: true, .. }) {
      has_error = true
      if level_params.get(d) is Some([_, ..]) && checks.val.universes {
        in_def(d, () => {
          k_cxt(d).fail(
            "an error type cannot have universe levels as parameters",
          )
        })
      }
    }
  }
  let mut k = 0
  // (those of a function that is in the types of a datatype are its own)
  in_def(names[names.length() - 1], () => {
    solve_level_goals(
      from,
      first,
      least,
      if has_error {
        None
      } else {
        Some(_ => {
          k = k + 1
          while levels.contains("u_" + k.to_string()) {
            k = k + 1
          }
          let x = "u_" + k.to_string()
          levels.push(x)
          level_var(LParam(x))
        })
      },
      sig=types.values().to_array(),
    )
  })
  levels
}

///|
/// Do the arguments of the definitions (`data` and `fns`, of the types
/// `types`) determine their level `x`? Then it need not be said.
fn level_is_determined(
  x : String,
  data : Array[String],
  fns : Array[String],
  types : Map[String, Tm],
) -> Bool {
  let in_fields = (di : DataInfo) => {
    di.cons
    .iter()
    .any(c => {
      // (also in the ends of a path constructor)
      [c, path_wrapper(c)]
      .iter()
      .any(c => types.get(c) is Some(t) && level_in_fields(t, di.nparams, x))
    })
  }
  data
  .iter()
  .all(d => {
    level_determined(types[d], x) &&
    !(elab_globals[d].kind is GData(di) && in_fields(di))
  }) &&
  fns.iter().all(f => level_determined(types[f], x))
}

///|
/// The group is checked: its types (and the body of the first one) with their
/// levels. `plain`: they need not be said where it is used.
fn k_set_group(
  types : Map[String, Tm],
  body : Tm?,
  levels : Array[String],
  plain : Bool,
) -> Unit {
  for n, t in types {
    kentries.set(n, { levels, ty: t, body, plain, })
  }
  for n, t in types {
    if plain {
      set_global(n, { ..globals[n], ty: t, vty: eval([], t), })
    } else {
      // the group mentions itself at its own levels
      let own = levels.map(x => level_var(LParam(x)))
      let t2 = self_instances(t, types, own)
      kentries.set(n, {
        levels,
        ty: t2,
        body: body.map(b => self_instances(b, types, own)),
        plain,
      })
    }
  }
  if !plain {
    for n, _ in types {
      globals.remove(n)
    }
    let own = levels.map(x => level_var(LParam(x)))
    // (made before the types were complete)
    for n, _ in types {
      let n = k_instance(n, own)
      globals.remove(n)
      kpaths.remove(n)
    }
    reduces_less()
  }
  for n, _ in types {
    if n.strip_prefix("%path:") is Some(c) {
      let c = c.to_owned()
      kpaths.set(c, k_faces(c, kentries[n].ty))
    }
  }
}

///|
/// Do `th` where what `n` unfolds is unfolded.
fn[T] with_kframe(
  n : String,
  th : () -> T raise ElabError,
) -> T raise ElabError {
  push_frame(n, [n, ..unfold_deps.get(n).unwrap_or([])])
  defer ignore(pop_frame())
  th()
}

///|
/// `t` where the definitions of the group are at the levels `own`.
fn[T] self_instances(t : Tm, group : Map[String, T], own : Array[Level]) -> Tm {
  match t {
    Global(n) if group.contains(n) => Global(k_instance(n, own))
    _ => tm_map(t, x => self_instances(x, group, own))
  }
}

///|
/// The metavariable of the universe of a datatype whose signature does not
/// say its level.
fn note_result_level(t : Tm, out : Array[Int32]) -> Unit {
  if pi_result(t) is U(LMax(0, [(LMeta(m), 0)])) {
    out.push(m)
  }
}

///|
fn builtin_level(c : Cxt, ty : Tm) -> Unit raise ElabError {
  let mut l = level_zero
  let mut t = ty
  while t is Pi(_, _, _, a, b) {
    if pi_result(a) is U(l2) {
      l = l.max(l2.resolve())
    }
    t = b
  }
  if t is U(r) && !(r is (LPre | LPreType)) {
    k_unify(c, VU(r), VU(l))
  }
}

///|
/// With univalence, a datatype is not less than its indices: the equations in a
/// universe are the equivalences of its types, and an element of `D(x)` can be
/// moved to `D(y)` along any of them, which it remembers. So a datatype has to be
/// in the universes of the types of its indices (Coq's `-indices-matter`), or it
/// would have copies of larger types; a proposition, which would be in any,
/// has to have indices in `Type`. No index is in `PreType`: matches and
/// transport move the elements of a datatype along its indices.
fn small_indices(
  c : Cxt,
  d : String,
  di : DataInfo,
  ty : Tm,
) -> Unit raise ElabError {
  let mut c = c
  let mut t = ty
  let res = pi_result(ty)
  for k = 0; k < di.nparams + di.nindices; k = k + 1 {
    guard t is Pi(x, _, _, a, b) else { return }
    if k >= di.nparams {
      let (_, s) = k_sort(c, a)
      let names = c.names
      k_no_pre(c, s, "an index of a datatype")
      match (s, res) {
        _ if cubical_level.val != 1 => ()
        (KType(l), U(l2)) =>
          require_below(l, l2, () => {
            k_base(d) +
            " has an index of type " +
            show_tm(names, map_levels(a, l => l.known())) +
            ", which is in " +
            show_universe(l.known()) +
            ", so it cannot be in " +
            show_universe(l2.known()) +
            " (with cubical, it has copies of the equations between the indices)"
          })
        (KType(l), _) => k_unify(c, VU(level_zero), VU(l))
        _ => ()
      }
    }
    c = c.bind(x, c.eval(a))
    t = b
  }
}

///|
/// Are the arguments of a function of the type `t` all in the interval?
fn only_dimensions(t : Tm) -> Bool {
  match t {
    Pi(_, _, _, a, b) => a is Global("%I") && only_dimensions(b)
    _ => true
  }
}

///|
/// The type of the constructor `con` of the datatype `d` (of type `dty`): the
/// universes of its arguments are below that of `d`, unless `d` is a
/// proposition.
fn k_constructor(
  d : String,
  di : DataInfo,
  con : String,
  dty : Tm,
) -> Tm raise ElabError {
  let mut c = k_cxt(con)
  let mut t = raw_type(con)
  // the parameters are those of the datatype
  let mut d2 = dty
  let binders : Array[(String, Icit, Bool, Tm)] = []
  for _ in 0..<di.nparams {
    guard t is Pi(x, i, g, _, b) && d2 is Pi(_, _, _, a, b2) else { break }
    binders.push((x, i, g, a))
    c = c.bind(x, c.eval(a))
    t = b
    d2 = b2
  }
  let res = pi_result(d2)
  while t is Pi(x, i, g, a, b) {
    let (a, s) = k_sort(c, a)
    let names = c.names
    match (s, res) {
      // the dimensions of a path constructor
      _ if a is Global("%I") && is_path_con(con) && only_dimensions(b) => ()
      (KPre | KPreType, _) =>
        k_no_pre(c, s, "an argument of " + short_name(con))
      (KType(l), U(l2)) =>
        require_below(l, l2, () => {
          "the constructor " +
          short_name(con) +
          " takes " +
          (if x == "_" { "" } else { x + " : " }) +
          show_tm(names, map_levels(a, l => l.known())) +
          ", which is in " +
          show_universe(l.known()) +
          ", so " +
          k_base(d) +
          " cannot be in " +
          show_universe(l2.known()) +
          "\nhint: `enum D : .. -> " +
          show_universe(l.known()) +
          "` declares a datatype of that universe"
        })
      _ => ()
    }
    binders.push((x, i, g, a))
    c = c.bind(x, c.eval(a))
    t = b
  }
  let (r, _) = k_sort(c, t)
  let mut out = r
  for k = binders.length() - 1; k >= 0; k = k - 1 {
    let (x, i, g, a) = binders[k]
    out = Pi(x, i, g, a, out)
  }
  out
}

///|
/// The type of the path constructor `con` as a path (`path_wrapper`), after
/// its type as a constructor, `cty`: the ends are terms of the datatype. This
/// gives the boundary of the constructor.
fn k_path_con(con : String, cty : Tm) -> Tm raise ElabError {
  let mut c = k_cxt(con)
  let mut t = raw_type(path_wrapper(con))
  // the parameters and arguments are those of the constructor
  let mut cty = cty
  let binders : Array[(String, Icit, Bool, Tm)] = []
  for _ in 0..<path_args(con) {
    guard t is Pi(x, i, g, _, b) && cty is Pi(_, _, _, a, b2) else { break }
    binders.push((x, i, g, a))
    c = c.bind(x, c.eval(a))
    t = b
    cty = b2
  }
  let (r, _) = k_sort(c, t)
  let mut out = r
  for k = binders.length() - 1; k >= 0; k = k - 1 {
    let (x, i, g, a) = binders[k]
    out = Pi(x, i, g, a, out)
  }
  kpaths.set(con, k_faces(con, out))
  out
}

///|
/// The number of parameters and arguments of a path constructor, without its
/// dimensions.
fn path_args(con : String) -> Int32 {
  match elab_globals[path_wrapper(con)].kind {
    GFunc(_, _, n) => n
    _ => 0
  }
}

///|
/// The boundary of the path constructor `con`, which is a path of type `ty`.
fn k_faces(con : String, ty : Tm) -> PathCon {
  let mut c = k_cxt(con)
  let mut t = ty
  for _ in 0..<path_args(con) {
    guard t is Pi(x, _, _, a, b) else { break }
    c = c.bind(x, c.eval(a))
    t = b
  }
  let { cxt, faces, .. } = path_boundary(c, c.eval(t))
  { total: cxt.lvl, faces: faces.map(f => (cxt.quote(f.0), cxt.quote(f.1))), }
}

///|
fn k_cxt(n : String) -> Cxt {
  empty_cxt(def_pos(n))
}

///|
/// The definition being checked.
let kcurrent : Ref[String] = @percheck.kernel.cell("")

///|
/// Errors of the kernel are at the definition `n`.
fn[T] in_def(n : String, th : () -> T raise ElabError) -> T raise ElabError {
  let before = kcurrent.val
  kcurrent.val = n
  defer {
    kcurrent.val = before
  }
  th() catch {
    ElabError(p, m) => {
      if p.line != 0 && m.contains("\nhint: this is an error because of") {
        raise ElabError(p, m)
      }
      raise ElabError(
        def_pos(n),
        "in " +
        show_def(n) +
        ": " +
        m +
        (if m.contains("<unknown ") {
          "\nhint: <unknown e> is what `e` gives when it runs, which types cannot say; `let x = e` gives it a name" +
          safe_hint("purity")
        } else if checks.val.universes {
          safe_hint("type-in-type")
        } else if checks.val.termination {
          safe_hint("termination")
        } else {
          safe_hint("purity")
        }),
      )
    }
  }
}

// ---------------------------------------------------------------------------
// Bodies

///|
/// Check the body of the function `n`.
fn k_body(n : String) -> Unit raise ElabError {
  let e = kentries[n]
  guard e.body is None && raw_body(n) is Some(raw) else { return }
  let from = level_goals.length()
  let first = metas.length()
  let t = with_kframe(n, () => {
    in_def(n, () => {
      let t = k_def(n, raw, eval([], e.ty))
      solve_level_goals(from, first, [], None)
      map_levels(t, l => l.resolve())
    })
  })
  e.body = Some(t)
  install_body(n)
  if !later_checks.is_empty() {
    let from = level_goals.length()
    let first = metas.length()
    with_kframe(n, () => {
      in_def(n, () => {
        run_later_checks()
        solve_level_goals(from, first, [], None)
      })
    })
  }
}

///|
fn k_def(n : String, body : Tm, ty : Val) -> Tm raise ElabError {
  if checks.val.termination &&
    partial_fns.contains(n) &&
    is_user_def(n) &&
    !inhabited(k_cxt(n), ty, 0) {
    k_cxt(n).fail(
      "it is partial, and the type " +
      k_cxt(n).show(ty) +
      " is not known to be inhabited",
    )
  }
  let before = kclosure.val
  kclosure.val = -1
  defer {
    kclosure.val = before
  }
  // (`main` and tests say which errors they raise, and are not functions)
  let (t, run) = k_running(
    () => k_function(k_cxt(n), ty, () => k_check(k_cxt(n), body, ty)),
    keep=false,
  )
  set_purity(n, run)
  t
}

///|
/// The checked body of `n` is what `n` computes to.
fn install_body(n : String) -> Unit {
  let e = kentries[n]
  guard e.body is Some(t) else { return }
  let (imperative, arity) = match elab_globals[n].kind {
    GFunc(_, i, k) => (i, k)
    _ => (false, 0)
  }
  // code with `ctl` operations is run as the elaborator translated it
  // (ctl.mbt), if nothing with a universe level, which is not known there, is
  // involved
  let t = match (raw_body(n), elab_globals[n].kind) {
    (Some(raw), GFunc(Some(b), _, _)) if has_marks(raw) =>
      if !loses_levels(b, Map([])) {
        k_adopt(b)
        b
      } else if is_ctl_code(raw) {
        return
      } else {
        hoist_splices(t)
      }
    _ => hoist_splices(t)
  }
  if e.plain {
    set_global(n, { ..globals[n], kind: GFunc(Some(t), imperative, arity), })
  }
}

///|
/// Does the elaborator's term `t` have universes, or mention something that
/// is at some level?
fn loses_levels(t : Tm, seen : Map[String, Bool]) -> Bool {
  if has_universe(t) {
    return true
  }
  let ms : Map[String, Bool] = Map([])
  mentioned(t, ms)
  for m, _ in ms {
    if seen.contains(m) {
      continue
    }
    seen.set(m, true)
    match kentries.get(m) {
      Some(e) => if !e.plain { return true }
      // (made by the elaborator, as the translation of a function)
      None => if raw_body(m) is Some(b) && loses_levels(b, seen) { return true }
    }
  }
  false
}

///|
/// Is `t` translated, as it performs or handles `ctl` operations?
fn is_ctl_code(t : Tm) -> Bool {
  tm_has(t, x => {
    match x {
      App(App(Global("%mbody" | "%mcall"), row, _), _, _) if row_is_ctl(row) =>
        Some(true)
      Global(n) => Some(n == "%handle")
      _ => None
    }
  })
}

///|
/// Everything that `names` mention, and they themselves.
fn reachable(names : Array[String]) -> Map[String, Bool] {
  let out : Map[String, Bool] = Map([])
  let todo = names.copy()
  while todo.pop() is Some(n) {
    if out.contains(n) || !elab_globals.contains(n) {
      continue
    }
    out.set(n, true)
    let ms : Map[String, Bool] = Map([])
    mentioned(raw_type(n), ms)
    if raw_body(n) is Some(b) {
      mentioned(b, ms)
    }
    match elab_globals[n].kind {
      GData(di) =>
        for c in di.cons {
          todo.push(c)
          // (the functions in the boundary of a path constructor)
          todo.push(path_wrapper(c))
        }
      GCon(ci) => todo.push(ci.data)
      _ => ()
    }
    for m, _ in ms {
      todo.push(m)
    }
  }
  out
}

///|
/// The globals of the kernel, when it does not run.
let kernel_globals : Map[String, GEntry] = @percheck.kernel.map()

///|
/// Check the definitions of the package.
fn run_kernel() -> Unit raise ElabError {
  if !checks.val.universes && !checks.val.termination && !checks.val.purity {
    return
  }
  in_kernel(() => {
    k_definitions(elab_globals.keys().filter(is_user_def).to_array())
  })
}

///|
/// Check the definitions `names`, and what they use, in the order in which
/// the elaborator defined them. (The levels of a function may be found from its
/// body, so its uses are checked after it.)
fn k_definitions(names : Array[String]) -> Unit raise ElabError {
  let need = reachable(names)
  for n in def_order {
    if need.contains(n) {
      k_signature(n, with_body=true)
      k_body(n)
    }
  }
  k_recheck()
  // the types that no function uses
  for n in names {
    k_signature(n)
  }
}

///|
/// Do `th` with the globals of the kernel; those of the elaborator are then
/// `elab_globals`.
fn in_kernel(th : () -> Unit raise ElabError) -> Unit raise ElabError {
  for n, g in globals {
    // (the type of a lemma may be registered before its proof solves the
    // last metavariables)
    elab_globals.set(
      n,
      if has_metas(g.ty) {
        { ..g, ty: zonk(0, g.ty), }
      } else {
        g
      },
    )
  }
  let saved_metas = metas.copy()
  let saved_solved = solved_metas.copy()
  metas.clear()
  solved_metas.clear()
  globals.clear()
  for n, g in kernel_globals {
    globals.set(n, g)
  }
  constants.clear()
  reduces_less()
  // (the kernel finds it again)
  kstate.clear()
  kernel_on.val = true
  let res : Result[Unit, ElabError] = try {
    th()
    Ok(())
  } catch {
    e => Err(e)
  }
  kernel_on.val = false
  kernel_globals.clear()
  for n, g in globals {
    kernel_globals.set(n, g)
  }
  globals.clear()
  for n, g in elab_globals {
    globals.set(n, g)
  }
  metas.clear()
  metas.append(saved_metas)
  solved_metas.clear()
  solved_metas.append(saved_solved)
  constants.clear()
  reduces_less()
  match res {
    Ok(_) => ()
    Err(e) => raise e
  }
}

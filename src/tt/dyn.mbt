///|
/// Trait objects. `&Tr` is the dependent struct
///
///     struct &Tr { ty : Type; inst : Tr(ty); val : ty }
///
/// generated on first use: a value of some type with its instance of `Tr`.
/// A value whose type has an instance is packed where an `&Tr` is expected
/// (`let x : &Show = 1`), and `&Tr` has an instance of `Tr` (and of its
/// supertraits) whose methods call those of the packed instance, so methods
/// (`x.to_string()`) and bounds (`println(x)`) work as for any type.
///
/// As in MoonBit, the trait must be object safe: `Self : Type`, and every
/// method (of the trait and its supertraits) takes `Self` as its first
/// parameter only, and is not generic.
fn dyn_name(tr : String) -> String {
  "&" + tr
}

///|
/// Why trait `tr` cannot be used for trait objects (`None`: it can).
fn object_safety_problem(tr : String) -> String? {
  match st.traits.get(tr) {
    Some({ kind: U(_), .. }) => ()
    Some(_) => return Some("its Self is not a type")
    None => return Some(tr + " is not a trait")
  }
  for s in trait_supers(tr) {
    match object_safety_problem(s) {
      Some(why) => return Some("its supertrait " + s + ": " + why)
      None => ()
    }
  }
  for m in trait_method_names(tr) {
    // the method's type in the context [Self, inst], after the handlers of its
    // effects
    let mut ty = trait_method_type(tr, m)
    let mut caps = 0
    while ty is Some(Pi(_, Inst, _, _, rest)) {
      ty = Some(rest)
      caps = caps + 1
    }
    match ty {
      Some(Pi(_, Expl, _, Var(self_ix), rest)) if self_ix == 1 + caps &&
        !tm_occurs(rest, 2 + caps) => ()
      Some(Pi(_, Impl, _, _, _)) =>
        return Some("the method " + m + " is generic")
      _ =>
        return Some(
          "the method " + m + " does not take Self as its first parameter only",
        )
    }
  }
  None
}

///|
/// Declare `&tr` (once), with its instances.
fn ensure_dyn(cxt : Cxt, tr : String) -> Unit raise ElabError {
  let d = dyn_name(tr)
  if globals.contains(d) {
    return
  }
  ensure(cxt, tr)
  match object_safety_problem(tr) {
    Some(why) => cxt.fail("&" + tr + " is not a trait object type: " + why)
    None => ()
  }
  let p = cxt.pos
  as_declaration(() => {
    elab_struct_decl({
      pos: p,
      name: d,
      impl_params: [],
      params: None,
      fields: [
        (p, "%ty", EType(p)),
        (p, "%inst", EApp(p, EVar(p, tr), None, Some([EVar(p, "%ty")]))),
        (p, "%val", EVar(p, "%ty")),
      ],
    })
  })
  // the instances of `tr` and of its supertraits
  let top = (a0 : Tm) => App(Global(d + "::%inst"), a0, Expl)
  dyn_instances(d, tr, top)
}

///|
/// The instance of `tr` for `d` (and those of its supertraits), whose
/// packed instance is `get_inst(x)` for a value `x : d`.
fn dyn_instances(d : String, tr : String, get_inst : (Tm) -> Tm) -> Unit {
  let key = instance_name(tr, d)
  if globals.contains(key) {
    return
  }
  register(
    key,
    App(Global(tr), Global(d), Expl),
    GFunc(Some(dyn_dict(d, tr, get_inst)), false, 0),
  )
  map_push(st.instances, tr, key)
  map_push(st.instance_heads, tr, d)
  for s in trait_supers(tr) {
    dyn_instances(d, s, super_inst(d, tr, s, get_inst))
  }
}

///|
/// Fail if `d` is for a trait object that has the methods of the trait already:
/// `impl G for &G`, or for a trait that has `G` among its supertraits.
fn check_not_dyn_instance(
  cxt : Cxt,
  d : @parser.ImplDecl,
) -> Unit raise ElabError {
  guard d.for_ty is EUn(_, "&", EVar(_, tr)) else { return }
  ensure(cxt, tr)
  letrec has = (t : String) => t == d.trait_name || trait_supers(t).any(has)
  if has(tr) {
    cxt.fail(
      "duplicate impl of " +
      d.trait_name +
      " for &" +
      tr +
      ": a trait object has the methods of its trait",
    )
  }
}

///|
/// `tr::super$s[x.ty](get_inst(x))`: the instance of the supertrait.
fn super_inst(
  d : String,
  tr : String,
  s : String,
  get_inst : (Tm) -> Tm,
) -> (Tm) -> Tm {
  a0 => {
    App(
      App(Global(tr + "::super$" + s), App(Global(d + "::%ty"), a0, Expl), Impl),
      get_inst(a0),
      Inst,
    )
  }
}

///|
/// The dictionary of `tr` at `Self = d`: each method unpacks its first
/// argument and calls the packed instance's method.
fn dyn_dict(d : String, tr : String, get_inst : (Tm) -> Tm) -> Tm {
  let args : Array[(Tm, Icit)] = [(Global(d), Impl)]
  for f in data_info(tr).unwrap().fields.unwrap() {
    if f.has_prefix("super$") {
      let s = f.unsafe_substring(start=6, end=f.length())
      args.push((dyn_dict(d, s, super_inst(d, tr, s, get_inst)), Expl))
      continue
    }
    // the handlers that the method gets, and the number of its explicit
    // parameters
    let caps : Array[String] = []
    let mut n = 0
    let mut t = trait_method_type(tr, f).unwrap()
    while t is Pi(x, Inst | Expl as i, _, _, b) {
      if i is Inst {
        caps.push(x)
      } else {
        n = n + 1
      }
      t = b
    }
    let a0 = Var(n - 1)
    let mut call = App(
      App(Global(tr + "::" + f), App(Global(d + "::%ty"), a0, Expl), Impl),
      get_inst(a0),
      Inst,
    )
    for i = 0; i < caps.length(); i = i + 1 {
      call = App(call, Var(n + caps.length() - 1 - i), Inst)
    }
    call = App(call, App(Global(d + "::%val"), a0, Expl), Expl)
    for i = 1; i < n; i = i + 1 {
      call = App(call, Var(n - 1 - i), Expl)
    }
    let mut body = call
    for i = n - 1; i >= 0; i = i - 1 {
      body = Lam("a" + i.to_string(), Expl, i == 0, body)
    }
    for i = caps.length() - 1; i >= 0; i = i - 1 {
      body = Lam(caps[i], Inst, false, body)
    }
    args.push((body, Expl))
  }
  apps(Global(tr + "::mk"), args)
}

///|
/// Pack `t : aty` where an `&tr` is expected and `aty` is not one.
fn pack_dyn(cxt : Cxt, t : Tm, aty : Val, ty : Val) -> Tm? raise ElabError {
  match force(ty) {
    VData(d, []) if d.has_prefix("&") && head_name(aty) != Some(d) => {
      let tr = d.unsafe_substring(start=1, end=d.length())
      let a = cxt.quote(aty)
      let m = cxt.fresh_meta()
      add_pending(cxt, m, cxt.eval(App(Global(tr), a, Expl)))
      Some(apps(Global(d + "::mk"), [(a, Expl), (m, Expl), (t, Expl)]))
    }
    _ => None
  }
}

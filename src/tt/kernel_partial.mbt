///|
/// What may not return a value (doc/mbtpp/safe.md): `abort`, `xs[i]`, a
/// foreign function, a `#partial` function. With `termination(on)`, its type
/// must be inhabited (as for `partial` in Lean): it can then stand for some
/// unknown value of that type, and proves nothing.
///
/// It is so where it is used, since `abort` returns any type; a function of
/// the Prelude that breaks the rule itself (`Option::unwrap`) is partial
/// too.

///|
/// The functions of the Prelude that may not return a value, found by the
/// kernel.
let kpartial : Map[String, Bool] = @percheck.kernel.map()

///|
/// The primitives that always return a value of their result type, whatever
/// it is.
fn is_total_prim(n : String) -> Bool {
  n is ("%quote" | "%splice" | "%raise" | "%app" | "Code::run") ||
  is_cubical_prim(n)
}

///|
/// May a call of `n` not return?
fn may_not_return(n : String) -> Bool {
  if kpartial.contains(n) {
    return true
  }
  match elab_globals.get(n) {
    // (the package of a function checks that its type is inhabited)
    Some({ kind: GPrim(p, _), .. }) =>
      p != "%axiom" && !is_total_prim(n) && !foreign.contains(n)
    // a function of an imported package
    Some({ kind: GFunc(None, _, _), .. }) => !raw_bodies.contains(n)
    _ => false
  }
}

///|
/// `n`, applied to `args`, has the type `ty` here.
fn k_partial_use(
  c : Cxt,
  n : String,
  args : Array[(Tm, Icit)],
  ty : Val,
) -> Unit raise ElabError {
  if !checks.val.termination || !may_not_return(k_base(n)) {
    return
  }
  // `for x in xs` reads the elements of `xs`, which are there
  if n == prelude_fn("Array::op_get") &&
    args is [_, (Var(ix), _), ..] &&
    c.names[c.lvl - 1 - ix].has_prefix("%xs$") {
    return
  }
  // a `mut` field always has a value (see `mut_box`)
  if n == prelude_fn("Array::op_get") &&
    args is [_, (b, _), (Lit(LInt(0)), _)] &&
    flatten_app(b).0 is Global(fd) &&
    mut_fields.contains(k_base(fd)) {
    return
  }
  if !inhabited(c, ty, 0) {
    if !is_user_def(kcurrent.val) {
      kpartial.set(kcurrent.val, true)
      return
    }
    c.fail(
      show_partial(n) +
      " may not return a value, and the type " +
      c.show(ty) +
      " is not known to be inhabited" +
      (if n == prelude_fn("Array::op_get") {
        "\nhint: `xs.get(i)` gives an Option"
      } else {
        ""
      }),
    )
  }
}

///|
fn show_partial(n : String) -> String {
  match n {
    "Array::op_get" => "`xs[i]`"
    _ => n
  }
}

///|
/// The variables (a function, and a level in its body) that show that some
/// type is inhabited. The term does not mention them, but it needs them.
let hypotheses : Map[(String, Int32), Bool] = @percheck.kernel.map()

///|
/// `n$m` is `n`, translated (ctl.mbt).
fn base_function(n : String) -> String {
  let n = k_base(n)
  if n.has_suffix("$m") {
    n.unsafe_substring(start=0, end=n.length() - 2)
  } else {
    n
  }
}

///|
/// Is an element of the type `ty` found in the context? A small search:
/// hypotheses, constructors, constant functions.
fn inhabited(c : Cxt, ty0 : Val, depth : Int32) -> Bool {
  if depth > 6 {
    return false
  }
  let ty = force(ty0)
  // unknown (a metavariable of the search)
  if ty is VFlex(_, _) {
    return false
  }
  for l = c.lvl - 1; l >= 0; l = l - 1 {
    let param = (base_function(kcurrent.val), l)
    // (its calls may loop, see `ignores_param`)
    if ignored_params.contains(param) {
      continue
    }
    if inhabited_by(c, c.types[l], ty, depth) {
      hypotheses.set(param, true)
      return true
    }
  }
  match ty {
    VU(_) | VProp => true
    VPi(x, _, _, a, cl) =>
      inhabited(c.bind(x, a), inst(cl, v_var(c.lvl)), depth)
    // a function that raises errors may always do so, if there is an error
    VRaises(r, _) =>
      row_flat(codomain_row(ty)).0
      .iter()
      .any(i => {
        force(i) is VData("%Exn", [(e, _)]) && inhabited(c, e, depth + 1)
      }) ||
      inhabited(c, r, depth)
    VData(
      "Int"
      | "String"
      | "Char"
      | "Bool"
      | "Unit"
      | "Double"
      | "Int64"
      | "UInt"
      | "UInt64"
      | "Byte"
      | "Float"
      | "BigInt"
      | "Error"
      | "Array"
      | "Json"
      | "%I"
      | "%Any",
      _
    ) => true
    VData("Code", [(a, _)]) => inhabited(c, a, depth + 1)
    // a constant path, if the line of types is constant (`x` in a line from
    // `A` to `B` may be sent to another element than `x`)
    VData("%PathP", [(line, _), (x, _), (y, _)]) =>
      !var_exists(c.bind("i", interval()).quote(ap(line, v_var(c.lvl))), 0, ix => {
        ix == 0
      }) &&
      c.try_unify(x, y)
    VData(d, sp) =>
      match data_info(d) {
        Some(di) =>
          di.cons
          .iter()
          .any(con => {
            let snap = snapshot_metas()
            let ok = built_by(c, d, con, sp, depth)
            if !ok {
              restore_metas(snap)
            }
            ok
          })
        None => false
      }
    _ => false
  }
}

///|
/// Does an element of the type `hty` give one of `ty`: itself, a result (if
/// it is a function), or a field (`Default(T)`)?
fn inhabited_by(c : Cxt, hty0 : Val, ty : Val, depth : Int32) -> Bool {
  let hty = force(c.subst(hty0))
  if hty is VFlex(_, _) || is_any(hty) {
    return false
  }
  if (hty is VU(_)) != (ty is VU(_)) && ty is VU(_) {
    return true
  }
  if c.try_unify(ty, hty) {
    return true
  }
  match hty {
    VPi(_, _, _, a, cl) => {
      let snap = snapshot_metas()
      let m = c.eval(c.fresh_meta())
      let r = strip_total(inst(cl, m))
      if r is Some(r) &&
        inhabited_by(c, r, ty, depth) &&
        inhabited(c, a, depth + 1) {
        return true
      }
      restore_metas(snap)
      false
    }
    VData(d, sp) =>
      match data_info(d) {
        Some({ fields: Some(_), nparams, cons: [con], .. }) if depth < 3 &&
          sp.length() == nparams &&
          globals.get(con) is Some(g) => {
          let mut t = g.vty
          for a in sp {
            guard force(t) is VPi(_, _, _, _, cl) else { return false }
            t = inst(cl, a.0)
          }
          let mut k = 0
          while force(t) is VPi(_, _, _, a, cl) {
            let snap = snapshot_metas()
            // (a `ctl` operation may give no value, which the type of the
            // field does not say)
            if !is_ctl_field(d, k) &&
              inhabited_by(c, mut_box(d, k, a), ty, depth + 1) {
              return true
            }
            restore_metas(snap)
            k = k + 1
            // (a field that the later ones depend on is not looked into)
            guard !tm_occurs(cl.body, 0) else { return false }
            t = inst(cl, v_var(c.lvl))
          }
          false
        }
        _ => false
      }
    _ => false
  }
}

///|
/// Is the field `k` of `d` a `ctl` operation of the effect `d`?
fn is_ctl_field(d : String, k : Int32) -> Bool {
  effect_decls.get(k_base(d)) is Some(ops) &&
  k < ops.length() &&
  effect_ops[ops[k]].ctl
}

///|
/// The result of a function that returns one: without errors nor effects
/// (an effect variable may be any of them).
fn strip_total(ty : Val) -> Val? {
  match force(ty) {
    VRaises(r, _) as t =>
      match row_flat(codomain_row(t)) {
        ([], VData("%RowNil", _)) => Some(r)
        _ => None
      }
    t => Some(t)
  }
}

///|
/// The type of the value in the field `k` of the datatype `d`, declared with
/// the type `a`: a `mut` field is stored in an array of one element.
fn mut_box(d : String, k : Int32, a : Val) -> Val {
  match (data_info(d), force(a)) {
    (Some({ fields: Some(fs), .. }), VData("Array", [(t, _)])) if k <
      fs.length() &&
      mut_fields.contains(d + "::" + fs[k]) => t
    _ => a
  }
}

///|
/// Does the constructor `con` of `d` build an element of its datatype at `sp`?
fn built_by(
  c : Cxt,
  d : String,
  con : String,
  sp : Spine,
  depth : Int32,
) -> Bool {
  guard con_info(con) is Some(ci) && globals.get(con) is Some(g) else {
    return false
  }
  let mut t = g.vty
  for k = 0; k < ci.nparams; k = k + 1 {
    guard force(t) is VPi(_, _, _, _, cl) && k < sp.length() else {
      return false
    }
    t = inst(cl, sp[k].0)
  }
  let args : Array[(Val, Val)] = []
  while force(t) is VPi(_, _, _, a, cl) {
    let m = c.eval(c.fresh_meta())
    args.push((m, mut_box(d, args.length(), a)))
    t = inst(cl, m)
  }
  guard force(t) is VData(_, rsp) else { return false }
  for k = ci.nparams; k < sp.length() && k < rsp.length(); k = k + 1 {
    if !c.try_unify(sp[k].0, rsp[k].0) {
      return false
    }
  }
  args
  .iter()
  .all(a => !(force(a.0) is VFlex(_, _)) || inhabited(c, a.1, depth + 1))
}

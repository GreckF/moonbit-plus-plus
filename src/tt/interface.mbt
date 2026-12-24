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
  let why = (f : () -> String? raise ElabError) => {
    f() catch {
      ElabError(_, msg) => Some(msg)
    }
  }
  {
    decls: r.decls.mapi((k, d) => {
      why(() => interface_problem(d.inner(), "%i" + k.to_string()))
    }),
    impls: r.impls.mapi((k, i) => {
      why(() => interface_impl_problem(i, "%impl" + k.to_string()))
    }),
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
      // (the levels are what the kernel found)
      let ty = match kentries.get(n) {
        Some(e) => e.ty
        None => g.ty
      }
      if is_plain_type(ty, k) {
        None
      } else {
        Some("in its source, its type is " + show_tm([], ty))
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
/// Is `ty` the kind of a type with `k` implicit type parameters, in the first
/// universe when they are?
fn is_plain_type(ty : Tm, k : Int32) -> Bool {
  let mut ty = ty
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

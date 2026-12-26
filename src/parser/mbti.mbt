///|
/// Import of MoonBit package interfaces (`.mbti` files).
///
/// Each item of the interface becomes a MoonBit++ declaration whose
/// functions are external (`"@mbt:<package>.<name>"`): they have a type but
/// no definition, so they never reduce during type checking. Names of the
/// package are qualified as `@alias.name`; methods of types from other
/// packages (e.g. `Array::all`) keep their `Type::method` name.
pub(all) struct MbtiResult {
  decls : Array[Decl]
  /// Items that could not be translated (first line of each).
  skipped : Array[String]
  /// The impls of the interface, resolved by `external_impls` once the
  /// traits of all imported packages are known.
  impls : Array[MbtiImpl]
  /// Re-exported items (`pub using`), resolved like the impls.
  usings : Array[MbtiUsing]
}

///|
/// `pub using @q {type T as U}`: `name` (`@alias.U`) is `target` (`@q.T`,
/// or `T` for `@builtin`).
pub(all) struct MbtiUsing {
  pos : Pos
  name : String
  target : String
  is_type : Bool
}

///|
/// `impl[K : Show] Show for Map[K]` of an interface, with qualified names.
pub(all) struct MbtiImpl {
  pos : Pos
  params : Array[Binder]
  trait_name : String
  for_ty : Expr
  /// The first line of the item (for the list of skipped items).
  text : String
}

///|
priv struct MbtiItem {
  line : Int32
  text : String
  attrs : Array[String]
}

///|
/// Split an interface into top-level items: an item starts at column 1 and
/// continues over indented lines and closing braces. Attribute lines
/// (`#deprecated`, ...) are attached to the following item.
/// The imports: the path, and the name that the interface uses (`@name.T`).
fn mbti_items(src : String) -> (Array[(String, String)], Array[MbtiItem]) {
  let lines = src
    .split("\n")
    .map(l => l.to_owned().trim_end(chars="\r").to_owned())
    .to_array()
  let imports : Array[(String, String)] = []
  let items : Array[MbtiItem] = []
  let mut attrs : Array[String] = []
  let mut i = 0
  while i < lines.length() {
    let line = lines[i]
    let t = line.trim(chars=" \t").to_owned()
    if t == "" || t.has_prefix("//") || t.has_prefix("package ") {
      i = i + 1
      continue
    }
    if t.has_prefix("#") {
      attrs.push(t)
      i = i + 1
      continue
    }
    // `import( ... )`, or `import { ... }` in newer interfaces
    if t.has_prefix("import(") || t.has_prefix("import {") {
      let close = if t.has_prefix("import(") { ")" } else { "}" }
      i = i + 1
      while i < lines.length() && lines[i].trim(chars=" \t").to_owned() != close {
        let q = lines[i].trim(chars=" \t\",").to_owned()
        // `"path" @alias` is possible
        let path = match q.find("\"") {
          Some(k) => q.unsafe_substring(start=0, end=k)
          None => q
        }
        let name = match q.rev_find("@") {
          Some(k) if k > path.length() =>
            q.unsafe_substring(start=k + 1, end=q.length())
          _ => last_segment(path)
        }
        if path != "" {
          imports.push((path, name))
        }
        i = i + 1
      }
      i = i + 1
      continue
    }
    let start = i
    let buf = StringBuilder()
    buf.write_string(line)
    i = i + 1
    while i < lines.length() &&
          (
            lines[i].has_prefix(" ") ||
            lines[i].has_prefix("\t") ||
            lines[i].has_prefix("}")
          ) {
      buf.write_char('\n')
      // attributes inside an item (e.g. on trait methods) are dropped
      let inner = lines[i].trim(chars=" \t").to_owned()
      if !inner.has_prefix("#") {
        buf.write_string(lines[i])
      }
      i = i + 1
    }
    items.push({ line: start + 1, text: buf.to_string(), attrs, })
    attrs = []
  }
  (imports, items)
}

///|
pub fn last_segment(path : String) -> String {
  match path.rev_find("/") {
    Some(k) => path.unsafe_substring(start=k + 1, end=path.length())
    None => path
  }
}

///|
/// Apply `f` to every name of an expression in a type that is not in `bound`
/// (nor bound in the expression): it gets the number of implicit arguments
/// of the name, or -1 for the trait of `&Tr`.
fn map_free_names(
  e : Expr,
  bound : Array[String],
  f : (Pos, String, Int32) -> Expr,
) -> Expr {
  let go = (x : Expr) => map_free_names(x, bound, f)
  let opt = (x : Expr?) => x.map(go)
  let all = (xs : Array[Expr]) => xs.map(go)
  match e {
    EVar(p, n) => if bound.contains(n) { e } else { f(p, n, 0) }
    EApp(p, EVar(q, n), Some(i), x) if !bound.contains(n) =>
      EApp(p, f(q, n, i.length()), Some(all(i)), x.map(all))
    EApp(p, h, i, x) => EApp(p, go(h), i.map(all), x.map(all))
    ELevels(p, h, ls) => ELevels(p, go(h), ls)
    EPi(p, impls, expl, cod, raises) => {
      let (impls, bound) = map_binders(impls, bound, f)
      let (expl, bound) = match expl {
        Some(bs) => {
          let (bs, bound) = map_binders(bs, bound, f)
          (Some(bs), bound)
        }
        None => (None, bound)
      }
      EPi(
        p,
        impls,
        expl,
        map_free_names(cod, bound, f),
        raises.map(x => map_free_names(x, bound, f)),
      )
    }
    ELam(p, impls, expl, ret, body) => {
      let (impls, bound) = map_binders(impls, bound, f)
      let (expl, bound) = map_binders(expl, bound, f)
      ELam(
        p,
        impls,
        expl,
        ret.map(x => map_free_names(x, bound, f)),
        map_free_names(body, bound, f),
      )
    }
    EIf(p, c, a, b) => EIf(p, go(c), go(a), opt(b))
    EMatch(p, x, ret, arms) => {
      let ret = ret.map(r => {
        // (`as x in T return R`: `T` binds variables)
        let bound = match r.as_name {
          Some(x) => [..bound, x]
          None => bound
        }
        let bound = match r.in_ty {
          Some(t) => {
            let bound = bound.copy()
            pattern_like_names(t, bound)
            bound
          }
          None => bound
        }
        {
          ..r,
          in_ty: r.in_ty.map(x => map_free_names(x, bound, f)),
          ret: r.ret.map(x => map_free_names(x, bound, f)),
        }
      })
      EMatch(
        p,
        go(x),
        ret,
        arms.map(a => {
          let bound = bound.copy()
          let pat = map_pat_names(a.pat, bound, f)
          {
            ..a,
            pat,
            cond: a.cond.map(x => map_free_names(x, bound, f)),
            rhs: a.rhs.map(x => map_free_names(x, bound, f)),
          }
        }),
      )
    }
    EAnn(p, a, b) => EAnn(p, go(a), go(b))
    EField(p, a, x) => EField(p, go(a), x)
    EMethod(p, a, m, i, x) => EMethod(p, go(a), m, i.map(all), all(x))
    EBin(p, op, a, b) => EBin(p, op, go(a), go(b))
    EUn(p, "&", EVar(q, n)) => EUn(p, "&", f(q, n, -1))
    EUn(p, op, a) => EUn(p, op, go(a))
    ETuple(p, es) => ETuple(p, all(es))
    EArray(p, es) => EArray(p, all(es))
    ESys(p, xs) => ESys(p, xs.map(x => (go(x.0), go(x.1))))
    EStruct(p, xs) => EStruct(p, xs.map(x => (x.0, go(x.1))))
    ETagged(p, l, x, o) => ETagged(p, l, go(x), o)
    EIs(p, x, pat) => EIs(p, go(x), map_pat_names(pat, bound.copy(), f))
    EEff(p, a, b) => EEff(p, go(a), go(b))
    // (these are not in types; safe packages compare what the names mean in
    // the end, see `check_meanings` in tt/interface.mbt)
    _ => e
  }
}

///|
/// `map_free_names` in the types of binders, and `bound` with these.
fn map_binders(
  bs : Array[Binder],
  bound : Array[String],
  f : (Pos, String, Int32) -> Expr,
) -> (Array[Binder], Array[String]) {
  let bound = bound.copy()
  let bs = bs.map(b => {
    let b2 = {
      ..b,
      ty: b.ty.map(t => map_free_names(t, bound, f)),
      kind: match b.kind {
        Labelled(Some(d)) => Labelled(Some(map_free_names(d, bound, f)))
        k => k
      },
    }
    bound.push(b.name)
    b2
  })
  (bs, bound)
}

///|
/// The names of constructors in a pattern; its variables go to `bound`.
fn map_pat_names(
  p : Pat,
  bound : Array[String],
  f : (Pos, String, Int32) -> Expr,
) -> Pat {
  match p {
    PVar(_, x) | PAs(_, _, x) | PArray(_, _, Some(Some(x)), _) => bound.push(x)
    _ => ()
  }
  match p.with_parts(p.parts().map(q => map_pat_names(q, bound, f))) {
    PCon(q, c, i, e) if f(q, c, 0) is EVar(_, c) => PCon(q, c, i, e)
    p => p
  }
}

///|
/// The variables of the type `T` in `match e as x in T return R`.
fn pattern_like_names(t : Expr, out : Array[String]) -> Unit {
  ignore(
    map_free_names(t, [], (p, n, _) => {
      if !is_type_name(n) && !n.has_prefix("@") {
        out.push(n)
      }
      EVar(p, n)
    }),
  )
}

///|
/// `ed` with the name `name`, and `f` on the free names in its types.
fn map_enum(
  ed : EnumDecl,
  name : String,
  f : (Pos, String, Int32) -> Expr,
) -> EnumDecl {
  let (impl_params, bound) = map_binders(ed.impl_params, [], f)
  let (params, bound) = match ed.params {
    Some(ps) => {
      let (ps, bound) = map_binders(ps, bound, f)
      (Some(ps), bound)
    }
    None => (None, bound)
  }
  {
    ..ed,
    name,
    impl_params,
    params,
    sig: ed.sig.map(t => map_free_names(t, bound, f)),
    cons: ed.cons.map(c => {
      let (impl_params, bound) = map_binders(c.impl_params, bound, f)
      let (params, bound) = map_binders(c.params, bound, f)
      {
        ..c,
        impl_params,
        params,
        ret: c.ret.map(t => map_free_names(t, bound, f)),
      }
    }),
  }
}

///|
fn map_names(e : Expr, f : (Pos, String) -> Expr) -> Expr {
  map_free_names(e, [], (p, n, _) => f(p, n))
}

///|
/// Type names used in an expression (with the largest number of implicit
/// arguments they are applied to), not counting the names in `bound`.
fn collect_names(
  e : Expr,
  bound : Array[String],
  out : Map[String, Int32],
) -> Unit {
  ignore(
    map_free_names(e, bound, (p, n, k) => {
      // not the effects of async functions (`%Async[E]`), nor the trait of
      // `&Tr`
      if !n.has_prefix("%") && k >= 0 && out.get(n).unwrap_or(-1) < k {
        out.set(n, k)
      }
      EVar(p, n)
    }),
  )
}

///|
/// Names used as trait bounds (`[T : Hash + Eq]`) in a declaration.
pub fn decl_bound_names(d : Decl) -> Array[String] {
  let out : Array[String] = []
  fn add(e : Expr, out : Array[String]) -> Unit {
    match e {
      EVar(_, n) => if !out.contains(n) { out.push(n) }
      EBin(_, "+", a, b) => {
        add(a, out)
        add(b, out)
      }
      _ => ()
    }
  }

  let bs : Array[Binder] = match d.inner() {
    DFn(fd) => fd.impl_params
    DEnum(ed) => [..ed.impl_params, ..ed.cons.map(c => c.impl_params).flatten()]
    DStruct(sd) => sd.impl_params
    DTrait(td) => td.methods.map(m => m.impl_params).flatten()
    DImpl(id) => id.impl_params
    DDef(_, _, bs, _, _) => bs
    DEffect(ed) => ed.params
    DOpaque(_, _, _)
    | DMbt(_, _, _, _)
    | DPub(_)
    | DDerive(_, _)
    | DLimit(_, _, _)
    | DUnfoldAttr(_, _, _) => []
  }
  // (not the parameters before: `[A, x : A]`)
  let bound : Array[String] = []
  for b in bs {
    match b.ty {
      Some(EVar(_, n)) if bound.contains(n) => ()
      Some(t) => add(t, out)
      None => ()
    }
    bound.push(b.name)
  }
  out
}

///|
/// Names referred to by a declaration that may be types, with their arity.
pub fn decl_type_names(d : Decl) -> Map[String, Int32] {
  let out : Map[String, Int32] = Map([])
  // (the types may depend on the parameters before: `bound` grows)
  let tys = (bs : Array[Binder], bound : Array[String]) => {
    for b in bs {
      b.ty.map(t => collect_names(t, bound, out)) |> ignore
      bound.push(b.name)
    }
  }
  // (the names that may be bounds are asked for by `decl_bound_names`)
  let impls = (bs : Array[Binder], bound : Array[String]) => {
    for b in bs {
      match b.ty {
        None | Some(EVar(_, _) | EBin(_, "+", _, _)) => ()
        Some(t) => collect_names(t, bound, out)
      }
      bound.push(b.name)
    }
  }
  match d.inner() {
    DFn(fd) => {
      let bound = ["Self"]
      impls(fd.impl_params, bound)
      tys(fd.params.unwrap_or([]), bound)
      fd.ret.map(t => collect_names(t, bound, out)) |> ignore
      fd.raises.map(t => collect_names(t, bound, out)) |> ignore
    }
    DDef(_, _, bs, _, body) => {
      let bound : Array[String] = []
      tys(bs, bound)
      collect_names(body, bound, out)
    }
    DEnum(ed) => {
      let bound = []
      impls(ed.impl_params, bound)
      tys(ed.params.unwrap_or([]), bound)
      ed.sig.map(t => collect_names(t, bound, out)) |> ignore
      for c in ed.cons {
        let b2 = bound.copy()
        impls(c.impl_params, b2)
        tys(c.params, b2)
        c.ret.map(t => collect_names(t, b2, out)) |> ignore
      }
    }
    DStruct(sd) => {
      let bound = []
      impls(sd.impl_params, bound)
      tys(sd.params.unwrap_or([]), bound)
      for f in sd.fields {
        collect_names(f.2, bound, out)
        bound.push(f.1)
      }
    }
    DTrait(td) => {
      td.self_kind.map(t => collect_names(t, [], out)) |> ignore
      for m in td.methods {
        let bound = ["Self"]
        impls(m.impl_params, bound)
        tys(m.params, bound)
        collect_names(m.ret, bound, out)
      }
    }
    _ => ()
  }
  out
}

///|
/// The packages that an interface imports.
pub fn mbti_imports(src : String) -> Array[String] {
  mbti_items(src).0.map(i => i.0)
}

///|
/// Translate a MoonBit interface. `alias` is the name the package is
/// imported under, `aliases` maps package paths to the aliases of the other
/// imported packages. The names of the package get the `prefix` (none, to
/// compare the interface with the source of the package). `known`: for a
/// package written in MoonBit++, the types and constructors that every package
/// has. Another one that the interface mentions and does not define is a type
/// that the package keeps for itself, and not one of the importer.
pub fn parse_mbti(
  src : String,
  pkg_alias : String,
  pkg_path : String,
  aliases : Map[String, String],
  prefix~ : String = "@" + pkg_alias + ".",
  known~ : (String) -> Bool = _ => true,
) -> MbtiResult {
  let (imports, items) = mbti_items(src)
  // the interface refers to its own imports by its own names, which may be
  // those of other packages here
  let import_alias : Map[String, String] = Map([])
  for i in imports {
    let (path, name) = i
    import_alias.set(name, aliases.get(path).unwrap_or(path))
  }
  let raw : Array[(Decl, Array[String])] = []
  let skipped : Array[String] = []
  let usings : Array[(Int32, String)] = []
  for item in items {
    // `#deprecated` items are imported (MoonBit only warns about their uses)
    let first = match item.text.find("\n") {
      Some(k) => item.text.unsafe_substring(start=0, end=k)
      None => item.text
    }
    if first.has_prefix("pub using ") || first.has_prefix("using ") {
      usings.push((item.line, item.text))
      continue
    }
    try {
      let p = {
        toks: tokenize(item.text, line0=item.line),
        i: 0,
        levels: None,
      }
      for d in mbti_item(p, pkg_path) {
        raw.push((d, item.attrs))
      }
    } catch {
      _ => skipped.push(first)
    }
  }
  // names of the types of this package
  let locals : Array[String] = []
  let cons : Array[String] = []
  for r in raw {
    match r.0.inner() {
      DEnum(ed) => {
        locals.push(ed.name)
        cons.append(ed.cons.map(c => c.name))
      }
      DStruct(sd) => locals.push(sd.name)
      DTrait(td) => locals.push(td.name)
      DOpaque(_, n, _) if builtin_alias(pkg_path, n) is None => locals.push(n)
      DDef(_, n, _, _, _) if is_type_name(n) => locals.push(n)
      _ => ()
    }
  }
  // (types can mention its functions)
  let fns : Array[String] = []
  for r in raw {
    if r.0.inner() is DFn({ name, .. }) && !name.contains("::") {
      fns.push(name)
    }
  }
  let is_local = (n : String) => {
    locals.contains(n) ||
    (is_type_name(n) && n != "Self" && !cons.contains(n) && !known(n))
  }
  let qualify = (self_ty : String?) => {
    (p : Pos, n : String) => {
      let e : Expr = if n == "Self" && self_ty is Some(t) {
        EVar(p, t)
      } else if n == "Int32" {
        // MoonBit's `Int` is an alias of `Int32`
        EVar(p, "Int")
      } else if builtin_alias(pkg_path, n) is Some(b) {
        EVar(p, b)
      } else if fns.contains(n) ||
        is_local(
          match n.find("::") {
            Some(k) => n.unsafe_substring(start=0, end=k)
            None => n
          },
        ) {
        // (`T::C` is a constructor of `T`)
        EVar(p, prefix + n)
      } else if n.has_prefix("@builtin.") {
        // the types and traits of `@builtin` are the global ones
        let m = n.unsafe_substring(start=9, end=n.length())
        EVar(p, if m == "Int32" { "Int" } else { m })
      } else if n.has_prefix("@") {
        // `@pkg.T` refers to an import of this interface
        match n.find(".") {
          Some(k) => {
            let a = n.unsafe_substring(start=1, end=k)
            let t = n.unsafe_substring(start=k + 1, end=n.length())
            let builtin = imports
              .iter()
              .find_first(i => i.1 == a)
              .bind(i => builtin_alias(i.0, t))
            match import_alias.get(a) {
              _ if builtin is Some(b) => EVar(p, b)
              Some(u) =>
                EVar(p, "@" + u + n.unsafe_substring(start=k, end=n.length()))
              // (not an import of the interface)
              None =>
                EVar(
                  p,
                  "@" +
                  pkg_path +
                  "/" +
                  a +
                  n.unsafe_substring(start=k, end=n.length()),
                )
            }
          }
          None => EVar(p, n)
        }
      } else {
        EVar(p, n)
      }
      e
    }
  }
  let decls : Array[Decl] = []
  let impls : Array[MbtiImpl] = []
  let reexports : Array[MbtiUsing] = []
  for u in usings {
    using_items(u.0, u.1, prefix, import_alias, reexports, skipped)
  }
  let qualify_trait = (tr : String) => {
    if is_local(tr) {
      prefix + tr
    } else {
      match map_names(EVar({ line: 0, col: 0, }, tr), qualify(None)) {
        EVar(_, n) => n
        _ => tr
      }
    }
  }
  for r in raw {
    let (d0, attrs) = r
    let first = decls.length()
    let d = d0.inner()
    match d {
      // effects are not shared between packages yet
      DMbt(_, _, _, _)
      | DPub(_)
      | DDerive(_, _)
      | DLimit(_, _, _)
      | DUnfoldAttr(_, _, _)
      | DEffect(_) => ()
      DFn(fd) => {
        let (name, self_ty) = match fd.name.find("::") {
          Some(k) => {
            let t = fd.name.unsafe_substring(start=0, end=k)
            let qt = if is_local(t) { prefix + t } else { t }
            (
              qt + fd.name.unsafe_substring(start=k, end=fd.name.length()),
              Some(qt),
            )
          }
          None => (prefix + fd.name, None)
        }
        let q = qualify(self_ty)
        let f = (p, n, _) => q(p, n)
        let (impl_params, bound) = map_binders(fd.impl_params, [], f)
        let (params, bound) = match fd.params {
          Some(ps) => {
            let (ps, bound) = map_binders(ps, bound, f)
            (Some(ps), bound)
          }
          None => (None, bound)
        }
        let fd2 = {
          ..fd,
          name,
          impl_params,
          params,
          ret: fd.ret.map(t => map_free_names(t, bound, f)),
          raises: fd.raises.map(t => map_free_names(t, bound, f)),
        }
        decls.push(DFn(fd2))
        // `#as_free_fn`: the method can also be called as `@pkg.name`
        if self_ty is Some(_) {
          for a in attrs {
            if a.has_prefix("#as_free_fn") && !a.contains("deprecated") {
              let m = fd.name.unsafe_substring(
                start=fd.name.find("::").unwrap() + 2,
                end=fd.name.length(),
              )
              let free = if a.has_prefix("#as_free_fn(") {
                let inner = a.unsafe_substring(start=12, end=a.length() - 1)
                inner.split(",").to_array()[0]
                .to_owned()
                .trim(chars=" ")
                .to_owned()
              } else {
                m
              }
              decls.push(DFn({ ..fd2, name: prefix + free, }))
            }
          }
        }
      }
      DDef(p, n, bs, ty, body) => {
        let q = qualify(None)
        let f = (p, n, _) => q(p, n)
        let (bs, bound) = map_binders(bs, [], f)
        decls.push(DDef(p, prefix + n, bs, ty, map_free_names(body, bound, f)))
      }
      // a type that is MoonBit++'s: `@bigint.BigInt` names it
      DOpaque(p, n, _) if builtin_alias(pkg_path, n) is Some(b) =>
        decls.push(DDef(p, prefix + n, [], Some(EType(p)), EVar(p, b)))
      DOpaque(p, n, k) => decls.push(DOpaque(p, prefix + n, k))
      DEnum(ed) => {
        let q = qualify(None)
        let f = (p, n, _) => q(p, n)
        decls.push(DEnum(map_enum(ed, prefix + ed.name, f)))
      }
      DStruct(sd) => {
        let q = qualify(None)
        let f = (p, n, _) => q(p, n)
        let (impl_params, bound) = map_binders(sd.impl_params, [], f)
        let (params, bound) = match sd.params {
          Some(ps) => {
            let (ps, bound) = map_binders(ps, bound, f)
            (Some(ps), bound)
          }
          None => (None, bound)
        }
        let bound = bound.copy()
        decls.push(
          DStruct({
            ..sd,
            name: prefix + sd.name,
            impl_params,
            params,
            // (a field can use the ones before it)
            fields: sd.fields.map(x => {
              let t = map_free_names(x.2, bound, f)
              bound.push(x.1)
              (x.0, x.1, t)
            }),
          }),
        )
      }
      DTrait(td) => {
        let q = qualify(None)
        let f = (p, n, _) => q(p, n)
        decls.push(
          DTrait({
            ..td,
            name: prefix + td.name,
            self_kind: td.self_kind.map(t => map_free_names(t, [], f)),
            supers: td.supers.map(qualify_trait),
            methods: td.methods.map(m => {
              let (impl_params, bound) = map_binders(m.impl_params, [], f)
              let (params, bound) = map_binders(m.params, bound, f)
              {
                ..m,
                impl_params,
                params,
                ret: map_free_names(m.ret, bound, f),
                raises: m.raises.map(t => map_free_names(t, bound, f)),
              }
            }),
          }),
        )
      }
      DImpl(id) => {
        let q = qualify(None)
        let f = (p, n, _) => q(p, n)
        let (params, bound) = map_binders(id.impl_params, [], f)
        impls.push({
          pos: id.pos,
          params,
          trait_name: qualify_trait(id.trait_name),
          for_ty: map_free_names(id.for_ty, bound, f),
          text: "impl " + id.trait_name + " for ...",
        })
      }
    }
    // a type of the package is the MoonBit type `@alias.T`
    match d0 {
      DMbt(p, _, ro, _) if decls.length() == first + 1 =>
        match decls[first] {
          DEnum({ name, .. }) | DStruct({ name, .. }) | DTrait({ name, .. }) =>
            decls[first] = DMbt(p, Some(name), ro, decls[first])
          _ => ()
        }
      _ => ()
    }
    if decls.length() > first && d0.levels() is Some((p, ls)) {
      decls[first] = DUnfoldAttr(p, Levels(ls), decls[first])
    }
  }
  { decls, skipped, impls, usings: reexports, }
}

///|
/// The built-in type of MoonBit++ that type `name` of package `path` is.
fn builtin_alias(path : String, name : String) -> String? {
  match (path, name) {
    ("moonbitlang/core/bigint", "BigInt") => Some("BigInt")
    _ => None
  }
}

///|
fn is_type_name(n : String) -> Bool {
  match n.get_char(0) {
    Some(c) => c >= 'A' && c <= 'Z'
    None => false
  }
}

///|
/// Parse one interface item.
fn mbti_item(p : Parser, pkg_path : String) -> Array[Decl] raise ParseError {
  let pos = p.pos()
  p.skip_visibility()
  let ext = (name : String) => {
    FnBody::BodyExtern("@mbt:" + pkg_path + "." + name)
  }
  let out : Array[Decl] = match p.peek().tok {
    TSym("fn" | "async") => {
      let is_async = p.accept("async")
      p.expect("fn")
      let impl_bs = p.impl_binders()
      let mut name = p.ident()
      while p.accept("::") {
        name = name + "::" + p.ident()
      }
      let levels = p.level_params()
      // `loc~ : SourceLoc` is filled in by the MoonBit compiler: it is not
      // a parameter in MoonBit++
      let params = p
        .params(false)
        .filter(b => {
          !(b.ty
          is Some(
            EVar(
              _,
              "SourceLoc"
              | "ArgsLoc"
              | "@builtin.SourceLoc"
              | "@builtin.ArgsLoc"
            )
          ))
        })
      let ret = if p.accept("->") { p.expr() } else { EVar(pos, "Unit") }
      let raises = p.effect_opt(is_async)
      let d = DFn({
        pos,
        name,
        impl_params: impl_bs,
        params: Some(params),
        ret: Some(ret),
        raises,
        body: ext(name),
        is_lemma: false,
      })
      match levels {
        Some(ls) => [DUnfoldAttr(pos, Levels(ls), d)]
        None => [d]
      }
    }
    TSym("let") | TIdent("const") => {
      ignore(p.advance())
      let name = p.ident()
      p.expect(":")
      let ty = p.expr()
      // ignore the value of a constant
      p.i = p.toks.length() - 1
      [
        DFn({
          pos,
          name,
          impl_params: [],
          params: None,
          ret: Some(ty),
          raises: None,
          body: ext(name),
          is_lemma: false,
        }),
      ]
    }
    TIdent("type") => {
      ignore(p.advance())
      let name = p.ident()
      let bs = p.impl_binders()
      if p.accept("=") {
        [DDef(pos, name, bs, Some(EType(pos)), p.expr())]
      } else {
        // `derive(Eq, @debug.Debug)` does not matter here
        p.i = p.toks.length() - 1
        [DOpaque(pos, name, bs.length())]
      }
    }
    TSym("struct" | "enum" | "suberror" | "trait") => {
      // `pub(all)` types can be constructed and `pub(open)` traits
      // implemented outside their package
      let full = p.toks.length() > 2 &&
        p.toks[0].tok == TSym("pub") &&
        p.toks[1].tok == TSym("(") &&
        p.toks[2].tok is TIdent("all" | "open")
      let kind = p.peek().tok
      p.i = 0
      let d = p.decl()
      if kind == TSym("suberror") {
        [d]
      } else {
        [DMbt(pos, None, !full, d)]
      }
    }
    TSym("impl") => {
      ignore(p.advance())
      let bs = p.impl_binders()
      let tr = p.qual_ident()
      p.expect("for")
      let ty = p.expr()
      [
        DImpl({
          pos,
          impl_params: bs,
          trait_name: tr,
          for_ty: ty,
          meth: "",
          params: [],
          body: EVar(pos, "_"),
        }),
      ]
    }
    _ => p.fail("unsupported interface item")
  }
  if p.peek().tok != TEOF {
    p.fail("unexpected tokens")
  }
  out
}

///|
/// `pub using @q {type T as U, f, trait Tr}`: the items of `@q` are also
/// items of this package. Types and functions are re-exported when `@q` is
/// imported (or is `@builtin`); otherwise a type is left to the opaque
/// types the checker makes for names it does not know, under this
/// package's name, which is how compiled code refers to it. Traits are not
/// re-exported (those of `@builtin` are the Prelude's anyway).
fn using_items(
  line : Int32,
  text : String,
  prefix : String,
  import_alias : Map[String, String],
  out : Array[MbtiUsing],
  skipped : Array[String],
) -> Unit {
  let pos : Pos = { line, col: 1, }
  let t = text.trim(chars=" \t\n").to_owned()
  let (q, body) = match (t.find("@"), t.find("{"), t.rev_find("}")) {
    (Some(a), Some(b), Some(c)) if a < b && b < c =>
      (
        t.unsafe_substring(start=a + 1, end=b).trim(chars=" ").to_owned(),
        t.unsafe_substring(start=b + 1, end=c),
      )
    _ => {
      skipped.push(t)
      return
    }
  }
  let source = (n : String) => {
    if q == "builtin" {
      Some(n)
    } else {
      match import_alias.get(q) {
        Some(a) => Some("@" + a + "." + n)
        None => None
      }
    }
  }
  for entry in body.split(",") {
    let e = entry.trim(chars=" \t\n").to_owned()
    if e == "" {
      continue
    }
    let words = e
      .split(" ")
      .filter(w => w != "")
      .map(w => w.to_owned())
      .to_array()
    let (kind, name, rest) = match words {
      ["type", n, .. rest] => ("type", n, rest)
      ["trait", n, .. rest] => ("trait", n, rest)
      [n, .. rest] => ("fn", n, rest)
      [] => continue
    }
    let local_name = match rest {
      ["as", u] => u
      _ => name
    }
    match (kind, source(name)) {
      ("type", Some(target)) =>
        out.push({ pos, name: prefix + local_name, target, is_type: true, })
      ("type", None) => ()
      ("fn", Some(target)) =>
        out.push({ pos, name: prefix + local_name, target, is_type: false, })
      // the traits of `@builtin` are those of the Prelude
      ("trait", _) if q == "builtin" => ()
      _ => skipped.push("pub using @" + q + " {" + e + "}")
    }
  }
}

///|
/// The instances of the impls of the imported interfaces. `traits` are the
/// known trait declarations (the Prelude's and the imported ones, with
/// qualified names); `mbt_method` gives the MoonBit trait and method that
/// implement a MoonBit++ trait method (`None`: the trait is not a MoonBit
/// trait, and its impls are not imported).
///
/// `impl[K : Show] Show for @m.Map[K]` becomes, for each method, an external
/// function calling the MoonBit trait method (`Show::to_string(x)`; MoonBit
/// finds the impl) and an instance whose methods are these functions.
pub fn external_impls(
  impls : Array[MbtiImpl],
  traits : Map[String, TraitDecl],
  impl_head : (Expr) -> String?,
  mbt_method : (String, String) -> (String, String)?,
) -> (Array[Decl], Array[String]) {
  let out : Array[Decl] = []
  let skipped : Array[String] = []
  for im in impls {
    guard impl_head(im.for_ty) is Some(head) else {
      skipped.push(im.text)
      continue
    }
    let td = match traits.get(im.trait_name) {
      Some(td) => td
      None => {
        skipped.push("impl " + im.trait_name + " for " + head)
        continue
      }
    }
    if td.methods.iter().any(m => mbt_method(td.name, m.name) is None) {
      skipped.push("impl " + im.trait_name + " for " + head)
      continue
    }
    if td.methods.is_empty() {
      out.push(
        DImpl({
          pos: im.pos,
          impl_params: im.params,
          trait_name: td.name,
          for_ty: im.for_ty,
          meth: "",
          params: [],
          body: ELit(im.pos, LUnit),
        }),
      )
    }
    for m in td.methods {
      let (mtr, mm) = mbt_method(td.name, m.name).unwrap()
      let ext = "ext$" + td.name + "$" + head + "$" + m.name
      // (the types can mention the parameters before; those of the method get
      // names that the impl does not have: `impl[T] Conv for List[T]`, and
      // `fn[T] conv(Self, T)`)
      let names : Map[String, String] = Map([])
      let sub = (p : Pos, n : String) => {
        if n == "Self" {
          im.for_ty
        } else {
          EVar(p, names.get(n).unwrap_or(n))
        }
      }
      let own = m.impl_params.map(b => {
        let name = b.name + "$"
        let ty = b.ty.map(t => map_names(t, sub))
        names.set(b.name, name)
        { ..b, name, ty, }
      })
      let ps = m.params.mapi((k, b) => {
        let name = "a$" + k.to_string()
        let ty = b.ty.map(t => map_names(t, sub))
        names.set(b.name, name)
        { ..b, name, ty, }
      })
      out.push(
        DFn({
          pos: im.pos,
          name: ext,
          // (with the bounds: what the method does depends on their instances)
          impl_params: [..im.params, ..own],
          params: Some(ps),
          ret: Some(map_names(m.ret, sub)),
          raises: m.raises.map(t => map_names(t, sub)),
          body: BodyExtern("@mbt:trait:" + mtr + "::" + mm),
          is_lemma: false,
        }),
      )
      let args = ps.map(b => EVar(im.pos, b.name))
      out.push(
        DImpl({
          pos: im.pos,
          impl_params: im.params,
          trait_name: td.name,
          for_ty: im.for_ty,
          meth: m.name,
          params: ps.map(b => { ..b, ty: None, }),
          body: EApp(im.pos, EVar(im.pos, ext), None, Some(args)),
        }),
      )
    }
  }
  (out, skipped)
}

///|
/// The names of the globals. Besides those of the source, `f`, `T::f` and
/// `@lib.f`, there are
///
/// - `impl$Tr$T`, the instance of the trait `Tr` for `T`;
/// - `Tr::super$Tr2`, the field of `Tr` with the instance of a supertrait;
/// - `%path:C`, the path constructor `C` as a path;
/// - `f$x$1`, and others with a `$`, made for the function `f`;
/// - `&Tr`, the trait objects.

///|
/// The name of the instance of the trait `tr` for the type `ty`.
pub fn instance_name(tr : String, ty : String) -> String {
  "impl$" + tr + "$" + ty
}

///|
/// The name of the instance that `id` defines.
fn impl_key(id : @parser.ImplDecl) -> String {
  instance_name(id.trait_name, impl_head(id.for_ty))
}

///|
/// Apply `f` to the names of the source in the name `n`.
fn map_name(n : String, f : (String) -> String) -> String {
  let rest = (k : Int32) => n.unsafe_substring(start=k, end=n.length())
  let first = (k : Int32) => n.unsafe_substring(start=0, end=k)
  if n.has_prefix("%path:") {
    "%path:" + map_name(rest(6), f)
  } else if n.has_prefix("impl$") {
    "impl$" + rest(5).split("$").map(p => map_name(p.to_owned(), f)).join("$")
  } else if n.has_prefix("&") {
    "&" + map_name(rest(1), f)
  } else if n.find("::super$") is Some(k) {
    map_name(first(k), f) + "::super$" + map_name(rest(k + 8), f)
  } else if n.find("$") is Some(k) && k > 0 {
    map_name(first(k), f) + rest(k)
  } else {
    f(n)
  }
}

///|
/// `m` for `T::m` (whether or not it is defined here).
fn own_name(n : String) -> String {
  match n.rev_find("::") {
    Some(k) => n.unsafe_substring(start=k + 2, end=n.length())
    None => n
  }
}

///|
/// Is `n` imported from another package?
fn is_foreign(n : String) -> Bool {
  n.has_prefix("@") || imported_from.contains(n) || foreign.contains(n)
}

///|
/// The name `n` of a global, as used in the package `path` (`own` says which
/// names are its own), with the path of the package that defines it:
/// `@u/lib.T::f`. An instance has the full names of its trait and of its type,
/// and the path. The names of the Prelude are as they are.
fn full_name(n : String, path : String, own : (String) -> Bool) -> String {
  let full = with_paths(n, path, own)
  if !n.has_prefix("impl$") {
    return full
  }
  match imported_from.get(n) {
    Some(p) => full + "$" + p
    None => if own(n) { full + "$" + path } else { full }
  }
}

///|
/// `full_name`, without the path of an instance.
fn with_paths(n : String, path : String, own : (String) -> Bool) -> String {
  map_name(n, x => {
    if x.has_prefix("@") {
      guard x.rev_find(".") is Some(k) else { return x }
      let a = x.unsafe_substring(start=1, end=k)
      return "@" +
        import_paths.get(a).unwrap_or(a) +
        x.unsafe_substring(start=k, end=x.length())
    }
    let base = match x.find("::") {
      Some(k) => x.unsafe_substring(start=0, end=k)
      None => x
    }
    match imported_from.get(x) {
      // (one of the Prelude, that a package defines too: `takes_name`)
      Some("") if !unusable.contains(x) => x
      Some(p) => "@" + p + "." + x
      None => if own(base) || own(x) { "@" + path + "." + x } else { x }
    }
  })
}

///|
/// The `full_name` of the item `n` of the interface of the package `path`.
fn item_name(n : String, path : String) -> String {
  let full = with_paths(n, path, _ => false)
  if n.has_prefix("impl$") {
    full + "$" + path
  } else if n.has_prefix("@") {
    full
  } else {
    "@" + path + "." + n
  }
}

///|
/// A name for the package `path`, which has no alias: its path, if this is not
/// the alias of another package.
fn free_alias(path : String) -> String {
  let mut a = path
  while import_paths.get(a) is Some(p) && p != path {
    a = "/" + a
  }
  a
}

///|
/// The converse of `full_name`, here.
fn name_here(n : String, aliases : Map[String, String]) -> String {
  let here = map_name(n, x => {
    guard x.has_prefix("@") && x.rev_find(".") is Some(k) else { return x }
    let p = x.unsafe_substring(start=1, end=k)
    let short = x.unsafe_substring(start=k + 1, end=x.length())
    if imported_from.get(short) == Some(p) {
      short
    } else {
      "@" + aliases.get(p).unwrap_or_else(() => free_alias(p)) + "." + short
    }
  })
  guard here.has_prefix("impl$") && here.split("$").count() > 2 else {
    return here
  }
  // with the path, or an instance of the Prelude
  guard here.rev_find("$") is Some(k) else { return here }
  let short = here.unsafe_substring(start=0, end=k)
  if imported_from.get(short) ==
    Some(here.unsafe_substring(start=k + 1, end=here.length())) {
    short
  } else if imported_from.contains(here) {
    // (not the one of the Prelude)
    here + "$"
  } else {
    here
  }
}

///|
/// A definition as the user wrote it: `impl Tr for T`, the local function
/// `go`.
fn show_def(n : String) -> String {
  let n = n.strip_prefix("%path:").map(c => c.to_owned()).unwrap_or(n)
  let parts = n.split("$").map(s => s.to_owned()).to_array()
  match parts {
    // (the path of its package may follow)
    ["impl", tr, t, ..] => "impl " + tr + " for " + t
    [f, "default", x] => "the default of " + x + " in " + f
    [f, g, k] if !g.is_empty() && k.iter().all(c => c >= '0' && c <= '9') =>
      "the local function " + g + " of " + f
    _ => n
  }
}

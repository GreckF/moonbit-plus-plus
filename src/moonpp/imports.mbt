///|
/// Resolution of the MoonBit packages a package imports: they are listed in
/// the `moon.pkg.json` of its directory, as in MoonBit:
///
///   { "import": [ "moonbitlang/core/math", { "path": "...", "alias": "m" } ] }
///
/// The interface of `moonbitlang/core/<pkg>` is read from the MoonBit
/// installation (`$MOON_HOME/lib/core`, by default `~/.moon/lib/core`); other
/// packages from the `.mooncakes` directory of the project (or of a parent
/// directory), where `moon add` / `moon install` put them.
fn moon_home() -> String {
  match @env.get_env_var("MOON_HOME") {
    Some(h) => h
    None => {
      let home = match @env.get_env_var("HOME") {
        Some(h) => h
        None => @env.get_env_var("USERPROFILE").unwrap_or(".")
      }
      home + "/.moon"
    }
  }
}

///|
/// An interface file in `dir`: `pkg.generated.mbti`, `pkg.mbti` or any
/// other `*.mbti`.
fn mbti_in(dir : String) -> String? {
  for name in ["pkg.generated.mbti", "pkg.mbti"] {
    if @fs.path_exists(dir + "/" + name) {
      return Some(dir + "/" + name)
    }
  }
  match list_dir(dir).iter().find_first(f => f.has_suffix(".mbti")) {
    Some(f) => Some(dir + "/" + f)
    None => None
  }
}

///|
/// The directory of package `pkg` (`user/module/sub/pkg`) of a module
/// downloaded into a `.mooncakes` directory above `dir`.
fn mooncakes_package_dir(pkg : String, dir : String) -> String? {
  let parts = pkg.split("/").map(s => s.to_owned()).to_array()
  if parts.length() < 2 {
    return None
  }
  let module_ = parts[0] + "/" + parts[1]
  let rest = parts[2:].to_owned()
  let mut d : String? = Some(dir)
  while d is Some(cur) {
    let mod_dir = cur + "/.mooncakes/" + module_
    if is_module_dir(mod_dir) {
      let src = module_source(mod_dir)
      let base = if src == "" { mod_dir } else { mod_dir + "/" + src }
      return Some(
        if rest.length() == 0 {
          base
        } else {
          base + "/" + rest.join("/")
        },
      )
    }
    d = parent_dir(cur)
  }
  None
}

///|
/// Is `f` a MoonBit file of a package that is not a test?
fn is_code_file(f : String) -> Bool {
  f.has_suffix(".mbt") &&
  !f.has_suffix("_test.mbt") &&
  !f.has_suffix("_wbtest.mbt")
}

///|
/// The directory of package `pkg`, imported by the package in `dir`, if it
/// is written in MoonBit++. (A package that also has MoonBit files is not:
/// they are not checked.)
fn mbtpp_package_dir(pkg : String, dir : String) -> String? {
  if pkg.has_prefix("moonbitlang/core/") {
    return None
  }
  let pd = match mooncakes_package_dir(pkg, dir) {
    Some(pd) => pd
    None => {
      guard local_package_dir(pkg, dir) is Some(pd) else { return None }
      pd
    }
  }
  if package_files(pd).is_empty() ||
    list_dir(pd).iter().any(f => is_code_file(f)) {
    None
  } else {
    Some(pd)
  }
}

///|
/// The extensions of the package in `dir`: those of its configuration, and
/// those of its files.
fn all_extensions(dir : String) -> Array[String] raise Failure {
  let srcs = package_files(dir).map(f => {
    @fs.read_file_to_string(f) catch {
      @fs.IOError(msg) => die("cannot read " + f + ": " + msg)
    }
  })
  @tt.package_switches(package_extensions(dir), srcs)
}

///|
/// Where the interface of package `pkg` is.
fn find_mbti(pkg : String, dir : String) -> String? {
  let core = "moonbitlang/core/"
  if pkg.has_prefix(core) {
    let rel = pkg.unsafe_substring(start=core.length(), end=pkg.length())
    return mbti_in(moon_home() + "/lib/core/" + rel)
  }
  match mooncakes_package_dir(pkg, dir) {
    Some(pd) => mbti_in(pd)
    None =>
      match local_package_dir(pkg, dir) {
        Some(pd) => mbti_in(pd)
        None => None
      }
  }
}

///|
/// The packages imported by the package in `dir` (its `moon.pkg` or
/// `moon.pkg.json`), with their interfaces.
fn load_imports(dir : String) -> Array[@tt.Import] raise Failure {
  let out : Array[@tt.Import] = []
  for imp in package_imports(dir) {
    let (path, pkg_alias) = imp
    let mbti = match find_mbti(path, dir) {
      Some(p) => p
      None =>
        die(
          "cannot find the interface (.mbti) of package " +
          path +
          " (run `moonpp add` / `moonpp install` for packages from mooncakes.io)",
        )
    }
    let src = @fs.read_file_to_string(mbti) catch {
      @fs.IOError(msg) => die("cannot read " + mbti + ": " + msg)
    }
    let extensions = mbtpp_package_dir(path, dir).map(all_extensions)
    out.push({ pkg_alias, path, mbti: src, extensions, meanings: None, })
  }
  out
}

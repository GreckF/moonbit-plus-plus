///|
/// Check the package `pkg` (its alias, interface and source), which imports
/// `imports`, for those that import it.
fn checked_import(
  pkg : (String, String, String),
  path : String,
  extensions : Array[String]?,
  imports~ : Array[@tt.Import] = [],
) -> @tt.Import raise @tt.CheckError {
  let (pkg_alias, mbti, lib) = pkg
  @tt.check_package(
    [(pkg_alias + ".mbtpp", lib)],
    imports~,
    extensions=extensions.unwrap_or([]),
  )
  let meanings = Some(@tt.package_meanings(path))
  { pkg_alias, path, mbti, extensions, meanings, }
}

///|
/// Check `src`, which imports as `@geo` a package with the interface `mbti`
/// and the source `lib`.
fn import_from(
  mbti : String,
  lib : String,
  extensions~ : Array[String]? = Some(["safe"]),
  src : String,
) -> String {
  try {
    let im = checked_import(("geo", mbti, lib), "u/geo", extensions)
    @tt.check_program("t.mbtpp", src, imports=[im])
  } catch {
    @tt.CheckError(msg) => return msg
  }
  "ok"
}

///|
/// Check `src`, which imports the packages `pkgs` (alias, interface, source),
/// each of which imports those before it; `only`: only these; `rename`: their
/// aliases in `src`; `exts`: the extensions of a package (`""`: of `src`);
/// `path`: where they are.
fn imports(
  pkgs : Array[(String, String, String)],
  only~ : Array[String]? = None,
  rename~ : (String) -> String = a => a,
  exts~ : (String) -> Array[String] = _ => ["safe"],
  path~ : (String) -> String = a => {
    if a == "geo" {
      "u/geo"
    } else {
      "u/geo/" + a
    }
  },
  src : String,
) -> String {
  let ims : Array[@tt.Import] = []
  try {
    for p in pkgs {
      let extensions = Some(exts(p.0))
      ims.push(checked_import(p, path(p.0), extensions, imports=ims))
    }
    let ims = ims
      .filter(im => only.unwrap_or([im.pkg_alias]).contains(im.pkg_alias))
      .map(im => { ..im, pkg_alias: rename(im.pkg_alias), })
    let src = "#extension(" + exts("").join(", ") + ")\n" + src
    @tt.check_program("t.mbtpp", src, imports=ims)
  } catch {
    @tt.CheckError(msg) => return msg
  }
  "ok"
}

///|
/// A fresh scratch directory for a test, under `_build` (ignored by git).
fn scratch(name : String) -> String raise {
  let dir = "_build/moonpp-tests/" + name
  remove_tree(dir)
  make_dirs(dir)
  dir
}

///|
fn remove_tree(path : String) -> Unit raise {
  if !@fs.path_exists(path) {
    return
  }
  if @fs.is_dir(path) {
    for name in @fs.read_dir(path) {
      remove_tree(path + "/" + name)
    }
    @fs.remove_dir(path)
  } else {
    @fs.remove_file(path)
  }
}

///|
/// Write files (paths relative to `dir`), making their directories.
fn write_files(dir : String, files : Array[(String, String)]) -> Unit raise {
  for f in files {
    let path = dir + "/" + f.0
    make_dirs(dir_of(path))
    write_file(path, f.1)
  }
}

///|
test "config: moon.mod and moon.pkg" {
  let dir = scratch("new-syntax")
  write_files(dir, [
    (
      "moon.mod",
      (
        #|name = "u/app"
        #|
        #|version = "1.2.0"
        #|
        #|import {
        #|  "moonbitlang/x@0.5.6",
        #|}
        #|
        #|source = "src"
      ),
    ),
    (
      "src/main/moon.pkg",
      (
        #|import {
        #|  "moonbitlang/core/strconv" @conv,
        #|  "u/app/lib",
        #|}
        #|
        #|import {
        #|  "moonbitlang/x/fs",
        #|} for "test"
        #|
        #|options(
        #|  "is-main": true,
        #|  "mbtpp-order": [ "b.mbtpp", "a.mbtpp" ],
        #|)
      ),
    ),
    ("src/lib/moon.pkg", ""),
  ])
  let m = module_info(dir)
  debug_inspect(
    (m.name, m.version, m.source, m.deps),
    content=(
      #|(Some("u/app"), Some("1.2.0"), "src", ["moonbitlang/x@0.5.6"])
    ),
  )
  inspect(module_source(dir), content="src")
  let main = dir + "/src/main"
  debug_inspect(
    package_imports(main),
    content=(
      #|[("moonbitlang/core/strconv", "conv"), ("u/app/lib", "lib")]
    ),
  )
  inspect(package_is_main(main), content="true")
  inspect(package_is_main(dir + "/src/lib"), content="false")
  inspect(has_package_file(dir + "/src/lib"), content="true")
  inspect(has_package_file(dir + "/src"), content="false")
  debug_inspect(
    ordered_files(main, [
      main + "/a.mbtpp",
      main + "/b.mbtpp",
      main + "/c.mbtpp",
    ]).map(last_segment),
    content=(
      #|["b.mbtpp", "a.mbtpp", "c.mbtpp"]
    ),
  )
}

///|
test "config: the old JSON files" {
  let dir = scratch("json")
  write_files(dir, [
    (
      "moon.mod.json",
      (
        #|{
        #|  "name": "u/old",
        #|  "version": "0.3.0",
        #|  "deps": {
        #|    "moonbitlang/x": "0.4.0",
        #|    "u/geo": { "path": "../geo" },
        #|    "u/num": { "version": "1.0.0" }
        #|  }
        #|}
      ),
    ),
    (
      "main/moon.pkg.json",
      (
        #|{
        #|  "is-main": true,
        #|  "import": [ "u/old/lib", { "path": "moonbitlang/core/math", "alias": "m" } ],
        #|  "mbtpp-order": [ "z.mbtpp" ]
        #|}
      ),
    ),
  ])
  let m = module_info(dir)
  debug_inspect(
    (m.name, m.source, m.deps, m.local_deps.map(d => (d.0, last_segment(d.1)))),
    content=(
      #|(
      #|  Some("u/old"),
      #|  "",
      #|  ["moonbitlang/x@0.4.0", "u/num@1.0.0"],
      #|  [("u/geo", "geo")],
      #|)
    ),
  )
  let main = dir + "/main"
  debug_inspect(
    package_imports(main),
    content=(
      #|[("u/old/lib", "lib"), ("moonbitlang/core/math", "m")]
    ),
  )
  inspect(package_is_main(main), content="true")
  debug_inspect(
    package_order(main),
    content=(
      #|Some(["z.mbtpp"])
    ),
  )
}

///|
test "config: mistakes in the configuration" {
  let dir = scratch("mistakes")
  write_files(dir, [
    ("order/moon.pkg", "options(\"mbtpp-order\": [ \"missing.mbtpp\" ])\n"),
    ("badjson/moon.pkg.json", "{ \"import\": 3 }"),
    ("noorder/moon.pkg", ""),
  ])
  let order = dir + "/order"
  debug_inspect(
    Ok(ordered_files(order, [order + "/a.mbtpp"])) catch {
      e => Err(e)
    },
    content=(
      #|Err(Failure("_build/moonpp-tests/mistakes/order/moon.pkg: \"mbtpp-order\" lists missing.mbtpp, which is not a file of the package"))
    ),
  )
  debug_inspect(
    Ok(package_imports(dir + "/badjson")) catch {
      e => Err(e)
    },
    content=(
      #|Err(Failure("_build/moonpp-tests/mistakes/badjson/moon.pkg.json: \"import\" must be an array"))
    ),
  )
  // without an order, the files stay as they are
  let noorder = dir + "/noorder"
  debug_inspect(
    ordered_files(noorder, ["x.mbtpp", "a.mbtpp"]),
    content=(
      #|["x.mbtpp", "a.mbtpp"]
    ),
  )
  // a directory without configuration
  debug_inspect(
    package_imports(dir),
    content=(
      #|[]
    ),
  )
}

///|
test "config: workspaces and local packages" {
  let dir = scratch("work")
  write_files(dir, [
    ("moon.work", "members = [\n  \"./app\",\n  \"./geo\",\n]\n"),
    ("app/moon.mod", "name = \"u/app\"\n\nsource = \"src\"\n"),
    ("app/src/main/moon.pkg", ""),
    ("geo/moon.mod", "name = \"u/geo\"\n\nsource = \"src\"\n"),
    ("geo/src/shapes/moon.pkg", ""),
  ])
  let main = dir + "/app/src/main"
  debug_inspect(
    workspace_members(main).map(last_segment),
    content=(
      #|["app", "geo"]
    ),
  )
  let rel = (p : String?) => {
    p.map(p => p.unsafe_substring(start=dir.length(), end=p.length()))
  }
  debug_inspect(
    (
      rel(local_package_dir("u/geo/shapes", main)),
      rel(local_package_dir("u/geo", main)),
      local_package_dir("u/other/pkg", main),
    ),
    content=(
      #|(Some("/geo/src/shapes"), Some("/geo/src"), None)
    ),
  )
  debug_inspect(
    workspace_members(dir + "/.."),
    content=(
      #|[]
    ),
  )
}

///|
test "the directories of a path" {
  debug_inspect(
    dir_prefixes("/tmp/out/p"),
    content=(
      #|["/tmp", "/tmp/out", "/tmp/out/p"]
    ),
  )
  debug_inspect(
    dir_prefixes("C:/tmp//out/"),
    content=(
      #|["C:", "C:/tmp", "C:/tmp/out"]
    ),
  )
  debug_inspect(
    dir_prefixes("./mbtpp_out/main"),
    content=(
      #|[".", "./mbtpp_out", "./mbtpp_out/main"]
    ),
  )
}

///|
test "config: a safe package imports safe packages" {
  let dir = scratch("safe")
  let mbti = "package \"u/geo/shapes\"\n\npub fn area(Int) -> Int\n"
  write_files(dir, [
    ("moon.work", "members = [\n  \"./app\",\n  \"./geo\",\n  \"./raw\",\n]\n"),
    ("app/moon.mod", "name = \"u/app\"\n"),
    ("geo/moon.mod", "name = \"u/geo\"\n"),
    ("raw/moon.mod", "name = \"u/raw\"\n"),
    (
      "app/main/moon.pkg", "import {\n  \"u/geo/shapes\",\n}\n\noptions(\"mbtpp-extensions\": [ \"safe\" ])\n",
    ),
    ("app/raw/moon.pkg", "import {\n  \"u/raw/shapes\",\n}\n"),
    ("geo/shapes/moon.pkg", ""),
    ("geo/shapes/pkg.generated.mbti", mbti),
    ("raw/shapes/moon.pkg", ""),
    ("raw/shapes/pkg.generated.mbti", mbti),
    ("raw/shapes/a.mbt", "pub fn area(x : Int) -> Int { x }\n"),
  ])
  let main = dir + "/app/main"
  let opts : Options = {
    prelude: true,
    verbose: false,
    compiled: false,
    output: None,
    args: [],
  }
  write_file(main + "/a.mbtpp", "fn f(x : Int) -> Int { @shapes.area(x) }\n")
  let check = (src : String) => {
    write_file(dir + "/geo/shapes/a.mbtpp", src)
    ignore(check_files(opts, main, package_files(main))) catch {
      Failure(msg) => return msg.replace_all(old=dir, new="..")
    }
    "ok"
  }
  let area = "pub fn area(x : Int) -> Int { x * x }\n"
  inspect(
    check("#extension(safe)\n" + area),
    content=(
      #|ok
    ),
  )
  inspect(
    check(area),
    content=(
      #|../app/main/a.mbtpp:1:1: error: a package with #extension(safe) can only import packages with #extension(safe), but u/geo/shapes is not checked with positivity(on), termination(on), purity(on), type-in-type(off), axioms(off)
    ),
  )
  // the imported package is checked too
  inspect(
    check("#extension(safe)\nfn bad(n : Int) -> False { bad(n) }\n" + area),
    content=(
      #|in the package u/geo/shapes: ../geo/shapes/a.mbtpp:2:1: error: cannot show that bad terminates: its recursive calls must be on parts of its arguments
      #|hint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited
      #|hint: this is an error because of #extension(safe)
    ),
  )
  // the source says what the package has, not an old interface
  inspect(
    check("#extension(safe)\npub fn area(x : Int, y : Int) -> Int { x * y }\n"),
    content=(
      #|../app/main/a.mbtpp:1:24: error: @shapes.area cannot be imported: the interface (.mbti) of its package does not say what it is (in its source, its type is (x : Int, y : Int) -> Int)
      #|hint: this is an error because of #extension(safe)
    ),
  )
  // a file of code whose name ends like that of a test: the package is
  // written in MoonBit too, and its interface says more than the checked source
  write_file(
    dir + "/geo/shapes/latest.mbt",
    "pub fn area(x : Int) -> Int { x }\n",
  )
  inspect(
    check("#extension(safe)\n" + area),
    content=(
      #|../app/main/a.mbtpp:1:1: error: a package with #extension(safe) can only import packages with #extension(safe), but u/geo/shapes is a MoonBit package, which has no such checks
    ),
  )
  debug_inspect(
    load_imports(dir + "/app/raw").map(i => (i.path, i.extensions)),
    content=(
      #|[("u/raw/shapes", None)]
    ),
  )
}

///|
/// `u/one` is another package for `u/lib` than for the main one: a proof
/// about the types of the first would be one about those of the second.
test "config: a safe package and its imports use the same packages" {
  let dir = scratch("versions")
  let cs = (cs : String) => "#extension(safe)\npub(all) enum T { " + cs + " }\n"
  let mbti = (cs : String) => {
    "package \"u/one\"\n\npub(all) enum T {\n" + cs + "}\n"
  }
  let deps = dir + "/.mooncakes/u"
  write_files(dir, [
    ("moon.mod", "name = \"u/app\"\n"),
    ("main/moon.pkg", "import {\n  \"u/one\",\n  \"u/lib\",\n}\n"),
    (
      "main/a.mbtpp", "#extension(safe)\nstruct B { p : @one.T::A === @one.T::B }\nlet bad : Option[B] = match @lib.f { Some(w) => Some({ p: (w.g)(@one.T::A, @one.T::B) }); None => None }\n",
    ),
    (".mooncakes/u/one/moon.mod", "name = \"u/one\"\n"),
    (".mooncakes/u/one/moon.pkg", ""),
    (".mooncakes/u/one/a.mbtpp", cs("A; B")),
    (".mooncakes/u/one/pkg.generated.mbti", mbti("  A\n  B\n")),
    (".mooncakes/u/lib/moon.mod", "name = \"u/lib\"\n"),
    (".mooncakes/u/lib/moon.pkg", "import {\n  \"u/one\",\n}\n"),
    (
      ".mooncakes/u/lib/a.mbtpp", "#extension(safe)\npub struct W { g : (x : @one.T, y : @one.T) -> x === y }\npub let f : Option[W] = Some({ g: (x, y) => match x { @one.T::A => match y { @one.T::A => Refl } } })\n",
    ),
    (
      ".mooncakes/u/lib/pkg.generated.mbti", "package \"u/lib\"\n\nimport {\n  \"u/one\",\n}\n\npub struct W {\n  g : (x : @one.T, y : @one.T) -> x === y\n}\n\npub let f : Option[W]\n",
    ),
  ])
  let opts : Options = {
    prelude: true,
    verbose: false,
    compiled: false,
    output: None,
    args: [],
  }
  let main = dir + "/main"
  let check = () => {
    ignore(check_files(opts, main, package_files(main))) catch {
      Failure(msg) => return msg.replace_all(old=dir, new="..")
    }
    "ok"
  }
  // one version: the proof about `u/one` is wrong
  inspect(
    check(),
    content=(
      #|in the package u/lib: ../.mooncakes/u/lib/a.mbtpp:3:68: error: match is not exhaustive; missing case(s):
      #|  B
    ),
  )
  write_files(deps + "/lib", [
    (".mooncakes/u/one/moon.mod", "name = \"u/one\"\n"),
    (".mooncakes/u/one/moon.pkg", ""),
    (".mooncakes/u/one/a.mbtpp", cs("A")),
    (".mooncakes/u/one/pkg.generated.mbti", mbti("  A\n")),
  ])
  inspect(
    check(),
    content=(
      #|the package u/one is two directories, ../.mooncakes/u/one and ../.mooncakes/u/lib/.mooncakes/u/one: a package with checks and its imports must use the same one
    ),
  )
}

///|
test "the directories above a relative path" {
  let here = normalize_path(current_dir())
  assert_eq(parent_dir("a/b"), Some("a"))
  assert_eq(parent_dir("a"), Some("."))
  // (only known where moonpp runs)
  if is_absolute(here) {
    assert_eq(parent_dir("."), parent_dir(here))
    assert_eq(parent_dir(".."), parent_dir(join_path(here, "..")))
  } else {
    assert_eq(parent_dir("."), None)
  }
  assert_eq(parent_dir("C:"), None)
  assert_eq(normalize_path("a/.."), ".")
}

///|
/// Else the generated project would have two modules of the same name.
test "the module of the program is not a member of the generated workspace" {
  let dir = scratch("work-members")
  let app = join_path(current_dir(), dir + "/app")
  write_files(dir, [
    ("moon.work", "members = [\n  \"\{app}\",\n  \"./geo\",\n]\n"),
    ("app/moon.mod", "name = \"u/app\"\n"),
    ("geo/moon.mod", "name = \"u/geo\"\n"),
  ])
  let (_, work) = output_module(Some(dir + "/app"), "main")
  inspect(
    work.replace_all(old=absolute_path(dir), new="<dir>"),
    content=(
      #|members = [
      #|  ".",
      #|  "<dir>/geo",
      #|]
      #|
    ),
  )
}

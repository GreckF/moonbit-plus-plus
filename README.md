# MoonBit++

English | [中文](README.zh-CN.md)

> **Disclaimer: this is a pure vibe-coding project for fun; please don't take it seriously.**
> The code has not been carefully reviewed.
>
> **MoonBit++ is an unofficial project, not affiliated with or endorsed by the MoonBit team.**

A small dependently typed language with MoonBit syntax, written in MoonBit. On
top of MoonBit's `fn`, `enum`, `struct`, `trait`, `match`, `let mut`, loops,
errors and `async`, it adds

* a dependent type checker
* indexed inductive types and dependent pattern matching
* a compiler to MoonBit, which generates native MoonBit code for the parts
  MoonBit's types can express
* full support for de Morgan cubical type theory
* a safe mode, where proofs can be relied on: positivity, termination, purity
  and Lean 4-style universe polymorphism
* a tactic system
* full algebraic effects
* staged metaprogramming in the style of 2LTT
* `moonpp`, a build tool modelled on `moon`

The language roughly follows
[写给一般月兔用户的MoonBit++入门](https://zhuanlan.zhihu.com/p/2067605478985749711)
("An introduction to MoonBit++ for ordinary MoonBit users", Zhihu, by 用户名可以重复吗).

## Website and Playground

Website: <https://greckf.github.io/moonbit-plus-plus/> (manual: <https://greckf.github.io/moonbit-plus-plus/book/en/>).
Try it online in the [Playground](https://greckf.github.io/moonbit-plus-plus/playground.html):
type checking while you edit, the types of names and the goals of proofs,
running with the interpreter, and the MoonBit code the compiler generates. The
pages live in [docs/](docs); rebuild them with `node scripts/build-web.mjs`.

## VS Code

[editors/vscode](editors/vscode) is a VS Code extension (a `.vsix` is
attached to each release): highlighting, errors while typing, hover types, go
to definition, `#mbt` quick fixes, an info view with the goals of tactic
proofs, and run/check/build commands. It uses `moonpp ide`.

Install (or update) it from the latest release:

```powershell
# Windows PowerShell
$f="$env:TEMP\mbtpp-vscode.vsix"; iwr https://github.com/GreckF/moonbit-plus-plus/releases/latest/download/mbtpp-vscode.vsix -OutFile $f; code --install-extension $f --force
```

```sh
# macOS, Linux, Git Bash
curl -fsSLo /tmp/mbtpp-vscode.vsix https://github.com/GreckF/moonbit-plus-plus/releases/latest/download/mbtpp-vscode.vsix && code --install-extension /tmp/mbtpp-vscode.vsix --force
```

## moonpp

`moonpp` is the build tool, modelled on `moon`. It needs Node.js, and a
MoonBit toolchain that uses `moon.mod` / `moon.pkg` (2026-10 or later) for
compiling and dependencies. Install a release (see
[Releases](https://github.com/GreckF/moonbit-plus-plus/releases) for the versions):

```sh
npm install -g https://github.com/GreckF/moonbit-plus-plus/releases/download/v0.9.0/moonpp-0.9.0.tgz
```

or, from a checkout, build it once with

```sh
moon build --target js --release
```

and install the command globally with

```sh
npm install -g .
```

(it links to this checkout, so later `moon build --target js --release` runs update it;
`npm uninstall -g moonpp` removes it). You can also call `bin/moonpp` or
`bin\moonpp.cmd` directly.

```sh
moonpp new hello && cd hello   # create a project
moonpp run                     # run the main package
moonpp check                   # type check all packages (and list `pub` declarations that could be #mbt)
moonpp fix                     # add #mbt to those declarations
moonpp add moonbitlang/x       # add a dependency (runs `moon add`, generates missing .mbti)
moonpp install                 # install dependencies (runs `moon install`)
moonpp run examples/vector.mbtpp   # a single file also works
moonpp build                   # compile to a MoonBit project (mbtpp_out/<pkg>) and `moon build` it
moonpp build -o out            # ... generated in out/ instead
moonpp run --compiled          # compile to MoonBit and run it with `moon run`
```

A project is a MoonBit module (`moon.mod`); a package is a directory of
`.mbtpp` files. The MoonBit packages a package uses are listed in the
`import` block of its `moon.pkg` and referred to as `@pkg.name`. Calls to them
are type checked, but only the compiled program runs them: the interpreter
stops with an error when it reaches one (see
[examples/import](examples/import)). Projects with the old `moon.mod.json` /
`moon.pkg.json` are still read; `moon fmt` migrates them.

`moonpp build` generates a complete MoonBit project: its own `moon.mod`
(the name, version and dependencies of the MoonBit++ project), a `moon.work`
(listing local modules of the workspace by absolute path) and the package
`<pkg>` with one `.mbt` file per `.mbtpp` file (plus `mbtpp_prelude.mbt`,
`mbtpp_imports.mbt` and `mbtpp_runtime.mbt`), so `moon run <pkg>` works there
without moonpp.

The compiler translates MoonBit++ to MoonBit: functions over types MoonBit
can express (numbers, strings, arrays, datatypes with type parameters,
functions) become ordinary MoonBit code, e.g. `Vector[T](n)` becomes
`enum E_Vector[T0] { Nil; Cons(T0, E_Vector[T0]) }`; the rest (dependent
types computed at run time, ...) uses a uniform value representation.
Types and traits marked `#mbt` translate trivially: `#mbt enum Tree[T]`
becomes the MoonBit `enum Tree[T0]`, a `#mbt trait` a MoonBit trait with
real `impl`s and bounds; imported `pub(all)` types and `pub(open)` traits
are `#mbt` automatically, so MoonBit functions over them can be called.
A `#mbt fn` is compiled to a public MoonBit function of the same name that
MoonBit code can call (see
[examples/mbt_types.mbtpp](examples/mbt_types.mbtpp)). The Prelude traits
(`Show`, `Eq`, `Compare`, `Hash`, `ToJson`, `Default`, the operator traits)
are MoonBit's own traits, and `derive(Show, Eq, Compare, Hash)` generates
their instances, which become MoonBit impls for `#mbt` types;
`derive(ToJson, FromJson, Debug)` uses MoonBit's own derive (see
[examples/derive.mbtpp](examples/derive.mbtpp)). Trait objects `&Tr` work as
in MoonBit and can be passed to MoonBit functions (see
[examples/trait_objects.mbtpp](examples/trait_objects.mbtpp)). Errors compile
to MoonBit errors and `async` functions to MoonBit's native `async`; effect
operations that always resume in tail position become plain function calls.

`moon test` runs the examples in `examples/` and the tests in `src/*_test.mbt`.

The manual (language, moonpp, MoonBit interop) is online in English at
<https://greckf.github.io/moonbit-plus-plus/book/en/> and in Chinese at
<https://greckf.github.io/moonbit-plus-plus/book/>; its sources are in [book/en/src](book/en/src)
and [book/src](book/src) (an [mdBook](https://github.com/rust-lang/mdBook):
`node scripts/build-book.mjs` writes `docs/book` and `docs/book/en`,
`node scripts/check-book.mjs` checks the examples). The design
notes are in [doc/mbtpp/proposal.md](doc/mbtpp/proposal.md) (algebraic effects:
[doc/mbtpp/effects.md](doc/mbtpp/effects.md), staged metaprogramming:
[doc/mbtpp/staging.md](doc/mbtpp/staging.md), cubical type theory:
[doc/mbtpp/cubical.md](doc/mbtpp/cubical.md), safe mode:
[doc/mbtpp/safe.md](doc/mbtpp/safe.md), in Chinese), the implementation in
[doc/mbtpp/implementation.md](doc/mbtpp/implementation.md), and the references in
[doc/mbtpp/references.md](doc/mbtpp/references.md).

## Skill for AI coding agents

[`skills/mbtpp`](skills/mbtpp/SKILL.md) is a skill for AI coding agents such as Claude Code: a MoonBit++
syntax reference, how to use `moonpp` and read its errors, and guidelines for reporting issues (written in
Chinese). Copy it to `~/.claude/skills/mbtpp` (or a project's `.claude/skills/mbtpp`) to use it.

## License

Apache-2.0 ([LICENSE](LICENSE)). The built JavaScript contains code of MoonBit's standard
library; its notices are in [NOTICE](NOTICE).

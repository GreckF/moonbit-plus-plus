# Project Agents.md Guide

This is a [MoonBit](https://docs.moonbitlang.com) project.

## Project Structure

- MoonBit packages are organized per directory, for each directory, there is a
  `moon.pkg` file listing its dependencies. Each package has its files and
  blackbox test files (common, ending in `_test.mbt`) and whitebox test files
  (ending in `_wbtest.mbt`).

- In the toplevel directory, there is a `moon.mod` file listing about the
  module and some meta information; the sources are under `src/`.

- `src/parser` (lexer, parser), `src/tt` (the type checker and evaluator),
  `src/interp` (interpreter), `src/codegen` (compiler to MoonBit),
  `src/moonpp` (the build tool), `src/web` (the functions the website calls).

- `docs/` is the website (GitHub Pages): the home page and the playground are
  written by hand; `docs/mbtpp.js`, `docs/examples.js` and `docs/book/` are
  built. Each example in `examples/` has a description in
  `examples/index.json`; the programs of the home page are in `scripts/home/`.

- The manual is written twice, in Chinese (`book/src`) and in English
  (`book/en/src`): change both, keeping the same headings and code blocks.

## Coding convention

- MoonBit code is organized in block style, each block is separated by `///|`,
  the order of each block is irrelevant. In some refactorings, you can process
  block by block independently.

- Try to keep deprecated blocks in file called `deprecated.mbt` in each
  directory.

## Tooling

- `moon fmt` is used to format your code properly.

- `moon info` is used to update the generated interface of the package, each
  package has a generated interface file `.mbti`, it is a brief formal
  description of the package. If nothing in `.mbti` changes, this means your
  change does not bring the visible changes to the external package users, it is
  typically a safe refactoring.

- In the last step, run `moon info && moon fmt` to update the interface and
  format the code. Check the diffs of `.mbti` file to see if the changes are
  expected.

- Run `moon test` to check the test is passed. MoonBit supports snapshot
  testing, so when your changes indeed change the behavior of the code, you
  should run `moon test --update` to update the snapshot.

- Run `moon check --deny-warn` to check the code is linted correctly: CI
  (`.github/workflows/ci.yml`) rejects warnings on every backend, unformatted
  code and out-of-date `.mbti` files.
  CI pins the MoonBit toolchain (`MOONBIT_INSTALL_VERSION` in the workflows);
  to upgrade it, install the new version locally, make `moon fmt`,
  `moon check --deny-warn` and `moon test` pass, change the pin, and update the
  copy of `~/.moon/lib/core/NOTICE` at the end of `NOTICE`.

- When writing tests, you are encouraged to use `inspect` (`debug_inspect` for
  arrays, tuples and options) and run
  `moon test --update` to update the snapshots, only use assertions like
  `assert_eq` when you are in some loops where each snapshot may vary. You can
  use `moon coverage analyze > uncovered.log` to see which parts of your code
  are not covered by tests.

- Scripts (they need Node.js; build moonpp first with
  `moon build --target js --release` and put `bin/` on the `PATH`):
  - `node scripts/check-book-sync.mjs`: the two manuals agree;
  - `node scripts/check-book.mjs`: the code of the manuals checks and runs;
  - `node scripts/check-compiled.mjs`: compiled programs do what `moonpp run`
    does (the examples, and `scripts/compiled/` for cubical type theory);
  - `node scripts/build-web.mjs`, `node scripts/build-book.mjs`: rebuild the
    website and the manual in `docs/` (commit the result).

## Using Git

- Use `git commit` every time you finish a small task or a refactoring, use meaningful commit messages.
- Auto-commit every change set, using `xxx:xxx` style commit messages.

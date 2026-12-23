// Check that compiled programs do what `moonpp run` does:
//   node scripts/check-compiled.mjs [files]
// Runs each program (by default the single-file examples and
// scripts/compiled/, which are programs of cubical type theory) with
// `moonpp run` and `moonpp run --compiled`, and compares the outputs.
import { execFile } from "node:child_process";
import { mkdtempSync, readdirSync, readFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { basename, join } from "node:path";

const root = new URL("..", import.meta.url).pathname.replace(/^\/([A-Za-z]:)/, "$1");
const tmp = mkdtempSync(join(tmpdir(), "mbtpp-compiled-"));
const programs = (dir) =>
  readdirSync(join(root, dir))
    .filter((f) => f.endsWith(".mbtpp"))
    .map((f) => join(root, dir, f))
    .filter((f) => /\bfn main\b/.test(readFileSync(f, "utf8")));

function moonpp(args) {
  return new Promise((done) => {
    // (moonpp is a script on Windows, which needs a shell)
    const cmd = args.map((a) => `"${a}"`).join(" ");
    execFile(`moonpp ${cmd}`, { shell: true, timeout: 120000 }, (err, stdout, stderr) =>
      done({ ok: !err, out: (stdout + stderr).replace(/\r\n/g, "\n") }),
    );
  });
}

async function check(file, k) {
  const out = join(tmp, `p${k}`);
  const a = await moonpp(["run", file]);
  const b = await moonpp(["run", "--compiled", "-o", out, file]);
  // the messages of moonpp and moon
  const text = b.out.replace(/^(compiled to|Finished\.) .*\n/gm, "");
  const same = a.ok && b.ok && a.out === text;
  if (!same) {
    console.log(`${basename(file)}:\n--- run\n${a.out}--- run --compiled\n${text}`);
  }
  return same;
}

const args = process.argv.slice(2);
const files = args.length > 0 ? args : [...programs("examples"), ...programs("scripts/compiled")];
const todo = [...files.entries()];
let ok = 0;
await Promise.all(
  Array.from({ length: Math.min(4, availableParallelism()) }, async () => {
    for (let t = todo.shift(); t; t = todo.shift()) {
      if (await check(t[1], t[0])) ok++;
    }
  }),
);
console.log(`${ok} of ${files.length} programs agree`);
process.exitCode = ok === files.length ? 0 : 1;

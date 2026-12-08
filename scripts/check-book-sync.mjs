// Check that the Chinese manual (book/src) and the English one (book/en/src)
// have the same shape:
//   node scripts/check-book-sync.mjs
// - the same files;
// - in each file, the same number of headings at each level;
// - the same code blocks, in the same order and with the same language;
//   ```moonbit blocks are the same program (comments and string literals,
//   which are translated, are ignored).
// It needs nothing but Node.js; scripts/check-book.mjs runs the examples.
import { readdirSync, readFileSync, statSync } from "node:fs";
import { join, relative, sep } from "node:path";

const root = new URL("..", import.meta.url).pathname.replace(/^\/([A-Za-z]:)/, "$1");
const zh = join(root, "book", "src");
const en = join(root, "book", "en", "src");

// the files under `top`, as paths relative to it
function* files(top, dir = top) {
  for (const name of readdirSync(dir).sort()) {
    const p = join(dir, name);
    if (statSync(p).isDirectory()) yield* files(top, p);
    else yield relative(top, p).split(sep).join("/");
  }
}

const read = (p) => readFileSync(p, "utf8").replace(/\r\n/g, "\n");
const blocks = (text) => [...text.matchAll(/^```(\w*)\n([\s\S]*?)^```/gm)].map((m) => ({ lang: m[1], code: m[2] }));
// headings outside code blocks, by level
const headings = (text) => {
  const counts = {};
  for (const m of text.replace(/^```[\s\S]*?^```/gm, "").matchAll(/^(#{1,6}) /gm)) {
    counts[m[1].length] = (counts[m[1].length] ?? 0) + 1;
  }
  return JSON.stringify(counts);
};
// a program without its comments and the contents of its strings
const program = (code) =>
  code
    .replace(/\/\/.*$/gm, "")
    .replace(/"(?:[^"\\\n]|\\.)*"/g, '""')
    .replace(/'(?:[^'\\\n]|\\.)'/g, "''")
    .replace(/\s+/g, " ")
    .trim();

const problems = [];
const zhFiles = [...files(zh)];
const enFiles = [...files(en)];
for (const f of zhFiles.filter((f) => !enFiles.includes(f))) problems.push(`${f}: only in book/src`);
for (const f of enFiles.filter((f) => !zhFiles.includes(f))) problems.push(`${f}: only in book/en/src`);

for (const f of zhFiles.filter((f) => f.endsWith(".md") && enFiles.includes(f))) {
  const a = read(join(zh, f));
  const b = read(join(en, f));
  if (headings(a) !== headings(b)) {
    problems.push(`${f}: headings differ (zh ${headings(a)}, en ${headings(b)})`);
  }
  const ba = blocks(a);
  const bb = blocks(b);
  if (ba.length !== bb.length) {
    problems.push(`${f}: ${ba.length} code blocks in book/src, ${bb.length} in book/en/src`);
    continue;
  }
  ba.forEach((x, i) => {
    const y = bb[i];
    if (x.lang !== y.lang) {
      problems.push(`${f} (block ${i + 1}): \`\`\`${x.lang} in book/src, \`\`\`${y.lang} in book/en/src`);
    } else if (x.lang === "moonbit" && program(x.code) !== program(y.code)) {
      problems.push(`${f} (block ${i + 1}): the programs differ`);
    }
  });
}

for (const p of problems) console.log(p);
console.log(problems.length === 0 ? `book/src and book/en/src agree (${zhFiles.length} files)` : `${problems.length} differences`);
process.exitCode = problems.length > 0 ? 1 : 0;

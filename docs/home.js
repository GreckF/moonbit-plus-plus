import { encode, highlight, lang, onLang } from "./site.js";
import { groups, home } from "./examples.js";
import { Engine, isError, reindent } from "./engine.js";

const $ = (id) => document.getElementById(id);
const text = {
  zh: {
    run: "运行",
    compile: "编译",
    goals: "显示目标",
    hint: "第一次运行时会下载检查器（约 0.5 MB）。",
    loading: "正在加载检查器…",
    running: "运行中…",
    noGoals: "没有剩下的目标",
    copied: "已复制",
    shell: [
      ["moonpp new hello", "创建项目"],
      ["moonpp check", "类型检查所有包"],
      ["moonpp run", "运行 main 包"],
      ["moonpp run a.mbtpp", "也可以是单个文件"],
      ["moonpp add moonbitlang/x", "添加 MoonBit 依赖"],
      ["moonpp build", "编译成 MoonBit 项目"],
      ["moonpp run --compiled", "编译后运行"],
      ["moonpp fix", "给可以直接对应的声明加上 #mbt"],
    ],
  },
  en: {
    run: "Run",
    compile: "Compile",
    goals: "Show the goals",
    hint: "The first run downloads the checker (about 0.5 MB).",
    loading: "Loading the checker…",
    running: "Running…",
    noGoals: "no goals left",
    copied: "Copied",
    shell: [
      ["moonpp new hello", "create a project"],
      ["moonpp check", "type check all packages"],
      ["moonpp run", "run the main package"],
      ["moonpp run a.mbtpp", "a single file also works"],
      ["moonpp add moonbitlang/x", "add a MoonBit dependency"],
      ["moonpp build", "compile to a MoonBit project"],
      ["moonpp run --compiled", "compile, then run"],
      ["moonpp fix", "add #mbt where it is possible"],
    ],
  },
};
const t = (k) => text[lang()][k];

// ---- features --------------------------------------------------------------

const tabs = [...document.querySelectorAll(".lab [role=tab]")];
const nameOf = (tab) => tab.id.slice("tab-".length);
/** The results so far, by feature. */
const results = {};
let current = tabs[0];
let engine = null;

function showResult() {
  const r = results[nameOf(current)];
  const el = $("result");
  el.className = r && r.err ? "err" : "";
  if (!r) {
    el.innerHTML = '<span class="hint"></span>';
    el.firstChild.textContent = engine ? "" : t("hint");
  } else if (r.code) {
    highlight(el, r.text);
  } else {
    el.textContent = typeof r.text === "function" ? r.text() : r.text;
  }
  // the generated code starts with what connects it to the runtime
  const lines = el.textContent.split("\n");
  const first = r && r.code ? lines.findIndex((l) => l.startsWith("/// MoonBit++ ")) : 0;
  el.scrollTop = (el.scrollHeight * Math.max(0, first)) / lines.length;
}

function show(tab) {
  current = tab;
  const name = nameOf(tab);
  for (const o of tabs) {
    o.setAttribute("aria-selected", String(o === tab));
    o.tabIndex = o === tab ? 0 : -1;
  }
  $("panel").setAttribute("aria-labelledby", tab.id);
  for (const n of document.querySelectorAll("[data-note]")) n.hidden = n.dataset.note !== name;
  $("manual").dataset.book = tab.dataset.manual;
  $("manual").href = (lang() === "zh" ? "book/" : "book/en/") + tab.dataset.manual;
  const shell = tab.dataset.op === "shell";
  document.querySelector(".lab").dataset.op = tab.dataset.op;
  for (const id of ["code", "result", "edit", "go"]) $(id).hidden = shell;
  $("shell").hidden = !shell;
  if (shell) {
    const width = Math.max(...t("shell").map(([c]) => c.length)) + 3;
    highlight($("shell"), t("shell").map(([c, what]) => c.padEnd(width) + "// " + what).join("\n"));
    return;
  }
  highlight($("code"), home[name]);
  // (the proof is at the end of its program)
  $("code").scrollTop = tab.dataset.op === "goals" ? $("code").scrollHeight : 0;
  $("edit").href = "playground.html#code=" + encode(home[name]);
  $("go").textContent = t(tab.dataset.op);
  showResult();
}

/** The goals after each tactic of the proof in `src`. */
async function proofSteps(src) {
  const result = await engine.call("check", [src], 60000);
  if (result !== "ok") return { text: result, err: true };
  const lines = src.split("\n");
  const first = lines.findIndex((l) => l.includes("= proof {"));
  const steps = [];
  for (let k = first + 1; k < lines.length && lines[k].trim() !== "}"; k++) {
    steps.push([lines[k].trim(), await engine.call("goals_at", [k + 1])]);
  }
  const indent = (s) => s.replace(/^(?=.)/gm, "    ");
  return {
    text: () => steps.map(([tactic, goals]) => tactic + "\n" + indent(goals === "done" ? t("noGoals") : goals)).join("\n\n"),
  };
}

async function go() {
  const tab = current;
  const name = nameOf(tab);
  const src = home[name];
  const op = tab.dataset.op;
  engine ??= new Engine();
  results[name] = { text: () => t(engine.loaded ? "running" : "loading") };
  showResult();
  $("go").disabled = true;
  if (op === "goals") {
    results[name] = await proofSteps(src);
  } else {
    const result = await engine.call(op, [src], 60000);
    const err = isError(result);
    results[name] = { text: op === "compile" && !err ? ownCode(reindent(result)) : result, err, code: op === "compile" && !err };
  }
  $("go").disabled = false;
  if (current === tab) showResult();
}

/** The part of the compiled code that comes from the program itself. */
function ownCode(code) {
  const files = code.split(/^(?=\/\/ ==== )/m);
  const own = files.find((f) => /^\/\/ ==== main\b/.test(f));
  return (own ?? code).replace(/^\/\/ ==== .*\n+/, "");
}

$("go").addEventListener("click", go);
tabs.forEach((tab, k) => {
  tab.addEventListener("click", () => show(tab));
  tab.addEventListener("keydown", (e) => {
    const next = { ArrowDown: k + 1, ArrowRight: k + 1, ArrowUp: k - 1, ArrowLeft: k - 1 }[e.key];
    if (next === undefined) return;
    e.preventDefault();
    const to = tabs[(next + tabs.length) % tabs.length];
    show(to);
    to.focus();
  });
});

// ---- examples --------------------------------------------------------------

/** Text with `code` in backquotes. */
function rich(el, s) {
  s.split("`").forEach((part, k) => {
    if (k % 2 === 0) return el.append(part);
    const c = document.createElement("code");
    c.textContent = part;
    el.append(c);
  });
}

function showExamples() {
  $("groups").replaceChildren(
    ...groups.map((g) => {
      const div = document.createElement("div");
      div.className = "group";
      const h = document.createElement("h3");
      h.textContent = g[lang()];
      const ul = document.createElement("ul");
      for (const e of g.examples) {
        const li = document.createElement("li");
        const a = document.createElement("a");
        a.href = "playground.html#example=" + e.name;
        a.textContent = e.name;
        const about = document.createElement("span");
        rich(about, e[lang()]);
        li.append(a, about);
        ul.append(li);
      }
      div.append(h, ul);
      return div;
    }),
  );
}

onLang(() => {
  show(current);
  showExamples();
});
// (the examples were not there yet when the page was opened at them)
if (location.hash === "#examples") $("examples").scrollIntoView();

// ---- commands --------------------------------------------------------------

for (const b of document.querySelectorAll("[data-copy]")) {
  b.addEventListener("click", async () => {
    const pre = b.parentElement.querySelector("pre");
    try {
      await navigator.clipboard.writeText(pre.textContent);
    } catch {
      getSelection().selectAllChildren(pre);
      return;
    }
    const old = [...b.childNodes];
    b.textContent = t("copied");
    setTimeout(() => b.replaceChildren(...old), 1500);
  });
}

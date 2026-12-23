import { decode, encode, highlight, lang, onLang, tokens } from "./site.js";
import { groups } from "./examples.js";
import { Engine, isError, reindent } from "./engine.js";

const $ = (id) => document.getElementById(id);

const text = {
  zh: {
    pick: "选择示例",
    hint: "点击“运行”用解释器执行，点击“编译到 MoonBit”查看生成的代码。",
    checkOk: "✓ 类型检查通过",
    checking: "检查中…",
    loadingChecker: "正在加载检查器…",
    compileFirst: "// 先点击“编译到 MoonBit”",
    noteMain: "编译生成的代码",
    noteRuntime: "编译后的程序共用的代码",
    noOutput: "（没有输出）",
    running: "运行中…",
    compiling: "编译中…",
    copied: "已复制",
    inAddressBar: "链接在地址栏中",
    info: "光标处",
    goals: "证明目标",
    failed: "这一步失败了，它之前的目标",
    done: "没有剩下的目标，证明完成。",
    infoHint: "把光标放在名字上查看它的类型，放在 proof 块中查看证明目标。",
  },
  en: {
    pick: "Pick an example",
    hint: "“Run” runs the program with the interpreter; “Compile to MoonBit” shows the generated code.",
    checkOk: "✓ Type checks",
    checking: "Checking…",
    loadingChecker: "Loading the checker…",
    compileFirst: "// Click “Compile to MoonBit” first",
    noteMain: "the generated code",
    noteRuntime: "code shared by compiled programs",
    noOutput: "(no output)",
    running: "Running…",
    compiling: "Compiling…",
    copied: "Copied",
    inAddressBar: "The link is in the address bar",
    info: "At the cursor",
    goals: "Goals",
    failed: "This step failed; the goals before it",
    done: "No goals left: the proof is complete.",
    infoHint: "Put the cursor on a name to see its type, or in a proof block to see its goals.",
  },
};
const t = (k) => text[lang()][k];

// ---- editors ---------------------------------------------------------------

for (const name of ["mbtpp", "moonbit"]) {
  CodeMirror.defineSimpleMode(name, {
    start: tokens.map(([regex, token]) => ({ regex, token })),
    meta: { lineComment: "//" },
  });
}

const editor = CodeMirror.fromTextArea($("src"), {
  mode: "mbtpp",
  lineNumbers: true,
  indentUnit: 2,
  tabSize: 2,
  matchBrackets: true,
  extraKeys: {
    Tab: (cm) => cm.replaceSelection("  "),
    // (Tab makes an indent, so there has to be another way out)
    Esc: (cm) => cm.getInputField().blur(),
    "Ctrl-Enter": () => runProgram(),
    "Cmd-Enter": () => runProgram(),
    "Shift-Ctrl-Enter": () => compileProgram(),
    "Shift-Cmd-Enter": () => compileProgram(),
  },
});
editor.getInputField().setAttribute("aria-label", "MoonBit++");

const viewer = CodeMirror.fromTextArea($("code"), {
  mode: "moonbit",
  lineNumbers: true,
  readOnly: true,
});

// ---- type checking on edit -------------------------------------------------

const checker = new Engine();
const runner = new Engine();

const loc = /^main\.mbtpp:(\d+):(\d+):/;
let errLine = null;
let checkSeq = 0;
let checkTimer = 0;
/** The result of checking the text of the editor (`null`: not checked yet). */
let checked = null;

function markError(msg) {
  if (errLine !== null) {
    editor.removeLineClass(errLine, "background", "err-line");
    errLine = null;
  }
  const m = loc.exec(msg.replace(/^error: (cannot compile: )?/, ""));
  if (m) {
    errLine = editor.getLineHandle(Number(m[1]) - 1);
    if (errLine) editor.addLineClass(errLine, "background", "err-line");
  }
}

function showStatus() {
  const status = $("status");
  if (checked === null) {
    status.className = "status";
    status.textContent = t(checker.loaded ? "checking" : "loadingChecker");
  } else if (checked === "ok") {
    status.className = "status ok";
    status.textContent = t("checkOk");
  } else {
    status.className = "status err";
    status.textContent = checked;
  }
}

async function checkNow() {
  const seq = ++checkSeq;
  const result = await checker.call("check", [editor.getValue()], 60000);
  if (seq !== checkSeq) return;
  checked = result;
  showStatus();
  markError(result === "ok" ? "" : result);
  showInfo();
}

editor.on("change", () => {
  clearTimeout(checkTimer);
  checkSeq++; // the check that is running is of an old text
  checked = null;
  hideTip();
  showStatus();
  checkTimer = setTimeout(checkNow, 350);
});

$("status").addEventListener("click", () => {
  const m = loc.exec($("status").textContent);
  if (m) {
    editor.focus();
    editor.setCursor({ line: Number(m[1]) - 1, ch: Number(m[2]) - 1 });
  }
});

// ---- types and goals ---------------------------------------------------------

/** Ask the checker about the text it checked last; "" if that is outdated. */
async function ask(op, ...args) {
  if (checked === null) return "";
  const seq = checkSeq;
  const result = await checker.call(op, args, 10000);
  return seq === checkSeq && !result.startsWith("error:") ? result : "";
}

let infoSeq = 0;

async function showInfo() {
  if (checked === null) return; // keep the old one while checking
  const seq = ++infoSeq;
  const { line, ch } = editor.getCursor();
  let goals = await ask("goals_at", line + 1);
  const type = await ask("type_at", line + 1, ch + 1);
  if (seq !== infoSeq || checked === null) return;
  let title = "info";
  if (goals.startsWith("failed\n")) {
    title = "failed";
    goals = goals.slice("failed\n".length);
  } else if (goals !== "") {
    title = "goals";
  }
  $("info-title").textContent = t(title);
  const done = goals === "done";
  const parts = [done ? "" : goals, type].filter((s) => s !== "");
  highlight($("info"), parts.join("\n\n"));
  if (done || parts.length === 0) {
    const hint = document.createElement("span");
    hint.className = "hint";
    hint.textContent = t(done ? "done" : "infoHint");
    $("info").prepend(hint, parts.length > 0 ? "\n\n" : "");
  }
}
editor.on("cursorActivity", showInfo);

const tip = document.createElement("pre");
tip.id = "tip";
tip.hidden = true;
document.body.append(tip);
let tipTimer = 0;
let tipSeq = 0;

function hideTip() {
  clearTimeout(tipTimer);
  tipSeq++;
  tip.hidden = true;
}

const wrapper = editor.getWrapperElement();
wrapper.addEventListener("mousemove", (e) => {
  hideTip();
  const seq = tipSeq;
  const { clientX, clientY } = e;
  if (!e.target.closest(".CodeMirror-line span[class^=cm-]")) return;
  tipTimer = setTimeout(async () => {
    const at = editor.coordsChar({ left: clientX, top: clientY }, "window");
    const word = editor.getTokenAt({ line: at.line, ch: at.ch + 1 });
    const type = await ask("type_at", at.line + 1, word.start + 1);
    if (type === "" || seq !== tipSeq) return;
    highlight(tip, type);
    tip.hidden = false;
    const top = editor.charCoords({ line: at.line, ch: word.start }, "window");
    tip.style.left = Math.max(8, Math.min(top.left, innerWidth - tip.offsetWidth - 8)) + "px";
    const above = top.top - tip.offsetHeight - 4;
    tip.style.top = (above > 8 ? above : top.bottom + 4) + "px";
  }, 250);
});
wrapper.addEventListener("mouseleave", hideTip);
editor.on("scroll", hideTip);

// ---- output ------------------------------------------------------------------

const code = { main: "", runtime: "" };
/** The output: a key of `text`, or what the program wrote. */
let output = { key: "hint" };
let current = "output";

function showOutput() {
  const out = $("output");
  out.className = output.err ? "err" : "";
  if (output.key) {
    out.innerHTML = '<span class="hint"></span>';
    out.firstChild.textContent = t(output.key);
  } else {
    out.textContent = output.text;
  }
}

function showTab(name) {
  current = name;
  for (const tab of document.querySelectorAll(".tab")) {
    tab.setAttribute("aria-selected", String(tab.dataset.tab === name));
  }
  const isCode = name !== "output";
  $("output").hidden = isCode;
  $("viewer").hidden = !isCode;
  if (isCode) {
    viewer.setValue(code[name] || t("compileFirst"));
    viewer.refresh();
  }
  $("note").textContent =
    name === "output" ? output.time ?? "" :
    name === "runtime" ? t("noteRuntime") :
    code.main ? t("noteMain") : "";
}

for (const tab of document.querySelectorAll(".tab")) {
  tab.addEventListener("click", async () => {
    const name = tab.dataset.tab;
    if (name === "runtime" && !code.runtime) {
      code.runtime = reindent(await runner.call("runtime", []));
    }
    showTab(name);
  });
}

function setOutput(o) {
  output = o;
  showOutput();
  showTab("output");
}

async function busy(op, key) {
  const buttons = [$("run"), $("compile")];
  if (buttons[0].disabled) return null;
  for (const b of buttons) b.disabled = true;
  setOutput({ key });
  await runner.ready;
  const start = performance.now();
  const result = await runner.call(op, [editor.getValue()], 60000);
  const time = ((performance.now() - start) / 1000).toFixed(2) + " s";
  for (const b of buttons) b.disabled = false;
  return { result, time };
}

async function runProgram() {
  const r = await busy("run", "running");
  if (r === null) return;
  setOutput(
    r.result === ""
      ? { key: "noOutput", time: r.time }
      : { text: r.result, err: isError(r.result), time: r.time },
  );
}

async function compileProgram() {
  const r = await busy("compile", "compiling");
  if (r === null) return;
  if (isError(r.result)) {
    code.main = "";
    setOutput({ text: r.result, err: true });
  } else {
    code.main = reindent(r.result);
    setOutput({ key: "hint" });
    showTab("main");
  }
}

$("run").addEventListener("click", runProgram);
$("compile").addEventListener("click", compileProgram);

// ---- examples and links --------------------------------------------------------

const select = $("examples");
const all = groups.flatMap((g) => g.examples);
/** The example in the editor (`null`: another program). */
let example = null;

function showExamples() {
  const pick = new Option(t("pick"), "", true);
  pick.disabled = true;
  pick.hidden = true;
  select.replaceChildren(
    pick,
    ...groups.map((g) => {
      const group = document.createElement("optgroup");
      group.label = g[lang()];
      group.append(...g.examples.map((e) => new Option(e.name + ".mbtpp", e.name)));
      return group;
    }),
  );
  select.value = example ? example.name : "";
  select.setAttribute("aria-label", t("pick"));
  $("about").textContent = example ? example[lang()].replaceAll("`", "") : "";
}

function load(source, ex) {
  example = ex;
  code.main = "";
  editor.setValue(source);
  editor.clearHistory();
  setOutput({ key: "hint" });
  showExamples();
}

/** Open what the address names; the first example if it names nothing. */
function open() {
  const [, key, value] = /^#(code|example)=(.*)$/.exec(location.hash) ?? [];
  if (key === "code") {
    try {
      return load(decode(value), null);
    } catch {}
  }
  const ex = (key === "example" && all.find((e) => e.name === value)) || all[0];
  load(ex.code, ex);
}

select.addEventListener("change", () => {
  // (does not fire `hashchange`)
  history.pushState(null, "", "#example=" + select.value);
  open();
});
addEventListener("popstate", open);

$("share").addEventListener("click", async () => {
  const unchanged = example && editor.getValue() === example.code;
  const hash = unchanged ? "#example=" + example.name : "#code=" + encode(editor.getValue());
  history.replaceState(null, "", hash);
  const button = $("share");
  const old = [...button.childNodes];
  button.disabled = true;
  try {
    await navigator.clipboard.writeText(location.href);
    button.textContent = t("copied");
  } catch {
    button.textContent = t("inAddressBar");
  }
  setTimeout(() => {
    button.replaceChildren(...old);
    button.disabled = false;
  }, 1500);
});

open();
onLang(() => {
  showExamples();
  showStatus();
  showOutput();
  showTab(current);
  $("info-title").textContent = t("info");
  showInfo();
});

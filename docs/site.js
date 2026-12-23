// Shared by the pages: the language and the theme (set before the first paint
// by the script in each <head>), links to programs, and highlighting.

const root = document.documentElement;

function save(key, value) {
  try {
    localStorage.setItem(key, value);
  } catch {}
}

// ---- language: elements with data-l="zh" / "en" are shown in that language

export const lang = () => root.dataset.lang;

const listeners = [];
/** Call `f` now and whenever the language changes. */
export function onLang(f) {
  listeners.push(f);
  f();
}

function setLang(l) {
  root.dataset.lang = l;
  root.lang = l === "zh" ? "zh-CN" : "en";
  for (const a of document.querySelectorAll("a[data-book]")) {
    a.href = (l === "zh" ? "book/" : "book/en/") + a.dataset.book;
  }
  for (const f of listeners) f();
}

document.getElementById("lang").addEventListener("click", () => {
  const l = lang() === "zh" ? "en" : "zh";
  save("mbtpp-lang", l);
  setLang(l);
});
setLang(lang());

// ---- theme

const dark = matchMedia("(prefers-color-scheme: dark)");
document.getElementById("theme").addEventListener("click", () => {
  const now = root.dataset.theme || (dark.matches ? "dark" : "light");
  root.dataset.theme = now === "dark" ? "light" : "dark";
  save("mbtpp-theme", root.dataset.theme);
  save("mdbook-theme", now === "dark" ? "light" : "navy"); // the manual
});

// ---- programs in links: base64url of UTF-8

export function encode(s) {
  let bin = "";
  for (const b of new TextEncoder().encode(s)) bin += String.fromCharCode(b);
  return btoa(bin).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}

export function decode(s) {
  const bin = atob(s.replace(/-/g, "+").replace(/_/g, "/"));
  return new TextDecoder().decode(Uint8Array.from(bin, (c) => c.charCodeAt(0)));
}

// ---- highlighting

const keywords =
  "fn let mut if else match enum struct trait impl for in with while return break continue raise try " +
  "catch suberror derive pub priv noraise loop as is guard async defer nobreak lemma proof monad " +
  "unfold forall effect perform resume ctl code Type Prop const type test extern";

/** [regular expression, token classes of the match or of its groups] */
export const tokens = [
  [/\/\/.*/, "comment"],
  [/#\|.*/, "string"],
  [/"(?:[^\\"]|\\.)*"?/, "string"],
  [/'(?:[^\\']|\\.)'/, "string"],
  [/#[a-z_]+/, "meta"],
  [/(fn|lemma)(\s+)([a-z_]\w*)/, ["keyword", null, "def"]],
  [new RegExp("(?:" + keywords.split(" ").join("|") + ")\\b"), "keyword"],
  [/(?:true|false)\b/, "atom"],
  [/0x[0-9a-fA-F_]+|\d[\d_]*(?:\.\d+)?(?:[eE][+-]?\d+)?/, "number"],
  [/@[a-z_]\w*/, "variable-2"],
  [/[A-Z]\w*/, "type"],
  [/[-+*/%=<>!&|^~?:]+/, "operator"],
  [/[a-z_]\w*/, "variable"],
];

/** Fill `el` with highlighted `code`. */
export function highlight(el, code) {
  el.textContent = "";
  let plain = "";
  const add = (text, cls) => {
    if (!cls) {
      plain += text;
      return;
    }
    el.append(plain);
    plain = "";
    const s = document.createElement("span");
    s.className = "cm-" + cls;
    s.textContent = text;
    el.append(s);
  };
  const sticky = tokens.map(([re, cls]) => [new RegExp(re.source, "y"), cls]);
  let i = 0;
  outer: while (i < code.length) {
    for (const [re, cls] of sticky) {
      re.lastIndex = i;
      const m = re.exec(code);
      if (!m) continue;
      if (Array.isArray(cls)) cls.forEach((c, k) => add(m[k + 1], c));
      else add(m[0], cls === "variable" ? null : cls);
      i += m[0].length;
      continue outer;
    }
    add(code[i++], null);
  }
  el.append(plain);
}

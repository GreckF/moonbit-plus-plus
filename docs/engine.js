// The checker, interpreter and compiler (mbtpp.js), run in a worker.

export class Engine {
  constructor() {
    this.next = 0;
    this.spawn();
  }
  spawn() {
    this.pending = new Map();
    this.loaded = false;
    // resolved when the worker has loaded mbtpp.js (it may take long on a
    // slow network, and does not count against the time limit of a call)
    this.ready = new Promise((resolve) => (this.onReady = resolve));
    this.worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
    this.worker.onmessage = (e) => {
      if (e.data.ready) {
        this.loaded = true;
        this.onReady();
        return;
      }
      const p = this.pending.get(e.data.id);
      if (p) {
        this.pending.delete(e.data.id);
        p(e.data.result);
      }
    };
    this.worker.onerror = (e) => {
      e.preventDefault();
      this.restart("error: " + (e.message || "the worker failed"));
    };
  }
  restart(result) {
    this.worker.terminate();
    const ps = [...this.pending.values()];
    this.spawn();
    for (const p of ps) p(result);
  }
  /**
   * Call the function `op` of mbtpp.js; stop it (and answer an error) after
   * `timeout` ms, counted from when the worker is loaded.
   */
  call(op, args, timeout = 0) {
    const id = ++this.next;
    const worker = this.worker;
    const pending = this.pending;
    return new Promise((resolve) => {
      pending.set(id, resolve);
      worker.postMessage({ id, op, args });
      if (timeout > 0) {
        this.ready.then(() => {
          setTimeout(() => {
            if (this.worker === worker && pending.has(id)) {
              this.restart("error: stopped after " + timeout / 1000 + " s (an infinite loop?)");
            }
          }, timeout);
        });
      }
    });
  }
}

/** Is this result of `run` or `compile` an error? */
export const isError = (result) => /^(error:|main\.mbtpp:\d+:\d+:)/.test(result);

/**
 * Indent generated code by its brackets (`moonpp build` runs `moon fmt`,
 * which is not available here).
 */
export function reindent(code) {
  let depth = 0;
  const out = [];
  for (const raw of code.split("\n")) {
    const line = raw.trim();
    let lead = 0;
    while (lead < line.length && "})]".includes(line[lead])) lead++;
    out.push(line === "" ? "" : "  ".repeat(Math.max(0, depth - lead)) + line);
    let inStr = false;
    for (let i = 0; i < line.length; i++) {
      const c = line[i];
      if (inStr) {
        if (c === "\\") i++;
        else if (c === '"') inStr = false;
      } else if (c === '"') inStr = true;
      else if (c === "'" && line[i + 2] === "'") i += 2;
      else if (c === "'" && line[i + 1] === "\\") i = line.indexOf("'", i + 2);
      else if (c === "/" && line[i + 1] === "/") break;
      else if ("{([".includes(c)) depth++;
      else if ("})]".includes(c)) depth--;
      if (i < 0) break;
    }
    if (depth < 0) depth = 0;
  }
  return out.join("\n");
}

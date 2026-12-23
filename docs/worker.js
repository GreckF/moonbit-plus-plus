// Runs the MoonBit++ checker, interpreter and compiler off the main thread,
// so that a program that loops forever can be stopped.
import * as mbtpp from "./mbtpp.js";

self.onmessage = (e) => {
  const { id, op, args } = e.data;
  let result;
  try {
    result = mbtpp[op](...args);
  } catch (err) {
    result =
      err instanceof RangeError
        ? "error: stack overflow (the browser's stack is small; try a smaller input)"
        : "error: " + String(err && err.message ? err.message : err);
  }
  self.postMessage({ id, result });
};

// the import above is loaded: calls are timed from now on
self.postMessage({ ready: true });

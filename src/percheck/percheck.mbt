///|
/// Per-check state of the type checker.
///
/// The rule: every top-level mutable value of `tt` that must start in its
/// initial state at each check is declared with `map`, `array`, `cell` or
/// `state`, which registers its reset here; `reset_all` (called by `setup`)
/// runs them all. Declaring such state and resetting it are the same act, so
/// a reset cannot be forgotten. A mutable global that is NOT declared this way
/// has another lifetime (host configuration, reset at another moment, ...),
/// which its doc comment says. The resets are independent of each other: their
/// order does not matter.
///
/// The registry lives in its own package so that it is initialised before the
/// top-level values of the packages that import it.

///|
/// The resets of the registered state, in order of declaration.
let resets : Array[() -> Unit] = []

///|
/// A registered value, put back to its initial state by `reset` at each
/// `reset_all` (the general form of the constructors below).
pub fn[T] state(value : T, reset : (T) -> Unit) -> T {
  resets.push(() => reset(value))
  value
}

///|
/// A registered map, emptied by `reset_all`.
pub fn[K : Hash + Eq, V] map() -> Map[K, V] {
  state(Map([]), m => m.clear())
}

///|
/// A registered array, emptied by `reset_all`.
pub fn[T] array() -> Array[T] {
  state([], a => a.clear())
}

///|
/// A registered reference, set back to `init` by `reset_all` (`init` must be
/// an immutable value).
pub fn[T] cell(init : T) -> Ref[T] {
  state(Ref(init), r => r.val = init)
}

///|
/// Reset all the registered state.
pub fn reset_all() -> Unit {
  for reset in resets {
    reset()
  }
}

///|
/// The number of registered resets.
pub fn count() -> Int32 {
  resets.length()
}

// ---------------------------------------------------------------------------
// Tables of facts about names

///|
/// How to forget what a table says of a name, and how to give it to another
/// name.
priv struct Table {
  forget : (String) -> Unit
  rename : (String, String) -> Unit
}

///|
/// The tables declared with `names`, in order of declaration.
let tables : Array[Table] = []

///|
/// A registered map whose keys are the names of definitions. A definition can
/// be replaced by another of the same name (a package may define what the
/// Prelude defines): what was found about the first is not true of the second.
/// `forget` and `rename` take it out of all these maps, so that no table can
/// be left behind.
pub fn[V] names() -> Map[String, V] {
  let m : Map[String, V] = map()
  tables.push({
    forget: n => m.remove(n),
    rename: (n, to) => {
      if m.get(n) is Some(v) {
        m.remove(n)
        m.set(to, v)
      }
    },
  })
  m
}

///|
/// A registered array of names of definitions, in some order.
pub fn name_list() -> Array[String] {
  let a : Array[String] = array()
  tables.push({
    forget: n => a.retain(x => x != n),
    rename: (n, to) => {
      for k, x in a {
        if x == n {
          a[k] = to
        }
      }
    },
  })
  a
}

///|
/// Nothing is known any more of the definition `n`.
pub fn forget(n : String) -> Unit {
  for t in tables {
    (t.forget)(n)
  }
}

///|
/// The definition `n` is now called `to`; nothing is known of `n`.
pub fn rename(n : String, to : String) -> Unit {
  for t in tables {
    (t.rename)(n, to)
  }
}

// ---------------------------------------------------------------------------
// State that is also reset at other moments

///|
/// A part of the state, which can be reset alone. It is declared with the
/// methods of the group.
struct Group {
  resets : Array[() -> Unit]
}

///|
/// The state of the kernel, which may start again (`tt`, `compare_levels`).
pub let kernel : Group = { resets: [], }

///|
pub fn[T] Group::state(self : Group, value : T, reset : (T) -> Unit) -> T {
  self.resets.push(() => reset(value))
  state(value, reset)
}

///|
pub fn[K : Hash + Eq, V] Group::map(self : Group) -> Map[K, V] {
  self.state(Map([]), m => m.clear())
}

///|
pub fn[T] Group::array(self : Group) -> Array[T] {
  self.state([], a => a.clear())
}

///|
/// (`init` must be an immutable value.)
pub fn[T] Group::cell(self : Group, init : T) -> Ref[T] {
  self.state(Ref(init), r => r.val = init)
}

///|
pub fn Group::reset(self : Group) -> Unit {
  for reset in self.resets {
    reset()
  }
}

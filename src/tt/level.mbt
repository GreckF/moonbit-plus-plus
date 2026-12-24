///|
/// Universe levels (see doc/mbtpp/safe.md). The elaborator only carries them
/// along: it takes all universes to be the same. The kernel (kernel.mbt)
/// checks them.

///|
pub(all) enum LVar {
  /// A universe level of the declaration.
  LParam(String)
  /// A level to be found by the kernel: a metavariable whose solution is
  /// `VU(l)`.
  LMeta(Int32)
} derive(Eq, Debug)

///|
pub extend LVar with Eq::{equal, not_equal}

///|
pub extend LVar with @moonbitlang/core/debug.Debug::{to_repr}

///|
/// `max(n, x1 + k1, x2 + k2, ..)`. In normal form: the variables are sorted
/// and distinct, and `n` is 0 or greater than every `k`; so two levels are
/// equal whatever their variables are iff they are the same.
pub(all) enum Level {
  /// Not written (`Type(_)`, an inferred type): the kernel finds it.
  LAny
  LMax(Int32, Array[(LVar, Int32)])
  /// `PreType`: the types of cubical type theory without transport and
  /// composition (the interval, `IsOne(phi)`, `Extension(..)`, and the
  /// functions of these). A variable cannot stand for one of them.
  LPre
  /// The universe of `PreType` and of the functions into it. It cannot be
  /// written, and no variable has such a type: `PreType` is closed under
  /// functions from any type, so if it were in itself, or if one could take
  /// functions from a type that it is in, there would be a paradox.
  LPreType
} derive(Eq, Debug)

///|
pub extend Level with Eq::{equal, not_equal}

///|
pub extend Level with @moonbitlang/core/debug.Debug::{to_repr}

///|
pub let level_zero : Level = LMax(0, [])

///|
fn lvar_less(a : LVar, b : LVar) -> Bool {
  match (a, b) {
    (LParam(x), LParam(y)) => x < y
    (LParam(_), LMeta(_)) => true
    (LMeta(_), LParam(_)) => false
    (LMeta(m), LMeta(n)) => m < n
  }
}

///|
/// The normal form of `max(n, atoms)`.
fn level_norm(n : Int32, atoms : Array[(LVar, Int32)]) -> Level {
  let out : Array[(LVar, Int32)] = []
  for a in atoms {
    match out.search_by(b => b.0 == a.0) {
      Some(i) => if a.1 > out[i].1 { out[i] = a }
      None => {
        let mut i = 0
        while i < out.length() && lvar_less(out[i].0, a.0) {
          i = i + 1
        }
        out.insert(i, a)
      }
    }
  }
  LMax(if out.iter().any(a => a.1 >= n) { 0 } else { n }, out)
}

///|
fn level_var(x : LVar) -> Level {
  LMax(0, [(x, 0)])
}

///|
fn Level::succ(self : Level, k : Int32) -> Level {
  let limit = 1000000000
  // (the parser only takes small numbers, but a function can use itself at
  // ever higher levels)
  if self is LMax(n, atoms) &&
    (n > limit || k > limit || atoms.iter().any(a => a.1 > limit)) {
    abort("a universe level is too high")
  }
  match self {
    LAny => self
    LPre | LPreType => LPreType
    LMax(n, atoms) =>
      level_norm(
        // (`max(0, x + 1)`: the 0 stands for nothing)
        if n == 0 && !atoms.is_empty() {
          0
        } else {
          n + k
        },
        atoms.map(a => (a.0, a.1 + k)),
      )
  }
}

///|
fn Level::max(self : Level, other : Level) -> Level {
  match (self, other) {
    (LPreType, _) | (_, LPreType) => LPreType
    (LPre, _) | (_, LPre) => LPre
    (LAny, _) | (_, LAny) => LAny
    (LMax(n, a), LMax(m, b)) => level_norm(if n > m { n } else { m }, a + b)
  }
}

///|
/// Replace the variables of a level.
fn Level::subst(self : Level, f : (LVar) -> Level?) -> Level {
  match self {
    LAny | LPre | LPreType => self
    LMax(n, atoms) => {
      let mut out = LMax(n, [])
      for a in atoms {
        out = out.max(
          match f(a.0) {
            Some(l) => l.succ(a.1)
            None => LMax(0, [a])
          },
        )
      }
      out
    }
  }
}

///|
fn Level::has_var(self : Level, p : (LVar) -> Bool) -> Bool {
  match self {
    LAny | LPre | LPreType => false
    LMax(_, atoms) => atoms.iter().any(a => p(a.0))
  }
}

///|
pub fn Level::show(self : Level) -> String {
  match self {
    LAny => "_"
    LPre => "pre"
    LPreType => "pre + 1"
    LMax(n, atoms) => {
      let parts = atoms.map(a => {
        let x = match a.0 {
          LParam(x) => x
          LMeta(m) => "?" + m.to_string()
        }
        if a.1 == 0 {
          x
        } else {
          x + " + " + a.1.to_string()
        }
      })
      if n > 0 || parts.is_empty() {
        parts.insert(0, n.to_string())
      }
      if parts.length() == 1 {
        parts[0]
      } else {
        "max(" + parts.join(", ") + ")"
      }
    }
  }
}

///|
/// `Type`, `Type(1)`, `Type(u)`.
pub fn show_universe(l : Level) -> String {
  let l = if kernel_on.val { l.known() } else { l }
  match l {
    LAny | LMax(0, []) => "Type"
    LPre => "PreType"
    LPreType => "the universe of `PreType`"
    _ => "Type(" + l.show() + ")"
  }
}

///|
/// The level written `e`.
fn level_of_expr(e : @parser.LevelExpr) -> Level {
  match e {
    LvNum(n) => LMax(n, [])
    LvName(_, x) => level_var(LParam(x))
    LvSucc(l, n) => level_of_expr(l).succ(n)
    LvMax(ls) => {
      let mut out = level_zero
      for l in ls {
        out = out.max(level_of_expr(l))
      }
      out
    }
    LvHole => LAny
  }
}

///|
/// `t` where all universes are at the level `LAny`, without the marks of
/// explicit levels: what the elaborator computes with.
fn erase_levels(t : Tm) -> Tm {
  match t {
    U(LAny) => t
    U(_) => U(LAny)
    // (the marks of the terms for the kernel)
    App(App(Global(n), _, _), f, _) if is_k_mark(n) => erase_levels(f)
    _ => tm_map(t, erase_levels)
  }
}

///|
/// The mark of explicit levels: `f.{l1, l2}` is
/// `%levels[Type(l1), Type(l2)](f)`, nested.
fn with_levels(t : Tm, ls : Array[Level]) -> Tm {
  match t {
    // the mark is on the function
    App(App(Global("%mcall"), _, _) as m, call, i) =>
      App(m, with_levels(call, ls), i)
    // (a path constructor applied to a dimension: on the path)
    App(App(pa, p, i), r, j) if flatten_app(pa) is (Global("%papp"), [_, _, _]) =>
      App(App(pa, with_levels(p, ls), i), r, j)
    App(f, a, i) => App(with_levels(f, ls), a, i)
    _ => {
      let mut out = t
      for k = ls.length() - 1; k >= 0; k = k - 1 {
        out = App(App(Global("%levels"), U(ls[k]), Impl), out, Expl)
      }
      out
    }
  }
}

///|
/// Checking the Prelude (its universes are inferred).
let checking_prelude : Ref[Bool] = @percheck.cell(false)

///|
/// The interfaces of the imports are being elaborated: there, `Type` is the
/// first universe, as in the sources (`check_interface` compares them so).
let loading_imports : Ref[Bool] = @percheck.cell(false)

///|
/// Collect the universe levels named in `t`.
fn level_names(t : Tm, out : Array[String]) -> Unit {
  match t {
    U(LMax(_, atoms)) =>
      for a in atoms {
        if a.0 is LParam(x) && !out.contains(x) {
          out.push(x)
        }
      }
    Var(_) | Global(_) | Lit(_) => ()
    _ =>
      ignore(
        tm_map(t, x => {
          level_names(x, out)
          x
        }),
      )
  }
}

///|
/// The universe levels of the definition `what`: those written
/// (`f.{u, v}`), or those that its type mentions (then its body can only use
/// these).
fn note_levels(
  cxt : Cxt,
  what : String,
  ts : Array[Tm],
) -> Unit raise ElabError {
  let used : Array[String] = []
  for t in ts {
    level_names(t, used)
  }
  // a constructor or a method has the levels of its type
  let owner = match what.rev_find("::") {
    Some(i) => {
      let d = what.unsafe_substring(start=0, end=i)
      if globals.get(d) is Some({ kind: GData(_), .. }) &&
        !(globals.get(what) is Some({ kind: GFunc(_, _, _), .. })) {
        d
      } else {
        what
      }
    }
    None => what
  }
  let is_type = globals.get(owner) is Some({ kind: GData(_), .. })
  match level_params.get(owner) {
    Some(ls) if level_params_written.contains(owner) ||
      !(is_type || !globals.contains(owner)) =>
      for x in used {
        if !ls.contains(x) {
          cxt.fail(
            "unknown universe level " +
            x +
            (if level_params_written.contains(owner) {
              " (the levels of " +
              owner +
              " are " +
              (if ls.is_empty() { "none" } else { ls.join(", ") }) +
              ")"
            } else {
              " (the type of " + owner + " does not mention it)"
            }),
          )
        }
      }
    Some(ls) =>
      for x in used {
        if !ls.contains(x) {
          ls.push(x)
        }
      }
    None => level_params.set(owner, used)
  }
}

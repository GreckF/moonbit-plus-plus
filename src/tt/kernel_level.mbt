///|
/// The levels of the kernel (kernel.mbt): instances of the definitions that
/// take universe levels, and the constraints between levels.

///|
/// The kernel is running: levels are compared.
let kernel_on : Ref[Bool] = @percheck.kernel.cell(false)

///|
/// The globals of the elaborator while the kernel is running (it has its
/// own, whose types and bodies have all their levels).
let elab_globals : Map[String, GEntry] = @percheck.kernel.map()

///|
/// A definition whose type was checked by the kernel.
priv struct KEntry {
  /// Its universe levels: those written (or named in its type), then the
  /// inferred ones.
  levels : Array[String]
  ty : Tm
  mut body : Tm?
  /// Are the levels of a use determined by its arguments, and is its body the
  /// same at all levels? Then a use does not say its levels: it is `f`, not
  /// `f.{0}`.
  plain : Bool
}

///|
let kentries : Map[String, KEntry] = @percheck.kernel.map()

///|
/// The instances: `f.{0, u}` -> (`f`, its levels).
let kinstances : Map[String, (String, Array[Level])] = @percheck.kernel.map()

///|
/// The definition that `n` is an instance of (or `n` itself).
fn k_base(n : String) -> String {
  match kinstances.get(n) {
    Some((b, _)) => b
    None => n
  }
}

///|
/// Are `a` and `b` the same definition (at levels that are equal)?
fn same_global(a : String, b : String) -> Bool raise UnifyError {
  if a == b {
    return true
  }
  if !kernel_on.val {
    return false
  }
  match (kinstances.get(a), kinstances.get(b)) {
    (Some((x, ls1)), Some((y, ls2))) if x == y => {
      for k = 0; k < ls1.length(); k = k + 1 {
        unify_levels(ls1[k], ls2[k])
      }
      true
    }
    _ => false
  }
}

///|
/// Are `a` and `b` the same constructor, of the same type?
fn same_con(a : String, b : String) -> Bool {
  a == b || (kernel_on.val && k_base(a) == k_base(b))
}

///|
/// Which of the constructors `cons` is `c`?
fn con_place(cons : Array[String], c : String) -> Int32? {
  for k = 0; k < cons.length(); k = k + 1 {
    if same_con(cons[k], c) {
      return Some(k)
    }
  }
  None
}

///|
/// Replace the solved variables of a level.
fn Level::resolve(self : Level) -> Level {
  self.subst(x => {
    match x {
      LMeta(m) =>
        match metas[m].sol {
          Some(VU(l)) => Some(l.resolve())
          _ => None
        }
      LParam(_) => None
    }
  })
}

///|
/// A level to show in an error: what is not known is as low as possible.
fn Level::known(self : Level) -> Level {
  match
    self
    .resolve()
    .subst(x => if x is LMeta(_) { Some(level_zero) } else { None }) {
    LMax(n, atoms) => level_norm(n, atoms)
    l => l
  }
}

///|
fn fresh_level() -> Level {
  if !checks.val.universes {
    return LAny
  }
  let m = new_meta()
  // (`lax` tells the levels from the guards of the constraints)
  metas[m].lax = true
  level_var(LMeta(m))
}

///|
/// `f` on the levels of `t`, also those of its instances. (`as_is`: see
/// `k_instance`.)
fn map_levels(t : Tm, f : (Level) -> Level, as_is~ : Bool = false) -> Tm {
  match t {
    U(l) => U(f(l))
    Global(n) =>
      match kinstances.get(n) {
        Some((b, ls)) => Global(k_instance(b, ls.map(f), as_is~))
        None => t
      }
    _ => tm_map(t, x => map_levels(x, f, as_is~))
  }
}

///|
/// `t` at the levels `ls`. The result is the same whatever the solutions of
/// the variables in `ls` are now: it may be kept, and the unifier may take
/// them back (`restore_metas`).
fn subst_levels(t : Tm, xs : Array[String], ls : Array[Level]) -> Tm {
  if xs.is_empty() {
    return t
  }
  map_levels(as_is=true, t, l => {
    l
    .resolve()
    .subst(v => {
      match v {
        LParam(x) => xs.search(x).map(i => ls[i])
        LMeta(_) => None
      }
    })
  })
}

///|
/// The name of `name` at the levels `ls`; it is made a global of the kernel.
/// With `as_is`, the solutions of the variables in `ls` are not looked at.
fn k_instance(
  name : String,
  ls : Array[Level],
  as_is~ : Bool = false,
) -> String {
  let e = kentries[name]
  if e.plain || ls.is_empty() {
    return name
  }
  let ls = if as_is { ls } else { ls.map(l => l.resolve()) }
  let key = name + ".{" + ls.map(l => l.show()).join(", ") + "}"
  if kinstances.contains(key) && globals.contains(key) {
    return key
  }
  kinstances.set(key, (name, ls))
  let at = (n : String) => {
    if kentries.contains(n) && !kentries[n].plain {
      n + ".{" + ls.map(l => l.show()).join(", ") + "}"
    } else {
      n
    }
  }
  let kind = match elab_globals[name].kind {
    GFunc(_, i, n) => GFunc(None, i, n)
    GData(di) => GData({ ..di, name: key, cons: di.cons.map(at), })
    GCon(ci) => GCon({ ..ci, name: key, data: at(ci.data), })
    k => k
  }
  // (registered first: its type may mention it)
  let ty = subst_levels(e.ty, e.levels, ls)
  set_global(key, { name: key, ty, vty: VU(LAny), kind, })
  set_global(key, { name: key, ty, vty: eval([], ty), kind, })
  // a datatype and its constructors come together
  match kind {
    GData(_) =>
      match elab_globals[name].kind {
        GData(di) =>
          for c in di.cons {
            if kentries.contains(c) {
              ignore(k_instance(c, ls, as_is=true))
            }
          }
        _ => ()
      }
    GCon(_) =>
      match elab_globals[name].kind {
        GCon(ci) => ignore(k_instance(ci.data, ls, as_is=true))
        _ => ()
      }
    _ => ()
  }
  key
}

///|
/// Called when the evaluator meets the global `n`: an instance gets its body
/// when it is first needed (a function may use itself at ever higher
/// levels), and what the kernel has not checked (used by the evaluator
/// itself) is that of the elaborator.
fn k_touch(n : String) -> Unit {
  match globals.get(n) {
    Some({ kind: GFunc(None, imperative, arity), .. } as g) =>
      match kinstances.get(n) {
        Some((b, ls)) =>
          match kentries[b] {
            { body: Some(t), levels, .. } =>
              g.set_kind(
                GFunc(Some(subst_levels(t, levels, ls)), imperative, arity),
              )
            _ => ()
          }
        None => ()
      }
    Some(_) => ()
    None =>
      match (kinstances.get(n), elab_globals.get(n)) {
        (Some((b, ls)), _) => ignore(k_instance(b, ls, as_is=true))
        (_, Some(g)) => {
          set_global(n, { ..g, ty: erase_levels(g.ty), })
          match g.kind {
            GFunc(Some(b), _, _) => k_adopt(b)
            GCon(ci) => k_touch(ci.data)
            GData(di) =>
              for c in di.cons {
                k_touch(c)
              }
            _ => ()
          }
        }
        _ => ()
      }
  }
}

///|
/// Use the elaborator's term `t`: the globals that it mentions are those of
/// the elaborator if the kernel does not have them.
fn k_adopt(t : Tm) -> Unit {
  let ms : Map[String, Bool] = Map([])
  mentioned(t, ms)
  for m, _ in ms {
    if !globals.contains(m) {
      k_touch(m)
    }
  }
}

// ---------------------------------------------------------------------------
// Constraints

///|
/// A constraint between levels that is not solved yet: `l1 = l2`, or `l1 <=
/// l2`. The metavariable `guard_` is solved while the constraint stands: when
/// the unifier goes back to an earlier state, it is unsolved again, and the
/// constraint forgotten.
priv struct LevelGoal {
  guard_ : Int32
  l1 : Level
  l2 : Level
  le : Bool
  /// What it comes from, for an error.
  why : () -> String
}

///|
let level_goals : Array[LevelGoal] = @percheck.kernel.array()

///|
fn add_level_goal(
  l1 : Level,
  l2 : Level,
  le : Bool,
  why : () -> String,
) -> Unit {
  let m = new_meta()
  metas[m].sol = Some(VProp)
  level_goals.push({ guard_: m, l1, l2, le, why, })
}

///|
fn is_level_meta(v : LVar) -> Bool {
  v is LMeta(_)
}

///|
/// `a <= b`, whatever the values of the variables.
fn Level::below(self : Level, other : Level) -> Bool {
  self.max(other) == other
}

///|
/// Equate two universes. The elaborator takes them all to be equal.
fn unify_levels(l1 : Level, l2 : Level) -> Unit raise UnifyError {
  if !kernel_on.val || !checks.val.universes {
    return
  }
  if l1 is LAny || l2 is LAny {
    if l1 is LAny && l2 is LAny {
      return
    }
    raise UnifyError("a universe whose level is not known")
  }
  let a = l1.resolve()
  let b = l2.resolve()
  if a != b && (a is (LPre | LPreType) || b is (LPre | LPreType)) {
    raise UnifyError("a type without transport")
  }
  if a == b || solve_level(a, b) || solve_level(b, a) {
    return
  }
  if !a.has_var(is_level_meta) && !b.has_var(is_level_meta) {
    raise UnifyError("different universes")
  }
  add_level_goal(a, b, false, () => "")
}

///|
/// Solve `?m + k = l`.
fn solve_level(a : Level, l : Level) -> Bool {
  guard a is LMax(0, [(LMeta(m), k)]) && l is LMax(n, atoms) else {
    return false
  }
  if atoms.iter().any(x => x.0 == LMeta(m) || x.1 < k) ||
    ((atoms.is_empty() || n > 0) && n < k) {
    return false
  }
  let sol = LMax(if n > 0 { n - k } else { 0 }, atoms.map(x => (x.0, x.1 - k)))
  // (`max(1, u + 1) - 1` is `u`)
  let sol = match sol {
    LMax(n, atoms) => level_norm(n, atoms)
    l => l
  }
  solve_meta(m, VU(sol))
  true
}

///|
/// `l1 <= l2`, for the reason `why`.
fn require_below(l1 : Level, l2 : Level, why : () -> String) -> Unit {
  if checks.val.universes && !l1.resolve().below(l2.resolve()) {
    add_level_goal(l1, l2, true, why)
  }
}

///|
/// Solve the constraints since the goal `from`. The levels `least` (of
/// datatypes) are as low as possible; the others are given by `generalise`
/// if the types `sig` mention them, or as low as possible.
fn solve_level_goals(
  from : Int32,
  first_meta : Int32,
  least : Array[Int32],
  generalise : ((Int32) -> Level)?,
  sig~ : Array[Tm] = [],
) -> Unit raise ElabError {
  let goals : Array[LevelGoal] = []
  while level_goals.length() > from {
    let g = level_goals.pop().unwrap()
    if metas[g.guard_].sol is Some(_) {
      goals.push(g)
    }
  }
  goals.rev_in_place()
  solve_level_equations(goals)
  solve_level_maxima(goals)
  // is `?m` bounded above?
  let bounded = (m : Int32) => {
    goals
    .iter()
    .any(g => {
      g.l1.resolve().has_var(x => x == LMeta(m)) &&
      !least.iter().any(d => g.l2.resolve().has_var(x => x == LMeta(d)))
    })
  }
  if generalise is Some(f) {
    let named : Map[Int32, Bool] = Map([])
    for t in sig {
      ignore(
        map_levels(t, l => {
          if l.resolve() is LMax(_, atoms) {
            for a in atoms {
              if a.0 is LMeta(m) {
                named.set(m, true)
              }
            }
          }
          l
        }),
      )
    }
    for m = first_meta; m < metas.length(); m = m + 1 {
      if metas[m].sol is None &&
        metas[m].lax &&
        named.contains(m) &&
        !least.contains(m) &&
        !bounded(m) {
        solve_meta(m, VU(f(m)))
      }
    }
  }
  let rest = least.copy()
  for m = first_meta; m < metas.length(); m = m + 1 {
    if !rest.contains(m) {
      rest.push(m)
    }
  }
  for m in rest {
    if metas[m].sol is None && metas[m].lax {
      let l = least_level(goals, m)
      // (a level above itself has no solution)
      if l.has_var(x => x == LMeta(m)) {
        continue
      }
      solve_meta(m, VU(l))
    }
  }
  solve_level_equations(goals)
  if goals.length() > 0 {
    level_goal_fails(goals[0])
  }
}

///|
/// `g` does not hold.
fn level_goal_fails(g : LevelGoal) -> Unit raise ElabError {
  let (a, b) = (g.l1.known(), g.l2.known())
  raise ElabError(
    { line: 0, col: 0, },
    if g.le {
      "the universe level " +
      a.show() +
      " is not below " +
      b.show() +
      ": " +
      (g.why)()
    } else {
      "the universe levels " + a.show() + " and " + b.show() + " differ"
    },
  )
}

///|
/// Remove the goals that hold, and solve equations as long as they give
/// something.
fn solve_level_equations(goals : Array[LevelGoal]) -> Unit raise ElabError {
  let mut again = true
  while again {
    again = false
    for k = 0; k < goals.length(); k = k + 1 {
      let g = goals[k]
      let (a, b) = (g.l1.resolve(), g.l2.resolve())
      if (if g.le { a.below(b) } else { a == b }) {
        ignore(goals.remove(k))
        again = true
        break
      }
      if !g.le && (solve_level(a, b) || solve_level(b, a)) {
        ignore(goals.remove(k))
        again = true
        break
      }
      if !a.has_var(is_level_meta) && !b.has_var(is_level_meta) {
        level_goal_fails(g)
      }
    }
  }
}

///|
/// Solve `max(?m, a) = b` where `a <= b`: `?m` is `b`.
fn solve_level_maxima(goals : Array[LevelGoal]) -> Unit raise ElabError {
  let mut again = true
  while again {
    again = false
    for g in goals {
      if g.le {
        continue
      }
      for side in [(g.l1, g.l2), (g.l2, g.l1)] {
        let (a, b) = (side.0.resolve(), side.1.resolve())
        guard a is LMax(n, atoms) && !again else { continue }
        for k = 0; k < atoms.length(); k = k + 1 {
          if atoms[k].0 is LMeta(_) {
            let rest = LMax(n, atoms.filter(x => x.0 != atoms[k].0))
            if rest.below(b) && solve_level(LMax(0, [atoms[k]]), b) {
              again = true
              break
            }
          }
        }
      }
    }
    if again {
      solve_level_equations(goals)
    }
  }
}

///|
/// The least value of `?m` for which the constraints `l <= ?m` hold.
fn least_level(goals : Array[LevelGoal], m : Int32) -> Level {
  let mut l = level_zero
  for g in goals {
    let (a, b) = (g.l1.resolve(), g.l2.resolve())
    if b is LMax(_, atoms) && a is LMax(n, xs) {
      for x in atoms {
        if x.0 == LMeta(m) {
          let xs = xs.filter(y => {
            !(y.0 == LMeta(m) && y.1 <= x.1) &&
            !LMax(0, [y]).below(LMax(0, atoms.filter(z => z.0 != LMeta(m))))
          })
          l = l.max(
            LMax(
              if n > x.1 {
                n - x.1
              } else {
                0
              },
              xs.map(y => (y.0, if y.1 > x.1 { y.1 - x.1 } else { 0 })),
            ),
          )
        }
      }
    }
  }
  match l {
    LMax(n, xs) => level_norm(n, xs)
    _ => l
  }
}

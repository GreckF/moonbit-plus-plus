///|
/// Implicit arguments that a program computes again. In
/// `let a = say(1); get(V(a))`, where `get[x : Int](p : V(x))`, unification
/// finds the value of `a`: `x` is `say(1)`, and a program that computes `x`
/// would say it twice (or get another value, if `say` counts). So the calls in
/// implicit arguments are given the names that the program has for their
/// values, before the kernel checks the package. An argument with effects that
/// has no name, as in `get(V(say(1)))`, is an error: what is written once
/// happens once.

///|
/// A variable whose value is computed by calls: its level and its value, a
/// term over the variables before it (also with its first function unfolded).
/// `stage`: see staging.mbt.
priv struct NamedValue {
  lvl : Int32
  values : Array[Tm]
  stage : Int32
}

///|
/// Is `t`, under `lvl` variables, the value of this variable?
fn NamedValue::has_value(self : NamedValue, t : Tm, lvl : Int32) -> Bool {
  self.values.iter().any(v => tm_eq(t, shift_tm(v, lvl - self.lvl, 0)))
}

///|
/// The variables at some place of a program.
priv struct Names {
  /// Their values, as far as they are known.
  env : Env
  named : Array[NamedValue]
  /// What was computed before, and the number of variables there (in safe
  /// mode).
  done : Array[(Int32, Tm)]
  /// The levels of the `let mut` variables.
  muts : Array[Int32]
  stage : Int32
}

///|
fn Names::lvl(self : Names) -> Int32 {
  self.env.length()
}

///|
fn Names::at_stage(self : Names, d : Int32) -> Names {
  { ..self, stage: self.stage + d, }
}

///|
/// Under `n` more variables, of which nothing is known.
fn Names::bind(self : Names, n : Int32) -> Names {
  let env = self.env.copy()
  for _ in 0..<n {
    env.push(v_var(env.length()))
  }
  { ..self, env, }
}

///|
/// Under a `let mut` variable: its value changes, and with it what is written
/// with it.
fn Names::bind_mut(self : Names) -> Names {
  { ..self.bind(1), muts: [..self.muts, self.lvl()], }
}

///|
/// Under variables with the values `vs` (values of this place). `renames`: they
/// are other names of variables.
fn Names::with_values(
  self : Names,
  vs : Array[Val],
  renames~ : Bool = false,
) -> Names {
  let env = self.env.copy()
  let named = self.named.copy()
  let done = self.done.copy()
  for v in vs {
    let lvl = env.length()
    if is_large(v, lvl) {
      env.push(v_var(lvl))
      continue
    }
    let value = quote(lvl, v)
    if var_exists(value, 0, ix => self.muts.contains(lvl - 1 - ix)) {
      // (the variable keeps the value that this has now)
      env.push(v_var(lvl))
      continue
    }
    if checks.val.purity && has_call(value) {
      done.push((lvl, value))
    }
    // (an error is not the value of a variable, nor has another name for a
    // variable a value of its own)
    if !raises(v) &&
      has_call(value) &&
      !named
      .iter()
      .any(x => x.stage == self.stage && renames && x.has_value(value, lvl)) {
      let values = [value]
      if v is VGlobal(_, _, ..) {
        let open = quote(lvl, force(v))
        if has_call(open) && !tm_eq(open, value) {
          values.push(open)
        }
      }
      named.push({ lvl, values, stage: self.stage, })
    }
    env.push(v)
  }
  { ..self, env, named, done, }
}

///|
/// `t`, whose calls are replaced by the variables with their values. It is
/// under `d` variables of its own; the calls of `written` are not those of a
/// variable.
fn Names::name_calls(
  self : Names,
  t : Tm,
  written : Array[Tm],
  d~ : Int32 = 0,
) -> Tm {
  let lvl = self.lvl() + d
  // (what an array has may have changed since the variable got its value)
  let same = if !checks.val.purity && !self.named.is_empty() && tm_reads(t) {
    []
  } else {
    self.named.filter(x => x.stage == self.stage && x.has_value(t, lvl))
  }
  match same {
    [] => tm_map_d(t, d, (x, d) => self.name_calls(x, written, d~))
    // (which one it was is not known: if the call does something, that is an
    // error)
    [x, .. others] =>
      if written.iter().any(w => is_written(t, w, d)) ||
        (!others.is_empty() && tm_acts(t, self.bind(d).env)) {
        t
      } else {
        Var(lvl - 1 - x.lvl)
      }
  }
}

///|
/// The implicit argument `t` with names for its calls.
fn Names::name(self : Names, t : Tm, written : Array[Tm]) -> Tm {
  let r = self.name_calls(t, written)
  if !has_call(r) {
    return r
  }
  // (it may mention variables where the values have what these are)
  let full = self.name_calls(quote(self.lvl(), eval(self.env, t)), written)
  if !has_call(full) || (tm_acts(r, self.env) && !tm_acts(full, self.env)) {
    full
  } else {
    r
  }
}

///|
/// Is the call `t`, which is under `d` variables more than `w`, a part of `w`
/// that a program computes?
fn is_written(t : Tm, w : Tm, d : Int32) -> Bool {
  letrec go = (x : Tm, k : Int32) => {
    match x {
      _ if k >= d && tm_eq(x, shift_tm(t, k - d, 0)) => true
      App(f, _, Impl) => go(f, k)
      _ => tm_any(x, k, types=false, go)
    }
  }
  go(w, 0)
}

///|
/// `t` at the place `names`, whose implicit arguments have names for their
/// calls. `left`: those that would do again what is written once.
fn name_implicits(t : Tm, names : Names, left : Array[Tm]) -> Tm {
  let go = (x : Tm) => name_implicits(x, names, left)
  match t {
    Let(x, ty, v, b) => {
      let under = if is_prop_head(ty) {
        names.bind(1)
      } else {
        names.with_values([eval(names.env, v)], renames=v is Var(_))
      }
      Let(x, ty, go(v), name_implicits(b, under, left))
    }
    LetMut(x, ty, v, b) =>
      LetMut(x, ty, go(v), name_implicits(b, names.bind_mut(), left))
    Match(ss, cls) => {
      let vs = ss.map(s => eval(names.env, s))
      Match(
        ss.map(go),
        cls.map(cl => {
          let mut under = names
          for k, p in cl.pats {
            let slots : Array[Val] = []
            slot_values(force, p, vs[k], slots)
            let n = pat_slots(p)
            under = if slots.length() == n {
              under.with_values(slots)
            } else {
              under.with_values([vs[k]]).bind(n - 1)
            }
          }
          cl.map(x => name_implicits(x, under, left))
        }),
      )
    }
    App(_, _, _) => {
      let (h, args) = flatten_app(t)
      // what the explicit arguments compute, with the names of the program
      let nothing = Names::{ env: [], named: [], done: [], muts: [], stage: 0, }.bind(
        names.lvl(),
      )
      let written = if args.iter().any(a => a.1 == Impl && has_call(a.0)) {
        args
        .filter(a => a.1 == Expl && has_call(a.0))
        .map(a => quote(names.lvl(), eval(nothing.env, a.0)))
      } else {
        []
      }
      apps(
        go(h),
        args.mapi((k, a) => {
          let x = match (h, k) {
            (Global("%quote"), 2) =>
              name_implicits(a.0, names.at_stage(1), left)
            (Global("%splice"), 1) =>
              name_implicits(a.0, names.at_stage(-1), left)
            // (the match itself, as the kernel checks it)
            (Global("%match"), 0) => go(a.0)
            _ =>
              if a.1 != Impl {
                go(a.0)
              } else if !has_call(a.0) || (h is Global(n) && is_case(n)) {
                // (nor are the indices of an eliminator computed)
                a.0
              } else {
                let x = names.name(a.0, written)
                if tm_acts(x, names.env) ||
                  (
                    !takes_type(h, k) &&
                    repeats(
                      x,
                      [
                        ..written,
                        ..names.done.map(w => {
                          shift_tm(w.1, names.lvl() - w.0, 0)
                        }),
                      ],
                    )
                  ) {
                  left.push(x)
                }
                x
              }
          }
          (x, a.1)
        }),
      )
    }
    Pi(_, _, _, _, _) | Raises(_, _) => t
    _ =>
      tm_map_d(t, names.lvl(), (x, l) => {
        name_implicits(x, names.bind(l - names.lvl()), left)
      })
  }
}

///|
/// Does computing `t` call a function?
fn has_call(t : Tm) -> Bool {
  tm_has(t, types=false, x => {
    match x {
      Match(_, _) => Some(true)
      App(_, _, _) =>
        match flatten_app(x).0 {
          Global(n) if is_type_former(n) || is_impl(n) || con_info(n) is Some(_) =>
            None
          _ => Some(true)
        }
      _ => None
    }
  })
}

///|
/// Is the parameter `k` of the function `h` a type? Types are not computed.
fn takes_type(h : Tm, k : Int32) -> Bool {
  h is Global(n) &&
  globals.get(n) is Some(g) &&
  tm_result(g.ty, k) is Some(Pi(_, _, _, U(_) | PropU, _))
}

///|
/// Does `t` have a call of a function that is not known (a parameter; in safe
/// mode, also a field of a record or a method of an instance that is given)
/// that is also in one of `done`, what the program computes?
fn repeats(t : Tm, done : Array[Tm]) -> Bool {
  letrec go = (x : Tm, d : Int32) => {
    match x {
      Lam(_, _, _, _) => return false
      App(_, _, Expl) => {
        let (h, args) = flatten_app(x)
        let unknown = match h {
          Global(n) if is_type_former(n) => return false
          Global(n) =>
            if !checks.val.purity {
              false
            } else if args.iter().any(a => a.1 == Inst) {
              args.iter().any(a => a.1 == Inst && var_exists(a.0, 0, _ => true))
            } else {
              con_info(n) is None && args.length() > global_arity(n)
            }
          Var(_) | Match(_, _) => true
          _ => false
        }
        if unknown && done.iter().any(w => is_written(x, w, d)) {
          return true
        }
      }
      _ => ()
    }
    tm_any(x, d, types=false, go)
  }
  go(t, 0)
}

///|
/// Does computing `t` read what a program can change (or make an array)?
fn tm_reads(t : Tm) -> Bool {
  tm_has(t, types=false, x => {
    match x {
      Lam(_, _, _, _) => Some(false)
      Global(n) if reads_state(n) ||
        globals.get(n)
        is Some({ kind: GPrim("%array_new" | "%array_make", _), .. }) =>
        Some(true)
      ArrayLit(_) => Some(true)
      _ => None
    }
  })
}

///|
/// Does computing `t`, under the variables with the values `env`, do something
/// that can be seen later (`acts`), or perform the operation of an effect?
fn tm_acts(t : Tm, env : Env) -> Bool {
  letrec go = (t : Tm, d : Int32) => {
    match t {
      Lam(_, _, _, _) => false
      App(_, _, _) => {
        let (h, args) = flatten_app(t)
        let own = match h {
          Global(n) => {
            // (a table of methods calls none of them)
            if is_type_former(n) || is_impl(n) {
              return false
            }
            args.length() >= global_arity(n) &&
            (
              reaches_prim(n, acting_globals, acts) ||
              args.iter().any(a => a.1 == Inst && methods_act(a.0)) ||
              (
                con_info(n) is None &&
                args.iter().any(a => a.1 == Expl && function_acts(a.0, d))
              ) ||
              calls_effect(globals.get(n).map(g => g.vty), args, a => {
                let env = env.copy()
                for k in env.length()..<d {
                  env.push(v_var(k))
                }
                eval(env, a)
              })
            )
          }
          _ => false
        }
        own || go(h, d) || args.iter().any(a => go(a.0, d))
      }
      _ => tm_any(t, d, types=false, go)
    }
  }
  // may a call of the function `t` (or of one in the record `t`) do something?
  and function_acts = (t : Tm, d : Int32) => {
    match t {
      Lam(_, _, _, b) => go(b, d + 1) || function_acts(b, d + 1)
      Global(_) | App(_, _, _) => {
        let (h, args) = flatten_app(t)
        guard h is Global(n) && !is_type_former(n) else { return false }
        if con_info(n) is Some(_) {
          args.iter().any(a => a.1 == Expl && function_acts(a.0, d))
        } else {
          args.length() < global_arity(n) &&
          reaches_prim(n, acting_globals, acts)
        }
      }
      _ => false
    }
  }
  go(t, env.length())
}

///|
/// Does the instance `t` have a method that does something? (Which ones a
/// function calls is not known.)
fn methods_act(t : Tm) -> Bool {
  let used : Map[String, Bool] = Map([])
  collect_globals(t, used)
  used.keys().any(n => is_impl(n) && reaches_prim(n, acting_globals, acts))
}

///|
/// Name the calls in the implicit arguments of the package. (`lenient`: errors
/// are not reported.)
fn name_all_implicits(lenient : Bool) -> Unit raise ElabError {
  let top : Names = { env: [], named: [], done: [], muts: [], stage: 0, }
  let named = (b : Tm) => {
    if tm_has(b, types=false, x => {
        if x is App(_, a, Impl) && has_call(a) {
          Some(true)
        } else {
          None
        }
      }) {
      let b2 = name_implicits(b, top, [])
      if tm_eq(b, b2) {
        None
      } else {
        Some(b2)
      }
    } else {
      None
    }
  }
  for n in globals.keys().collect() {
    guard globals[n] is ({ kind: GFunc(Some(b), imperative, arity), .. } as g) &&
      is_user_def(n) &&
      !is_proof_global(n) &&
      !is_type_former(n) else {
      continue
    }
    if named(b) is Some(b) {
      set_global(n, { ..g, kind: GFunc(Some(b), imperative, arity), })
    }
    // (what the kernel checks)
    if raw_bodies.get(n) is Some(b) && named(b) is Some(b) {
      raw_bodies.set(n, b)
    }
    if lenient {
      continue
    }
    // (proofs do not run)
    let left : Array[Tm] = []
    if globals[n].kind is GFunc(Some(b), _, _) {
      ignore(name_implicits(without_proofs(b), top, left))
    }
    if left is [a, ..] {
      raise ElabError(
        def_pos(n),
        "in " +
        show_def(n) +
        ": an implicit argument is " +
        show_tm([], a) +
        ", whose effects would happen again\nhint: give the value a name with `let` before",
      )
    }
  }
}

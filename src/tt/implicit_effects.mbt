///|
/// Implicit arguments with effects. In `let a = say(1); get(V(a))`, where
/// `get[x : Int](p : V(x))`, unification finds the value of `a`: `x` is
/// `say(1)`, and a program that computes `x` would say it twice (or get
/// another value, if `say` counts). So such an argument is given the name
/// that the program has for the value. If it has none, as in
/// `get(V(say(1)))`, it is an error: what is written once happens once.

///|
/// A variable whose value is a call with effects: its level and its value, a
/// term over the variables before it.
priv struct ActingLocal {
  lvl : Int32
  value : Tm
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
/// `t`, under the variables with the values `env`, whose implicit arguments
/// have names for the calls with effects among `locals`. `left`: those that
/// have none.
fn name_implicits(
  t : Tm,
  env : Env,
  locals : Array[ActingLocal],
  left : Array[Tm],
) -> Tm {
  let lvl = env.length()
  let under = (x : Tm, l : Int32) => {
    let env2 = env.copy()
    for k in lvl..<l {
      env2.push(v_var(k))
    }
    name_implicits(x, env2, locals, left)
  }
  // `x` under the variables with the values `vs`, terms of this context
  let with_values = (x : Tm, vs : Array[Tm?]) => {
    let env2 = env.copy()
    let locals = locals.copy()
    for k, v in vs {
      match v {
        Some(v) if tm_acts(v, env) => {
          let v = eval(env, v)
          locals.push({ lvl: lvl + k, value: quote(lvl + k, v), })
          env2.push(v)
        }
        _ => env2.push(v_var(lvl + k))
      }
    }
    name_implicits(x, env2, locals, left)
  }
  match t {
    Let(x, ty, v, b) =>
      Let(
        x,
        ty,
        name_implicits(v, env, locals, left),
        with_values(b, [Some(v)]),
      )
    Match(ss, cls) =>
      Match(
        ss.map(s => name_implicits(s, env, locals, left)),
        cls.map(cl => {
          let vs : Array[Tm?] = []
          for k, p in cl.pats {
            vs.push(ss.get(k))
            for _ in 1..<pat_slots(p) {
              vs.push(None)
            }
          }
          cl.map(x => with_values(x, vs))
        }),
      )
    App(f, a, i) => {
      let f = name_implicits(f, env, locals, left)
      if i != Impl || !tm_acts(a, env) {
        return App(f, name_implicits(a, env, locals, left), i)
      }
      let a = name_calls(quote(lvl, eval(env, a)), lvl, lvl, locals)
      if tm_acts(a, env) {
        left.push(a)
      }
      App(f, a, i)
    }
    Pi(_, _, _, _, _) | Raises(_, _) => t
    _ => tm_map_d(t, lvl, under)
  }
}

///|
/// `t`, with the variables of `locals` for their values. It is under `d`
/// variables, `d - lvl` of them its own.
fn name_calls(
  t : Tm,
  lvl : Int32,
  d : Int32,
  locals : Array[ActingLocal],
) -> Tm {
  let same = locals.filter(x => {
    x.lvl < lvl && tm_eq(t, shift_tm(x.value, d - x.lvl, 0))
  })
  match same {
    [x] => Var(d - 1 - x.lvl)
    // (which one it was is not known)
    [_, _, ..] => t
    [] => tm_map_d(t, d, (x, d) => name_calls(x, lvl, d, locals))
  }
}

///|
/// Does `t` have implicit arguments that call functions?
fn has_values(t : Tm) -> Bool {
  tm_has(t, types=false, x => {
    guard x is App(_, a, Impl) else { return None }
    if tm_has(a, types=false, y => {
        match y {
          App(_, _, _) if flatten_app(y).0 is Global(n) =>
            if is_type_former(n) || is_impl(n) {
              Some(false)
            } else if con_info(n) is None {
              Some(true)
            } else {
              None
            }
          _ => None
        }
      }) {
      Some(true)
    } else {
      None
    }
  })
}

///|
/// Name the implicit arguments of the package that have effects.
fn name_all_implicits() -> Unit raise ElabError {
  let named : Array[(String, Tm)] = []
  for n, g in globals {
    guard g.kind is GFunc(Some(b), _, _) &&
      is_user_def(n) &&
      !is_proof_global(n) &&
      !is_type_former(n) &&
      has_values(b) else {
      continue
    }
    let left : Array[Tm] = []
    let b0 = without_proofs(b)
    let b = name_implicits(b0, [], [], left)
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
    if !tm_eq(b, b0) {
      named.push((n, b))
    }
  }
  for x in named {
    let (n, b) = x
    if globals.get(n) is Some({ kind: GFunc(_, imperative, arity), .. } as g) {
      set_global(n, { ..g, kind: GFunc(Some(b), imperative, arity), })
    }
  }
}

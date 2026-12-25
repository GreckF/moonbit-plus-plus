///|
/// Termination (doc/mbtpp/safe.md): the size-change principle (Lee, Jones
/// and Ben-Amram) with the structural order. A call `g(e1, .., em)` in the
/// body of `f(x1, .., xn)` gives a matrix: is `ej` a part of `xi` (`<`), or
/// `xi` itself (`=`)? The calls of a group of functions that call each
/// other terminate when every composition of calls that repeats makes some
/// argument smaller each time.
///
/// The bodies are those of the elaborator (`raw_bodies`). A method of an impl
/// is a function of its own, `impl$Tr$T#m`: the calls `Tr::m[T, impl$Tr$T](..)`
/// are calls of it.

///|
/// How an argument relates to a parameter of the caller: 0 (nothing known),
/// 1 (the same), 2 (a part of it).
priv struct CallSite {
  callee : String
  /// For each parameter of the callee, its relation to each parameter of the
  /// caller.
  mat : Array[Array[Int32]]
  /// How it is written, for the errors.
  show : String
}

///|
/// A part of a parameter: which one, and whether it is smaller.
priv struct Part {
  param : Int32
  smaller : Bool
  /// A function whose results are parts too.
  fun : Bool
  /// Its type (see termination_types.mbt).
  ty : Val?
  /// The datatypes whose values in it are parts, also if they are proofs
  /// (see termination_proofs.mbt).
  follow : Map[String, Bool]
}

///|
/// What is known about a variable.
priv struct SlotInfo {
  part : Part?
  /// Its type, also if it is not a part.
  ty : Val?
  /// The constructor pattern it is the slot of, and the slots of its explicit
  /// arguments.
  con : (String, Array[Int32])?
  /// The last slot of the pattern.
  last : Int32
}

///|
fn slot_info(part : Part?, ty~ : Val? = None) -> SlotInfo {
  let ty = match part {
    Some({ ty: Some(_) as t, .. }) => t
    _ => ty
  }
  { part, ty, con: None, last: -1, }
}

///|
/// The calls in the body of each function.
let call_sites : Map[String, Array[CallSite]] = @percheck.names()

///|
/// The functions (of the Prelude) whose termination is not checked by the
/// structural order.
let not_structural : Map[String, Bool] = @percheck.names()

///|
/// The functions already checked.
let total_fns : Map[String, Bool] = @percheck.names()

///|
priv struct CallWalk {
  nparams : Int32
  out : Array[CallSite]
  /// The number of unknown values made.
  fresh : Ref[Int32]
  /// What `reach` found.
  reached : Map[String, Map[String, Bool]]
  /// The parameters of datatypes that their definitions do not change.
  fixed : Map[String, Array[Bool]]
}

///|
/// Could the values of the type `v` (under `lvl` variables) hold types?
/// `seen`: the datatypes looked at.
fn may_hold_prop(v : Val, lvl : Int32, seen : Array[String]) -> Bool {
  match force(v) {
    VU(_) | VProp => true
    VPi(_, _, _, a, cl) =>
      may_hold_prop(a, lvl, seen) ||
      may_hold_prop(inst(cl, v_var(lvl)), lvl + 1, seen)
    VRaises(a, _) => may_hold_prop(a, lvl, seen)
    // a parameter: it is fixed before the proposition
    VRigid(_, _) => false
    VData(d, sp) => {
      if sp.iter().any(a => may_hold_prop(a.0, lvl, seen)) {
        return true
      }
      if seen.contains(d) {
        return false
      }
      seen.push(d)
      guard data_info(d) is Some(di) else { return true }
      di.cons
      .iter()
      .any(c => {
        guard globals.get(c) is Some(g) else { return true }
        // (the parameters are looked at above)
        let mut ty = g.vty
        for i in 0..<di.nparams {
          guard force(ty) is VPi(_, _, _, _, cl) else { return true }
          ty = inst(cl, v_var(i))
        }
        may_hold_prop(ty, di.nparams, seen)
      })
    }
    VCon(_, sp) => sp.iter().any(a => may_hold_prop(a.0, lvl, seen))
    VLit(_) => false
    _ => true
  }
}

///|
/// Is the field `k` of the constructor `c` a function whose results are parts
/// of the value, `(x : A) -> T` where `T` is a datatype or a parameter? Not
/// when `T` depends on `x` other than in its indices: with an impredicative
/// `Prop`, `(A : Prop) -> (A) -> A` in a proposition gives back the
/// proposition itself. (A field of the datatype itself, `(y : A) -> D[y]`, is
/// always a part; and numbers, say, do not give a proposition back.) Nor, in a proposition, when `A` depends on a
/// proposition that the constructor takes: in `Mk(A : Prop, f : (A) -> Q)`,
/// `A` may be `Q`, and `f` the identity.
fn fun_field(c : String, k : Int32) -> Bool {
  guard (globals.get(c), con_info(c)) is (Some(g), Some(ci)) else {
    return false
  }
  let mut ty = g.vty
  let large : Array[Int32] = []
  let in_prop = data_info(ci.data) is Some({ is_prop: true, .. })
  for i in 0..<(ci.nparams + k) {
    guard force(ty) is VPi(_, _, _, a, cl) else { return false }
    if in_prop && i >= ci.nparams && may_hold_prop(a, i, []) {
      large.push(i)
    }
    ty = inst(cl, v_var(i))
  }
  guard force(ty) is VPi(_, _, _, a, _) else { return false }
  let base = ci.nparams + k
  let mut lvl = base
  let mut t = force(a)
  // the arguments that are plain data: of a closed type without propositions
  let plain : Array[Int32] = []
  while true {
    // (a path is a function of the interval)
    if t is VData("%PathP", [(line, _), ..]) {
      plain.push(lvl)
      t = force(ap(line, v_var(lvl)))
      lvl = lvl + 1
      continue
    }
    guard t is VPi(_, _, _, a, cl) else { break }
    if large.iter().any(l => occurs(lvl, l, a)) {
      return false
    }
    if !may_hold_prop(a, lvl, []) && !var_exists(quote(lvl, a), 0, _ => true) {
      plain.push(lvl)
    }
    t = force(inst(cl, v_var(lvl)))
    lvl = lvl + 1
  }
  if t is VRaises(r, _) {
    t = force(r)
  }
  let local_free = (v : Val) => {
    let q = quote(lvl, v)
    let mut ok = true
    for l = base; l < lvl; l = l + 1 {
      if !plain.contains(l) && tm_occurs(q, lvl - 1 - l) {
        ok = false
      }
    }
    ok
  }
  match t {
    VData(d, sp) => {
      let np = match data_info(d) {
        Some(di) => di.nparams
        None => sp.length()
      }
      lvl > base &&
      (d == ci.data || sp.iter().take(np).all(x => local_free(x.0)))
    }
    VRigid(l, sp) =>
      lvl > base && l < base && sp.iter().all(x => local_free(x.0))
    _ => false
  }
}

///|
/// What part of a parameter `t` is.
fn CallWalk::part(self : CallWalk, env : Array[SlotInfo], t : Tm) -> Part? {
  match t {
    Var(ix) => {
      let l = env.length() - 1 - ix
      if l >= 0 {
        env[l].part
      } else {
        None
      }
    }
    App(_, _, _) => {
      let (h, args) = flatten_app(t)
      match h {
        Global("%levels" | "%mcall" | "%mbody") if args.length() == 2 =>
          self.part(env, args[1].0)
        Global("%levels") if args.length() > 2 =>
          self.part(env, apps(args[1].0, args[2:].to_owned()))
        // a constructor applied to parts of the arguments of the same one
        Global(c) if con_info(c) is Some(_) => {
          let mut best : Part? = None
          for l = 0; l < env.length(); l = l + 1 {
            if env[l].part is Some(p) &&
              !p.fun &&
              self.not_above(env, t, l) is Some(strict) {
              let p = { ..p, smaller: p.smaller || strict, }
              if best is None || p.smaller {
                best = Some(p)
              }
            }
          }
          best
        }
        // a point of a path that is a part
        Global("%papp") if args.length() >= 5 =>
          self.result(self.part(env, args[3].0), args[4:].to_owned())
        // a field of a struct
        Global(f) => {
          let (d, k) = match struct_field(f) {
            Some(x) => x
            None => return None
          }
          let np = data_info(d).map(di => di.nparams).unwrap_or(0)
          if args.length() <= np {
            return None
          }
          match self.part(env, args[np].0) {
            Some(p) => {
              let fun = fun_field(d + "::mk", k)
              let ty = self.field_type(p.ty, d + "::mk", k)
              guard self.inside(p, d, ty) is Some(p) else { return None }
              if args.length() == np + 1 {
                self.typed({ ..p, smaller: true, fun, }, ty)
              } else if fun {
                let mut ty = ty
                for _ in 0..<(args.length() - np - 1) {
                  ty = self.result_type(ty)
                }
                self.typed({ ..p, smaller: true, fun: false, }, ty)
              } else {
                None
              }
            }
            None => None
          }
        }
        // the result of a function that is a part
        Var(_) | App(_, _, _) => self.result(self.part(env, h), args)
        _ => None
      }
    }
    Let(_, _, v, b) => self.part(push1(env, slot_info(self.part(env, v))), b)
    _ => None
  }
}

///|
/// The part `p`, a function, applied to `args`.
fn CallWalk::result(
  self : CallWalk,
  p : Part?,
  args : Array[(Tm, Icit)],
) -> Part? {
  guard p is Some(p) && p.fun && p.smaller else { return None }
  let mut ty = p.ty
  for _ in args {
    ty = self.result_type(ty)
  }
  // (a path of paths is still to be applied)
  let fun = ty is Some(t) && force(t) is VData("%PathP", _)
  self.typed({ ..p, fun, }, ty)
}

///|
/// Is `t` at most as large as the value of the slot `l`? `Some(true)`: it is
/// smaller. The size of `C(x, ..)` is one more than the greatest size of its
/// explicit arguments.
fn CallWalk::not_above(
  self : CallWalk,
  env : Array[SlotInfo],
  t : Tm,
  l : Int32,
) -> Bool? {
  match t {
    Var(ix) => {
      let k = env.length() - 1 - ix
      if k == l {
        Some(false)
      } else if k > l &&
        k <= env[l].last &&
        explicit_below(env, k, l) &&
        // (what is in a proof may not be smaller)
        env[k].part is Some(_) &&
        self.says_same(env[k].ty, env[l].ty) {
        Some(true)
      } else {
        None
      }
    }
    _ => {
      guard env[l].con is Some((c, slots)) else { return None }
      let (h, args) = flatten_app(t)
      guard h is Global(c2) && same_con(c2, c) else { return None }
      let args = args.filter(a => a.1 == Expl)
      guard args.length() == slots.length() && !args.is_empty() else {
        return None
      }
      let mut strict = true
      for k = 0; k < args.length(); k = k + 1 {
        match self.not_above(env, args[k].0, slots[k]) {
          Some(true) => ()
          Some(false) => strict = false
          None => return None
        }
      }
      Some(strict)
    }
  }
}

///|
/// Is the slot `k` in the pattern of the slot `l`, through explicit
/// arguments?
fn explicit_below(env : Array[SlotInfo], k : Int32, l : Int32) -> Bool {
  match env[l].con {
    Some((_, slots)) =>
      slots.iter().any(s => s == k || (s < k && explicit_below(env, k, s)))
    None => false
  }
}

///|
/// The struct and the position of the field that `f` projects.
fn struct_field(f : String) -> (String, Int32)? {
  guard f.rev_find("::") is Some(i) else { return None }
  let d = f.unsafe_substring(start=0, end=i)
  let x = f.unsafe_substring(start=i + 2, end=f.length())
  match data_info(d) {
    Some({ fields: Some(fs), .. }) => fs.search(x).map(k => (d, k))
    _ => None
  }
}

///|
fn data_of(c : String) -> String {
  con_info(c).map(ci => ci.data).unwrap_or("")
}

///|
/// The slots of a pattern for a value that is `p`; `t` is the value when it
/// is known.
fn CallWalk::bind_pat(
  self : CallWalk,
  outer : Array[SlotInfo],
  env : Array[SlotInfo],
  pat : CPat,
  p : Part?,
  t : Tm?,
  ty~ : Val? = None,
) -> Unit {
  let slot = env.length()
  env.push(slot_info(p, ty~))
  let ty = env[slot].ty
  match pat {
    CPCon(c, ps) => {
      let nimpl = con_info(c).map(ci => ci.nimpl).unwrap_or(0)
      let slots : Array[Int32] = []
      // `match C(e1, e2) { C(p1, p2) => .. }`
      let known = match t {
        Some(t) => {
          let (h, args) = flatten_app(t)
          let np = nparams_of(c)
          if h is Global(c2) &&
            same_con(c2, c) &&
            args.length() == np + ps.length() {
            Some(args[np:].to_owned())
          } else {
            None
          }
        }
        None => None
      }
      for k = 0; k < ps.length(); k = k + 1 {
        if k >= nimpl {
          slots.push(env.length())
        }
        let fty = self.field_type(ty, c, k)
        let (q, s) = match (known, p) {
          // (sizes do not count the implicit arguments)
          (None, Some(_)) if k < nimpl => (None, None)
          (Some(args), _) => (self.part(outer, args[k].0), Some(args[k].0))
          (None, Some(p)) =>
            (
              match self.inside(p, data_of(c), fty) {
                Some(p) =>
                  self.typed({ ..p, smaller: true, fun: fun_field(c, k), }, fty)
                None => None
              },
              None,
            )
          (None, None) => (None, None)
        }
        self.bind_pat(outer, env, ps[k], q, s, ty=fty)
      }
      env[slot] = {
        part: p,
        ty,
        con: Some((c, slots)),
        last: env.length() - 1,
      }
    }
    _ => ()
  }
}

///|
/// The patterns of `env` from the slot `from` on may say that variables are
/// equal, as `Refl` does. In a type with path constructors, equal values can
/// have different sizes: if `a` is a part of `x`, a path takes it to `x`
/// itself. So what a path may move is not a part any more: the values of the
/// type of what is equal, and of the types that it is made of. (The size of a
/// list of them can be measured with the least size of what is equal to an
/// element, so the tail of a list is still a part of it.)
fn CallWalk::identify(
  self : CallWalk,
  env : Array[SlotInfo],
  from : Int32,
) -> Unit {
  guard cubical() && !hits.is_empty() else { return }
  for k in from..<env.length() {
    guard env[k].con is Some((c, _)) else { continue }
    let moved = self.moved_by(data_of(c), env[k].ty)
    if moved.is_empty() {
      continue
    }
    for l in 0..<env.length() {
      // (its own fields have the indices that it says)
      if !(l >= k && l <= env[k].last) && self.may_be_in(env[l].ty, moved) {
        env[l] = { ..env[l], part: None, con: None, }
      }
    }
  }
}

///|
/// The datatypes whose values may be moved by a path between the indices of
/// the datatype `d`, in its instance `ty` (if known). With `unknown_data`, any
/// type with path constructors is meant too.
fn CallWalk::moved_by(
  self : CallWalk,
  d : String,
  ty : Val?,
) -> Map[String, Bool] {
  let out : Map[String, Bool] = Map([])
  guard (data_info(d), globals.get(d)) is (Some(di), Some(g)) else {
    return out
  }
  let params = match ty.map(force) {
    Some(VData(e, sp)) if k_base(e) == d => sp
    _ => []
  }
  let mut t = g.vty
  let mut k = 0
  while force(t) is VPi(_, _, _, a, cl) {
    if k >= di.nparams {
      let used = self.all_made_of(a)
      if used.keys().any(e => hits.contains(e) || e == unknown_data) {
        for e in used.keys() {
          out.set(e, true)
        }
      }
    }
    t = inst(
      cl,
      if k < di.nparams && k < params.length() {
        params[k].0
      } else {
        self.unknown()
      },
    )
    k = k + 1
  }
  out
}

///|
/// The datatypes that values of the type `ty` are made of, at any depth.
fn CallWalk::all_made_of(self : CallWalk, ty : Val) -> Map[String, Bool] {
  let used : Map[String, Bool] = Map([])
  self.made_of(ty, used)
  for d in used.keys().to_array() {
    for e in self.reach(d).keys() {
      used.set(e, true)
    }
  }
  used
}

///|
/// Is a value of the type `ty` (`None`: not known) one of the datatypes
/// `moved`, or a function that gives them?
fn CallWalk::may_be_in(
  self : CallWalk,
  ty : Val?,
  moved : Map[String, Bool],
) -> Bool {
  guard ty is Some(ty) else { return true }
  match force(ty) {
    VPi(_, _, _, _, cl) => self.may_be_in(Some(inst(cl, self.unknown())), moved)
    VRaises(a, _) => self.may_be_in(Some(a), moved)
    VData("%PathP", [(line, _), ..]) =>
      self.may_be_in(Some(ap(line, self.unknown())), moved)
    VData(d, _) =>
      moved.contains(k_base(d)) ||
      (
        moved.contains(unknown_data) &&
        self
        .all_made_of(ty)
        .keys()
        .any(e => hits.contains(e) || e == unknown_data)
      )
    VRigid(_, _) => is_unknown_type(ty)
    VU(_) | VProp => false
    _ => true
  }
}

///|
/// The name of the method `m` of the impl `g` as a function.
fn method_node(g : String, m : String) -> String {
  g + "#" + m
}

///|
fn is_impl(g : String) -> Bool {
  g.has_prefix("impl$")
}

///|
/// Record a call of `callee` with `args`.
fn CallWalk::call(
  self : CallWalk,
  env : Array[SlotInfo],
  callee : String,
  args : Array[(Tm, Icit)],
) -> Unit {
  // (the types of the parameters are only looked at if they are needed)
  let mut types : Array[Val?]? = None
  self.out.push({
    callee,
    mat: args.mapi((k, a) => {
      let row = Array::make(self.nparams, 0)
      match self.part(env, a.0) {
        Some(p) => {
          let fits = !typed_parts() ||
            ({
              if types is None {
                types = Some(self.param_types(callee, args.length()))
              }
              match (types.unwrap()[k], p.ty) {
                (Some(want), Some(has)) => self.says_less(want, has)
                _ => false
              }
            })
          if fits {
            row[p.param] = if p.smaller { 2 } else { 1 }
          }
        }
        None => ()
      }
      row
    }),
    show: callee,
  })
}

///|
fn CallWalk::walk(self : CallWalk, env : Array[SlotInfo], t : Tm) -> Unit {
  let under = (n : Int32, b : Tm) => {
    self.walk(env + Array::make(n, slot_info(None)), b)
  }
  match t {
    Global(g) => self.call(env, g, [])
    App(_, _, _) => {
      let (h, args) = flatten_app(t)
      match h {
        Global("%levels") if args.length() > 2 =>
          return self.walk(env, apps(args[1].0, args[2:].to_owned()))
        Global(g) => {
          // a method of a known impl
          if struct_field(g) is Some((tr, _)) &&
            data_info(tr) is Some({ is_trait: true, .. }) &&
            args.length() >= 2 {
            let (d, iargs) = flatten_app(args[1].0)
            if d is Global(i) && is_impl(i) {
              let m = g.unsafe_substring(start=tr.length() + 2, end=g.length())
              let rest = args[2:].to_owned()
              self.call(env, method_node(i, m), iargs + rest)
              self.walk(env, args[0].0)
              for a in iargs + rest {
                self.walk(env, a.0)
              }
              return
            }
          }
          self.call(env, g, args)
        }
        // a function applied at once: its variables are the arguments
        Lam(_, _, _, _) => {
          let mut f = h
          let mut env2 = env
          let mut k = 0
          while f is Lam(_, _, _, b) && k < args.length() {
            env2 = push1(env2, slot_info(self.part(env, args[k].0)))
            f = b
            k = k + 1
          }
          self.walk(env2, f)
        }
        _ => self.walk(env, h)
      }
      for k = 0; k < args.length(); k = k + 1 {
        // (a local function gets all the variables around it, also the
        // function that it is in)
        if h is Global(g) && is_lambda(args[k].0) && ignores_param(g, k) {
          ignored_params.set((base_function(g), k), true)
          continue
        }
        self.walk(env, args[k].0)
      }
    }
    Lam(_, _, _, b) => under(1, b)
    Pi(_, _, _, a, b) => {
      self.walk(env, a)
      under(1, b)
    }
    Let(_, a, v, b) => {
      self.walk(env, a)
      self.walk(env, v)
      self.walk(push1(env, slot_info(self.part(env, v))), b)
    }
    LetMut(_, a, v, b) => {
      self.walk(env, a)
      self.walk(env, v)
      under(1, b)
    }
    Match(ss, cls) => {
      for s in ss {
        self.walk(env, s)
      }
      for cl in cls {
        let env2 = env.copy()
        for k = 0; k < cl.pats.length(); k = k + 1 {
          if k < ss.length() {
            self.bind_pat(
              env,
              env2,
              cl.pats[k],
              self.part(env, ss[k]),
              Some(ss[k]),
            )
          } else {
            self.bind_pat(env, env2, cl.pats[k], None, None)
          }
        }
        self.identify(env2, env.length())
        if cl.cond is Some(c) {
          self.walk(env2, c)
        }
        self.walk(env2, cl.body)
      }
    }
    Try(b, cls) => {
      self.walk(env, b)
      for cl in cls {
        let n = pats_slots(cl.pats)
        if cl.cond is Some(c) {
          under(n, c)
        }
        under(n, cl.body)
      }
    }
    _ =>
      ignore(
        tm_map(t, x => {
          self.walk(env, x)
          x
        }),
      )
  }
}

///|
/// Is `t` a function applied to variables, that gives a lambda (as a local
/// function does, which may have no body yet)?
fn is_lambda(t : Tm) -> Bool {
  let (h, args) = flatten_app(t)
  guard h is Global(f) && args.iter().all(a => a.0 is Var(_)) else {
    return false
  }
  if lifted_fns.get(f) is Some(n) && n == args.length() {
    return true
  }
  guard globals.get(f) is Some({ kind: GFunc(Some(b), _, _), .. }) else {
    return false
  }
  let mut b = b
  for _ in args {
    guard b is Lam(_, _, _, b2) else { return false }
    b = b2
  }
  b is Lam(_, _, _, _)
}

///|
/// The parameters (of a function, at an index) whose arguments the check of
/// the termination skipped: they are not hypotheses, either (`inhabited`).
let ignored_params : Map[(String, Int32), Bool] = @percheck.map()

///|
/// Does the function `g` only pass its parameter `k` to itself, in the same
/// place?
fn ignores_param(g : String, k : Int32) -> Bool {
  if hypotheses.contains((base_function(g), k)) {
    return false
  }
  guard globals.get(g) is Some({ kind: GFunc(Some(b), _, _), .. }) else {
    return false
  }
  let mut b = b
  for _ in 0..<=k {
    guard b is Lam(_, _, _, b2) else { return false }
    b = b2
  }
  letrec uses = (t : Tm, x : Int32) => {
    match t {
      Var(ix) => ix == x
      Assign(ix, v) => ix == x || uses(v, x)
      Pi(_, _, _, a, b) => uses(a, x) || uses(b, x + 1)
      Raises(a, b) => uses(a, x) || uses(b, x)
      Let(_, a, v, b) | LetMut(_, a, v, b) =>
        uses(a, x) || uses(v, x) || uses(b, x + 1)
      App(_, _, _) if flatten_app(t) is (Global(h), args) && h == g => {
        for j = 0; j < args.length(); j = j + 1 {
          if !(j == k && args[j].0 is Var(ix) && ix == x) && uses(args[j].0, x) {
            return true
          }
        }
        false
      }
      InsertedMeta(_, _) => true
      _ => tm_any(t, x, types=false, uses)
    }
  }
  !uses(b, 0)
}

///|
/// The calls in `body`, the definition of `node`, and its number of
/// parameters.
fn calls_of(node : String, body : Tm) -> (Int32, Array[CallSite]) {
  let mut b = body
  let mut n = 0
  while b is Lam(_, _, _, b2) {
    n = n + 1
    b = b2
  }
  let w : CallWalk = {
    nparams: n,
    out: [],
    fresh: Ref(0),
    reached: Map([]),
    fixed: Map([]),
  }
  let types = w.param_types(node, n)
  let env = types.mapi((k, ty) => {
    let follow = match ty {
      Some(ty) => w.followed(ty, None)
      None => Map([])
    }
    let p = { param: k, smaller: false, fun: false, ty: None, follow, }
    slot_info(w.typed(p, ty), ty~)
  })
  w.walk(env, b)
  (env.length(), w.out)
}

///|
/// Record the calls of the function `name`.
fn note_calls(name : String, body : Tm) -> Unit {
  if !is_impl(name) {
    call_sites.set(name, calls_of(name, body).1)
    return
  }
  // an impl: each method, and the impl itself, which has all of them
  let mut b = body
  let lams : Array[(String, Icit, Bool)] = []
  while b is Lam(x, i, g, b2) {
    lams.push((x, i, g))
    b = b2
  }
  let (h, args) = flatten_app(b)
  let own : Array[CallSite] = []
  match h {
    Global(mk) =>
      match con_info(mk).bind(ci => data_info(ci.data)) {
        Some({ fields: Some(fs), .. }) if args.length() == fs.length() + 1 =>
          for k = 0; k < fs.length(); k = k + 1 {
            let node = method_node(name, fs[k])
            call_sites.set(
              node,
              calls_of(node, wrap_lams(lams, args[k + 1].0)).1,
            )
            own.push({ callee: node, mat: [], show: name, })
          }
        _ => own.append(calls_of(name, body).1)
      }
    _ => own.append(calls_of(name, body).1)
  }
  call_sites.set(name, own)
}

///|
/// The composition: `a` is a call of `g` in `f`, `b` a call of `h` in `g`.
fn compose(
  a : Array[Array[Int32]],
  b : Array[Array[Int32]],
) -> Array[Array[Int32]] {
  b.map(row => {
    let n = if a.is_empty() { 0 } else { a[0].length() }
    let out = Array::make(n, 0)
    for j = 0; j < row.length() && j < a.length(); j = j + 1 {
      if row[j] > 0 {
        for i = 0; i < n; i = i + 1 {
          if a[j][i] > 0 {
            let r = if a[j][i] == 2 || row[j] == 2 { 2 } else { 1 }
            if r > out[i] {
              out[i] = r
            }
          }
        }
      }
    }
    out
  })
}

///|
fn mat_key(m : Array[Array[Int32]]) -> String {
  m.map(r => r.map(x => x.to_string()).join("")).join(",")
}

///|
/// Do the functions `group` (which call each other) terminate? If not, a
/// call that may be repeated forever.
fn size_change(group : Array[String]) -> CallSite? {
  // (from, to) -> the matrices known
  let seen : Map[String, Bool] = Map([])
  let all : Array[(String, CallSite)] = []
  let add = (from : String, c : CallSite) => {
    let key = from + ">" + c.callee + ":" + mat_key(c.mat)
    if !seen.contains(key) {
      seen.set(key, true)
      all.push((from, c))
    }
  }
  for f in group {
    for c in call_sites.get(f).unwrap_or([]) {
      if group.contains(c.callee) {
        add(f, c)
      }
    }
  }
  let base = all.copy()
  let mut i = 0
  while i < all.length() {
    let (from, a) = all[i]
    if a.callee == from {
      // a call that repeats: is it idempotent, with no argument smaller?
      let m2 = compose(a.mat, a.mat)
      if mat_key(m2) == mat_key(a.mat) {
        let mut ok = false
        for j = 0; j < a.mat.length(); j = j + 1 {
          if j < a.mat[j].length() && a.mat[j][j] == 2 {
            ok = true
          }
        }
        if !ok {
          return Some(a)
        }
      }
    }
    for b in base {
      if b.0 == a.callee {
        add(from, {
          callee: b.1.callee,
          mat: compose(a.mat, b.1.mat),
          show: a.show,
        })
      }
    }
    if all.length() > 4000 {
      return Some(a)
    }
    i = i + 1
  }
  None
}

///|
/// The functions `node` calls that are defined here (not `#partial` ones,
/// whose definitions nothing depends on).
fn callees(node : String) -> Array[String] {
  let out : Array[String] = []
  for c in call_sites.get(node).unwrap_or([]) {
    if call_sites.contains(c.callee) &&
      !partial_fns.contains(node_owner(c.callee)) &&
      !out.contains(c.callee) {
      out.push(c.callee)
    }
  }
  out
}

///|
/// The function or impl of a node.
fn node_owner(node : String) -> String {
  match node.find("#") {
    Some(i) => node.unsafe_substring(start=0, end=i)
    None => node
  }
}

///|
/// The definition `name` was given a body: does it terminate on its own?
/// (A loop through functions defined later is found by `check_termination`;
/// this one is found first so that the type checker does not compute with
/// it.)
fn check_own_termination(name : String) -> Unit raise ElabError {
  if !checks.val.termination {
    return
  }
  let nodes = [name]
  if is_impl(name) {
    for c in call_sites.get(name).unwrap_or([]) {
      nodes.push(c.callee)
    }
  }
  if !nodes.iter().any(n => callees(n).iter().any(c => nodes.contains(c))) {
    return
  }
  if size_change(nodes) is Some(_) && !partial_fns.contains(name) {
    diverges(nodes)
  }
}

///|
/// The group `nodes` is not structurally recursive: an error, unless it is
/// in the Prelude (which was reviewed), or a derived impl, which is then
/// `#partial`.
fn diverges(nodes : Array[String]) -> Unit raise ElabError {
  let owners : Array[String] = []
  for n in nodes {
    let o = node_owner(n)
    if !owners.contains(o) {
      owners.push(o)
    }
  }
  let users = owners.filter(is_user_def)
  if users.is_empty() {
    for o in owners {
      not_structural.set(o, true)
    }
    return
  }
  if users.iter().all(o => is_impl(o) && impls_by_derive.contains(o)) {
    for o in owners {
      partial_fns.set(o, true)
      unfold_modes.set(o, true)
    }
    reduces_less()
    return
  }
  // in the order of the source
  users.sort_by((a, b) => {
    let (p, q) = (def_pos(a), def_pos(b))
    if p.line == q.line {
      p.col.compare(q.col)
    } else {
      p.line.compare(q.line)
    }
  })
  let names = users.map(show_def)
  let msg = if names.length() == 1 {
    "cannot show that " +
    names[0] +
    " terminates: its recursive calls must be on parts of its arguments"
  } else {
    "cannot show that " +
    names.join(", ") +
    " terminate: when they call each other, it must be on parts of their arguments"
  }
  raise ElabError(
    def_pos(users[0]),
    msg +
    "\nhint: with #partial, it is not computed by the type checker, and it needs a result type that is inhabited" +
    safe_hint("termination"),
  )
}

///|
/// Check that the functions checked so far terminate (those of the last
/// declarations, and what they call).
fn check_termination() -> Unit raise ElabError {
  if !checks.val.termination {
    return
  }
  let roots = call_sites
    .keys()
    .filter(n => !total_fns.contains(n) && !partial_fns.contains(node_owner(n)))
    .to_array()
  let groups = components(roots, v => {
    callees(v).filter(w => !total_fns.contains(w))
  })
  for g in groups {
    if (g.length() > 1 || callees(g[0]).contains(g[0])) &&
      size_change(g) is Some(_) {
      diverges(g)
    }
    for n in g {
      total_fns.set(n, true)
    }
  }
}

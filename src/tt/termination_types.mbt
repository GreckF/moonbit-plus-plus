///|
/// The types of the parts of an argument (doc/mbtpp/safe.md). With
/// univalence, equal types can have values of different sizes: for
/// `enum W { C((False) -> W) }`, `W` is equal to `(False) -> W`, and a path
/// takes `f` to `C(f)`. So in `cubical`, where a value is a part of an
/// argument is not enough: a function of `x : A`, with a proof that `A` is
/// `W`, could be called with the field `f` of `x`, at `A = (False) -> W`,
/// forever.
///
/// Types are compared as the signatures give them, before any `match` says
/// more: what is inside `x : A` is unknown, and has no parts. A part can be
/// passed to a parameter whose type says the same about its structure, or
/// less. (Agda, without the K rule, also only follows the arguments whose
/// types end in data types.)

///|
fn typed_parts() -> Bool {
  cubical() && !xtt()
}

///|
/// An unknown value, different from the variables of the
/// signatures.
fn CallWalk::unknown(self : CallWalk) -> Val {
  self.fresh.val = self.fresh.val + 1
  v_var(1000000000 + self.fresh.val)
}

///|
/// Is `ty` a datatype, or a type of functions to one?
fn ends_in_data(ty : Val, w : CallWalk) -> Bool {
  match force(ty) {
    VData("%PathP", [(line, _), ..]) => ends_in_data(ap(line, w.unknown()), w)
    VData(d, _) => !d.has_prefix("%")
    VPi(_, _, _, _, cl) => ends_in_data(inst(cl, w.unknown()), w)
    VRaises(a, _) => ends_in_data(a, w)
    _ => false
  }
}

///|
/// The type of the argument `k` (after the parameters of the type) of the
/// constructor `c`, for a value of the type `ty`. (If it is not known to be a
/// type of `c`, as `x : A` after a `match` that says what `A` is: for some
/// type of `c`, but in `cubical`.) Where the datatype changes a parameter in
/// its own constructors, that is not known in it: with
/// `Mk((Q : Prop) -> (Q) -> D[Q])` in `D[P]`, `Leaf(x : P)` in `Mk(f)` may
/// have `Mk(f)` itself.
fn CallWalk::field_type(
  self : CallWalk,
  ty : Val?,
  c : String,
  k : Int32,
) -> Val? {
  guard con_info(c) is Some(ci) && globals.get(c) is Some(g) else {
    return None
  }
  let sp = match ty.map(force) {
    Some(VData(d, sp)) if k_base(ci.data) == k_base(d) => sp
    _ => if typed_parts() { return None } else { [] }
  }
  let mut t = g.vty
  for i in 0..<(ci.nparams + k) {
    guard force(t) is VPi(_, _, _, _, cl) else { return None }
    t = inst(
      cl,
      if i < ci.nparams &&
        i < sp.length() &&
        self.fixed_params(k_base(ci.data))[i] {
        sp[i].0
      } else {
        self.unknown()
      },
    )
  }
  if force(t) is VPi(_, _, _, a, _) {
    Some(a)
  } else {
    None
  }
}

///|
/// Which parameters of the datatype `d` are the same wherever its definition
/// (with those of the datatypes defined with it) uses it.
fn CallWalk::fixed_params(self : CallWalk, d : String) -> Array[Bool] {
  if self.fixed.get(d) is Some(f) {
    return f
  }
  let group : Map[String, Bool] = Map([(d, true)])
  for e in self.reach(d).keys() {
    if self.reach(e).contains(d) {
      group.set(e, true)
    }
  }
  for e in group.keys() {
    self.fixed.set(
      e,
      Array::make(data_info(e).map(di => di.nparams).unwrap_or(0), true),
    )
  }
  let change = (e : String, i : Int32) => {
    let f = self.fixed[e]
    let was = i < f.length() && f[i]
    if was {
      f[i] = false
    }
    was
  }
  let mut again = true
  // the parameters of `e` are the first variables of `t`, under `lvl` ones
  letrec walk = (e : String, t : Tm, lvl : Int32) => {
    let (h, args) = flatten_app(t)
    match h {
      Global(g) if group.contains(k_base(g)) => {
        let g = k_base(g)
        for i in 0..<self.fixed[g].length() {
          let same = i < args.length() &&
            args[i].0 is Var(ix) &&
            lvl - 1 - ix == i &&
            i < self.fixed[e].length() &&
            self.fixed[e][i]
          if !same && change(g, i) {
            again = true
          }
        }
      }
      // a function that gives a type of the group
      Global(g) if globals.get(g) is Some({ kind: GFunc(Some(b), _, _), .. }) &&
        mentions_through(b, group) =>
        for g in group.keys() {
          for i in 0..<self.fixed[g].length() {
            if change(g, i) {
              again = true
            }
          }
        }
      _ => ()
    }
    if t is App(_, _, _) {
      for a in args {
        walk(e, a.0, lvl)
      }
      if !(h is Global(_)) {
        walk(e, h, lvl)
      }
    } else {
      ignore(
        tm_map_d(t, lvl, (x, lvl) => {
          walk(e, x, lvl)
          x
        }),
      )
    }
  }
  while again {
    again = false
    for e in group.keys() {
      for c in data_info(e).map(di => di.cons).unwrap_or([]) {
        guard globals.get(c) is Some(g) else { continue }
        let mut t = g.ty
        let mut lvl = 0
        while t is Pi(_, _, _, a, b) {
          walk(e, a, lvl)
          t = b
          lvl = lvl + 1
        }
      }
    }
  }
  self.fixed[d]
}

///|
/// Does `t`, or a function that it uses, mention one of `names`?
fn mentions_through(t : Tm, names : Map[String, Bool]) -> Bool {
  let seen : Map[String, Bool] = Map([])
  let todo = [t]
  while todo.pop() is Some(t) {
    let used : Map[String, Bool] = Map([])
    collect_globals(t, used)
    for n in used.keys() {
      if names.contains(k_base(n)) {
        return true
      }
      if !seen.contains(n) {
        seen.set(n, true)
        if globals.get(n) is Some({ kind: GFunc(Some(b), _, _), .. }) {
          todo.push(b)
        }
      }
    }
  }
  false
}

///|
/// The type of the result of a function of the type `ty`.
fn CallWalk::result_type(self : CallWalk, ty : Val?) -> Val? {
  if ty is Some(p) && force(p) is VData("%PathP", [(line, _), ..]) {
    return Some(force(ap(line, self.unknown())))
  }
  guard ty is Some(ty) && force(ty) is VPi(_, _, _, _, cl) else { return None }
  match force(inst(cl, self.unknown())) {
    VRaises(a, _) => Some(a)
    t => Some(t)
  }
}

///|
/// `p`, whose type is `ty`, if that says that it has parts.
fn CallWalk::typed(self : CallWalk, p : Part, ty : Val?) -> Part? {
  if !typed_parts() {
    return Some({ ..p, ty, })
  }
  match ty {
    Some(t) if ends_in_data(t, self) => Some({ ..p, ty, })
    _ => None
  }
}

///|
/// Does the type `p` say nothing about the structure of its values that `t`
/// does not say? (The indices of datatypes say nothing: the types of what
/// a constructor takes do not depend on them.)
fn CallWalk::says_less(self : CallWalk, p : Val, t : Val) -> Bool {
  let all = (ps : Spine, ts : Spine, n : Int32) => {
    ps.length() == ts.length() &&
    ps.iter().zip(ts.iter()).take(n).all(x => self.says_less(x.0.0, x.1.0))
  }
  match (force(p), force(t)) {
    (VData(d, ps), VData(e, ts)) =>
      k_base(d) == k_base(e) &&
      all(
        ps,
        ts,
        match data_info(d) {
          Some(di) => di.nparams
          None => ps.length()
        },
      )
    (VCon(c, ps), VCon(d, ts)) => same_con(c, d) && all(ps, ts, ps.length())
    (VLit(a), VLit(b)) => a == b
    (VPi(_, _, _, _, f), VPi(_, _, _, _, g))
    | (VLam(_, _, _, f), VLam(_, _, _, g)) => {
      let x = self.unknown()
      self.says_less(inst(f, x), inst(g, x))
    }
    (VLam(_, i, _, f), g) => {
      let x = self.unknown()
      self.says_less(inst(f, x), app_val(g, x, i))
    }
    (VRaises(a, _), VRaises(b, _)) => self.says_less(a, b)
    (VData(_, _) | VCon(_, _) | VLit(_) | VPi(_, _, _, _, _), _)
    | (VRaises(_, _) | VArrLit(_), _) => false
    // a variable, or what is not computed, has no known structure
    _ => true
  }
}

///|
/// Do the types say the same about the structure of their values?
fn CallWalk::says_same(self : CallWalk, a : Val?, b : Val?) -> Bool {
  !typed_parts() ||
  (a is Some(a) && b is Some(b) && self.says_less(a, b) && self.says_less(b, a))
}

///|
/// The types of the first `n` parameters of the function `node` (`g`, or
/// `impl$Tr$T#m`), as far as they are known. Its variables are the first
/// ones.
fn CallWalk::param_types(
  self : CallWalk,
  node : String,
  n : Int32,
) -> Array[Val?] {
  let out : Array[Val?] = []
  let owner = node_owner(node)
  guard globals.get(owner) is Some(g) else { return Array::make(n, None) }
  let mut ty = g.vty
  if owner != node {
    // a method: after the parameters of the impl
    let m = node.unsafe_substring(start=owner.length() + 1, end=node.length())
    while force(ty) is VPi(_, _, _, a, cl) {
      ty = inst(cl, v_var(out.length()))
      out.push(Some(a))
    }
    guard force(ty) is (VData(tr, _) as t) &&
      data_info(tr) is Some({ fields: Some(fs), .. }) &&
      fs.search(m) is Some(k) &&
      self.field_type(Some(t), tr + "::mk", k) is Some(mty) else {
      return Array::make(n, None)
    }
    ty = mty
  }
  while out.length() < n {
    match force(ty) {
      VPi(_, _, _, a, cl) => {
        ty = inst(cl, v_var(out.length()))
        out.push(Some(a))
      }
      _ => out.push(None)
    }
  }
  out
}

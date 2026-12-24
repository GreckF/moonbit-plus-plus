///|
/// The parts of proofs (doc/mbtpp/safe.md). A value of a type in `Type` is
/// larger than what it is made of. A proof is not: two proofs are equal, and
/// what a proof is made of can hold the proof itself. With an impredicative
/// `Prop`, for
///
///   enum Box : (Prop) -> Prop { MkB[P : Prop](x : P) : Box(P) }
///   enum Bad : Prop { Mk(f : (P : Prop) -> (P) -> Box(P)) }
///
/// and `b = Mk((_) => (x) => MkB(x))`, the proof in `f(Bad)(b)` is `b`. Only
/// the proofs of a datatype that its own definition uses were there before
/// (as in the least fixed point that the datatype is): the field of the type
/// `T` of a proof, and a field that is a proof, is a part if `T` mentions the
/// datatypes that are followed, as the constructor declares it: not if it is
/// a proof of a variable `P`, whatever `P` is here.

///|
/// Is `ty` the type of propositions, or of families of them?
fn CallWalk::ends_in_prop(self : CallWalk, ty : Val) -> Bool {
  match force(ty) {
    VProp => true
    VPi(_, _, _, a, cl) => self.ends_in_prop(inst(cl, self.unknown(a)))
    _ => false
  }
}

///|
/// Could the values of the type `ty` be proofs, or functions to proofs?
fn CallWalk::is_proof(self : CallWalk, ty : Val) -> Bool {
  match force(ty) {
    VData(d, _) => data_info(d) is Some({ is_prop: true, .. })
    VPi(_, _, _, a, cl) => self.is_proof(inst(cl, self.unknown(a)))
    VRaises(a, _) => self.is_proof(a)
    VRigid(l, _) => self.props.contains(l)
    VGlobal(n, _, ..) => globals.get(n) is Some(g) && self.ends_in_prop(g.vty)
    VMatch(_, _, _, _, ..) | VStuck(_, _, _) | VFlex(_, _) => true
    _ => false
  }
}

///|
/// The datatypes that `ty` has values of: not those of its indices, nor of
/// the parameters of functions.
fn CallWalk::made_of(
  self : CallWalk,
  ty : Val,
  out : Map[String, Bool],
) -> Unit {
  match force(ty) {
    VData(d, sp) => {
      out.set(k_base(d), true)
      let np = data_info(d).map(di => di.nparams).unwrap_or(sp.length())
      for x in sp.iter().take(np) {
        self.made_of(x.0, out)
      }
    }
    VPi(_, _, _, a, cl) => self.made_of(inst(cl, self.unknown(a)), out)
    VLam(_, _, _, cl) => self.made_of(inst(cl, self.unknown(VU(LAny))), out)
    VRaises(a, _) => self.made_of(a, out)
    _ => ()
  }
}

///|
/// The datatypes that the constructors of `d` use, and so on.
fn CallWalk::reach(self : CallWalk, d : String) -> Map[String, Bool] {
  match self.reached.get(d) {
    Some(m) => return m
    None => ()
  }
  let out : Map[String, Bool] = Map([])
  let todo = [d]
  let seen : Map[String, Bool] = Map([])
  while todo.pop() is Some(e) {
    if seen.contains(e) {
      continue
    }
    seen.set(e, true)
    guard data_info(e) is Some(di) else { continue }
    let used : Map[String, Bool] = Map([])
    for c in di.cons {
      guard globals.get(c) is Some(g) else { continue }
      let mut t = g.vty
      while force(t) is VPi(_, _, _, a, cl) {
        self.made_of(a, used)
        t = inst(cl, self.unknown(a))
      }
    }
    for u, _ in used {
      out.set(u, true)
      todo.push(u)
    }
  }
  self.reached.set(d, out)
  out
}

///|
/// The datatypes to follow in a value of the type `ty`, among `within` (all
/// of them if it is `None`): those that `ty` has values of, with those they
/// are defined together with.
fn CallWalk::followed(
  self : CallWalk,
  ty : Val,
  within : Map[String, Bool]?,
) -> Map[String, Bool] {
  let used : Map[String, Bool] = Map([])
  self.made_of(ty, used)
  let out : Map[String, Bool] = Map([])
  for d, _ in used {
    if within is Some(w) && !w.contains(d) {
      continue
    }
    out.set(d, true)
    for e, _ in self.reach(d) {
      if self.reach(e).contains(d) {
        out.set(e, true)
      }
    }
  }
  out
}

///|
/// The field `ty` of a constructor of `d`, in a value that is `p`: `p` with
/// what to follow in it, or `None` if it is not a part.
fn CallWalk::inside(self : CallWalk, p : Part, d : String, ty : Val?) -> Part? {
  guard ty is Some(ty) else { return None }
  let follow = self.followed(ty, Some(p.follow))
  if follow.is_empty() &&
    (self.is_proof(ty) || data_info(d) is Some({ is_prop: true, .. })) {
    return None
  }
  Some({ ..p, follow, })
}

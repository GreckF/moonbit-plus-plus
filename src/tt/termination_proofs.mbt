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
/// Could the values of the type `ty` be proofs, or functions to proofs? A
/// type that is not known may be a proposition, also if it is in `Type`.
fn CallWalk::is_proof(self : CallWalk, ty : Val) -> Bool {
  match force(ty) {
    VData("%PathP", [(line, _), ..]) => self.is_proof(ap(line, self.unknown()))
    VData(d, _) => data_info(d) is Some({ is_prop: true, .. })
    VPi(_, _, _, _, cl) => self.is_proof(inst(cl, self.unknown()))
    VRaises(a, _) => self.is_proof(a)
    VU(_) | VProp | VLit(_) => false
    _ => true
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
    VData("%PathP", [(line, _), ..]) =>
      self.made_of(ap(line, self.unknown()), out)
    VData(d, sp) => {
      out.set(k_base(d), true)
      let np = data_info(d).map(di => di.nparams).unwrap_or(sp.length())
      for x in sp.iter().take(np) {
        self.made_of(x.0, out)
      }
    }
    VPi(_, _, _, _, cl) => self.made_of(inst(cl, self.unknown()), out)
    VLam(_, _, _, cl) => self.made_of(inst(cl, self.unknown()), out)
    VRaises(a, _) => self.made_of(a, out)
    VU(_) | VProp | VLit(_) => ()
    // (a function does not look into the values of its type parameters)
    ty => if is_unknown_type(ty) { out.set(unknown_data, true) }
  }
}

///|
/// Stands for the datatypes of a type that is not known, as in a field
/// `v : El(b)`, where `El(b)` is `Nat` or `Bool`.
/// Constant (never changed).
let unknown_data : String = "%unknown"

///|
/// Is `ty`, which is no datatype, a type that depends on what is not known?
/// Not a type parameter of the function, nor of a datatype (`reach`).
fn is_unknown_type(ty : Val) -> Bool {
  match force(ty) {
    VRigid(l, _) => l > param_level
    _ => true
  }
}

///|
/// The level of the variables for the parameters of a datatype in `reach`:
/// the values of its types are found in its uses.
/// Constant (never changed).
let param_level : Int32 = 999999999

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
      let mut k = 0
      while force(t) is VPi(_, _, _, a, cl) {
        self.made_of(a, used)
        t = inst(
          cl,
          if k < di.nparams {
            v_var(param_level)
          } else {
            self.unknown()
          },
        )
        k = k + 1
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

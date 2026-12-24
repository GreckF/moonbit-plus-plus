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
/// An unknown value of the type `ty`, different from the variables of the
/// signatures.
fn CallWalk::unknown(self : CallWalk, ty : Val) -> Val {
  self.fresh.val = self.fresh.val + 1
  let l = 1000000000 + self.fresh.val
  self.note_prop(l, ty)
  v_var(l)
}

///|
/// The variable `l` has the type `ty`: is it a proposition, or a family of
/// them?
fn CallWalk::note_prop(self : CallWalk, l : Int32, ty : Val) -> Unit {
  let mut t = force(ty)
  while t is VPi(_, _, _, _, cl) {
    self.fresh.val = self.fresh.val + 1
    t = force(inst(cl, v_var(1000000000 + self.fresh.val)))
  }
  if t is VProp {
    self.props.set(l, true)
  }
}

///|
/// Is `ty` a datatype, or a type of functions to one?
fn ends_in_data(ty : Val, w : CallWalk) -> Bool {
  match force(ty) {
    VData(d, _) => !d.has_prefix("%")
    VPi(_, _, _, a, cl) => ends_in_data(inst(cl, w.unknown(a)), w)
    VRaises(a, _) => ends_in_data(a, w)
    _ => false
  }
}

///|
/// The type of the argument `k` (after the parameters of the type) of the
/// constructor `c`, for a value of the type `ty`. (If it is not known to be a
/// type of `c`, as `x : A` after a `match` that says what `A` is: for some
/// type of `c`, but in `cubical`.)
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
    guard force(t) is VPi(_, _, _, a, cl) else { return None }
    t = inst(
      cl,
      if i < ci.nparams && i < sp.length() {
        sp[i].0
      } else {
        self.unknown(a)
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
/// The type of the result of a function of the type `ty`.
fn CallWalk::result_type(self : CallWalk, ty : Val?) -> Val? {
  guard ty is Some(ty) && force(ty) is VPi(_, _, _, a, cl) else { return None }
  match force(inst(cl, self.unknown(a))) {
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
      let x = self.unknown(VU(LAny))
      self.says_less(inst(f, x), inst(g, x))
    }
    (VLam(_, i, _, f), g) => {
      let x = self.unknown(VU(LAny))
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

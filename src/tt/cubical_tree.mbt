///|
/// Compilation of a match to a case tree where the special datatypes of
/// cubical type theory are split with the eliminators of cubical_match.mbt.
/// It follows `cover` (elab_match.mbt), and is where matching is restricted:
///
/// - without the K rule: the indices of the type of what is matched must be
///   distinct variables, not mentioned by its parameters, under
///   constructors. Matching `p : Id(x, x)` would need `x = x` to have only
///   one proof. (With `#extension(set-level-cubical)` it is so.)
/// - the branch of a path constructor must agree with the function on the
///   boundary of the constructor.

///|
/// A node of the tree. `cxt` has all variables: those of the match and the
/// arguments of the constructors matched so far, refined. The term being
/// built has other binders (an eliminator binds the indices again):
/// `place[l]` is the binder for the variable `l` of `cxt`, or -1 for a
/// variable that stands for its definition; `binders` are the variables of
/// `cxt` the binders are for.
priv struct Node {
  cxt : Cxt
  place : Array[Int32]
  binders : Array[Int32]
}

///|
fn root_node(cxt : Cxt) -> Node {
  let ls = Array::makei(cxt.lvl, l => l)
  { cxt, place: ls, binders: ls.copy(), }
}

///|
/// The term for the variable `l`.
fn Node::at(self : Node, l : Int32) -> Tm {
  if self.place[l] >= 0 {
    Var(self.binders.length() - 1 - self.place[l])
  } else {
    self.term(self.cxt.quote(self.cxt.env[l]))
  }
}

///|
/// The term for `t`, a term in `cxt`.
fn Node::term(self : Node, t : Tm) -> Tm {
  let n = self.cxt.lvl
  tm_subst(t, 0, (ix, k) => tm_shift_all(self.at(n - 1 - ix), k))
}

///|
fn Node::value(self : Node, v : Val) -> Tm {
  self.term(self.cxt.quote(v))
}

///|
/// The same node in the context `cxt`, with new variables bound by the new
/// binders `ls`.
fn Node::bind(self : Node, cxt : Cxt, ls : Array[Int32]) -> Node {
  let place = self.place.copy()
  while place.length() < cxt.lvl {
    place.push(-1)
  }
  let binders = self.binders.copy()
  for l in ls {
    place[l] = binders.length()
    binders.push(l)
  }
  { cxt, place, binders, }
}

///|
/// The values of the binders in `cxt`.
fn Node::env_in(self : Node, cxt : Cxt) -> Env {
  self.binders.map(l => cxt.env[l])
}

///|
fn pat_has_special(p : CPat) -> Bool {
  match p {
    CPCon(c, ps) =>
      (con_info(c) is Some(ci) && is_special_data(ci.data)) ||
      ps.iter().any(pat_has_special)
    _ => false
  }
}

///|
fn pat_has_path(p : CPat) -> Bool {
  match p {
    CPCon(c, ps) =>
      (con_info(c) is Some(ci) && is_hit(ci.data)) ||
      ps.iter().any(pat_has_path)
    _ => false
  }
}

///|
/// Checks to do once the current declaration is complete (the boundaries of
/// path constructors: they may mention the function being defined).
let later_checks : Array[() -> Unit raise ElabError] = @percheck.array()

///|
fn run_later_checks() -> Unit raise ElabError {
  while later_checks.length() > 0 {
    let todo = later_checks.copy()
    later_checks.clear()
    for f in todo {
      f()
    }
  }
}

///|
/// The boundary of a path constructor that a part of the tree is under:
/// there it has to agree with the match itself. This is checked at the
/// leaves, where all the arguments are known that the clauses look at.
priv struct Boundary {
  /// Where the match on `con` (the constructor applied to its arguments) is.
  node : Node
  con : Val
  faces : Array[(Tm, Tm)]
  /// The match, once it is complete.
  whole : Ref[Tm]
}

///|
/// Check the boundaries at a leaf, once the declaration is complete.
fn check_leaf(node : Node, body : Tm, bs : Array[Boundary]) -> Unit {
  let c = node.cxt.at(node.cxt.pos)
  for b in bs {
    later_checks.push(() => {
      let con = node.cxt.quote(node.cxt.subst(b.con))
      let env = match b.con {
        VCon(_, sp) => sp.map(a => node.cxt.subst(a.0))
        _ => []
      }
      for f in b.faces {
        let face = eval(env, f.0)
        on_faces(node.cxt, face, c3 => {
          let actual = eval(node.env_in(c3), body)
          let wanted = eval(b.node.env_in(c3), b.whole.val)
          if !c3.try_unify(wanted, actual) {
            c.fail(
              "the case of " +
              show_tm(node.cxt.names, con) +
              " does not agree with its boundary when " +
              show_face(node.cxt, face) +
              ":\n  expected: " +
              c3.show(wanted) +
              "\n  actual:   " +
              c3.show(actual),
            )
          }
        })
      }
    })
  }
}

///|
/// The term of a match whose clauses were elaborated in a context with
/// `base` variables: `problem` are the scrutinees and `goal` the type of the
/// result, in `cxt`, which has a variable for each scrutinee that is not
/// one, `scrs`, after those of the clauses. (The indices of the type of what
/// is matched are implicit in `scrs`: they are not computed.)
fn match_term(
  cxt : Cxt,
  base : Int32,
  problem : Array[Val],
  scrs : Array[(Tm, Icit)],
  clauses : Array[Clause],
  goal : Val,
  plain : Tm,
) -> Tm raise ElabError {
  let pats = clauses.map(cl => cl.pats)
  // a match without clauses eliminates an impossible value
  let empty = clauses.is_empty() &&
    problem
    .iter()
    .any(v => {
      match force(v) {
        VRigid(l, []) if l < cxt.lvl =>
          force(cxt.subst(cxt.types[l])) is VData(d, _) && is_special_data(d)
        _ => false
      }
    })
  if !cubical() ||
    !(empty || pats.iter().any(ps => ps.iter().any(pat_has_special))) {
    return plain
  }
  let tree = split_tree(root_node(cxt), base, problem, clauses, goal, [], 0)
  // what runs or raises stays a match, which only computes on constructors
  if clauses_may_raise(clauses, cxt.env[0:base].to_owned(), 0) ||
    clauses
    .iter()
    .any(cl => {
      contains_imperative(cl.body) ||
      (cl.cond is Some(g) && contains_imperative(g))
    }) {
    if pats.iter().any(ps => ps.iter().any(pat_has_path)) {
      cxt.fail(
        "a match on a type with path constructors must be pure: without errors, effects or mutable variables",
      )
    }
    return plain
  }
  let names = cxt.names[base:].to_owned()
  let computed = Array::makei(names.length(), k => k).filter(k => {
    scrs[k].1 == Expl
  })
  let n = names.length()
  let m = computed.length()
  let mut t = if m == n {
    tree
  } else {
    tm_subst(tree, 0, (ix, d) => {
      if ix >= n {
        return Var(ix - n + m + d)
      }
      match computed.search(n - 1 - ix) {
        Some(p) => Var(m - 1 - p + d)
        None => tm_shift_all(scrs[n - 1 - ix].0, m + d)
      }
    })
  }
  for k = m - 1; k >= 0; k = k - 1 {
    t = Lam(names[computed[k]], Expl, true, t)
  }
  apps(t, computed.map(k => scrs[k]))
}

///|
priv enum Split {
  SYes
  SNo
  /// Blocked on a variable.
  SVar(Int32)
  /// Blocked on whether a variable is a literal.
  SLit(Int32, Lit)
  SUnknown
}

///|
fn split_pat(cxt : Cxt, p : CPat, v : Val) -> Split {
  let w = force(cxt.subst(v))
  match p {
    CPVar(_) | CPWild => SYes
    CPCon(c, ps) =>
      match w {
        VCon(c2, sp) => {
          if !same_con(c2, c) {
            return SNo
          }
          let np = nparams_of(c)
          let mut r = SYes
          for k = 0; k < ps.length() && np + k < sp.length(); k = k + 1 {
            match split_pat(cxt, ps[k], sp[np + k].0) {
              SNo => return SNo
              SYes => ()
              s => if r is SYes { r = s }
            }
          }
          r
        }
        VRigid(l, []) if cxt.bound[l] => SVar(l)
        _ => SUnknown
      }
    CPLit(l) =>
      match (w, l) {
        (VLit(l2), _) => if l == l2 { SYes } else { SNo }
        (_, LUnit) => SYes
        (VRigid(x, []), LBool(_)) if cxt.bound[x] => SVar(x)
        (VRigid(x, []), _) if cxt.bound[x] => SLit(x, l)
        _ => SUnknown
      }
  }
}

///|
/// The pattern `p` for the value `v`, where the variable `l` is known to match
/// the literal `lit`.
fn without_lit(cxt : Cxt, p : CPat, v : Val, l : Int32, lit : Lit) -> CPat {
  match (p, force(cxt.subst(v))) {
    (CPLit(l2), VRigid(x, [])) if x == l && l2 == lit => CPWild
    (CPCon(c, ps), VCon(_, sp)) => {
      let np = nparams_of(c)
      CPCon(
        c,
        ps.mapi((k, p) => {
          if np + k < sp.length() {
            without_lit(cxt, p, sp[np + k].0, l, lit)
          } else {
            p
          }
        }),
      )
    }
    _ => p
  }
}

///|
/// The values of the slots of a pattern that matches `v`, as far as they are
/// known. `whnf`: computes the head of a value.
fn slot_values(
  whnf : (Val) -> Val,
  p : CPat,
  v : Val,
  out : Array[Val],
) -> Unit {
  out.push(v)
  match (p, whnf(v)) {
    (CPCon(c, ps), VCon(c2, sp)) if c == c2 => {
      let np = nparams_of(c)
      for k = 0; k < ps.length(); k = k + 1 {
        slot_values(whnf, ps[k], sp[np + k].0, out)
      }
    }
    _ => ()
  }
}

///|
fn split_tree(
  node : Node,
  base : Int32,
  problem : Array[Val],
  clauses : Array[Clause],
  goal : Val,
  bs : Array[Boundary],
  depth : Int32,
) -> Tm raise ElabError {
  let cxt = node.cxt
  if depth > 64 {
    cxt.fail("this match is too deep")
  }
  // (where the clauses do not split, the result is checked as a whole)
  let rest = (n : Node, cls : Array[Clause]) => {
    split_tree(n, base, problem, cls, goal, [], depth + 1)
  }
  let leaf_of = (t : Tm) => {
    check_leaf(node, t, bs)
    t
  }
  for j = 0; j < clauses.length(); j = j + 1 {
    let cl = clauses[j]
    let mut r = SYes
    for k = 0; k < problem.length(); k = k + 1 {
      match split_pat(cxt, cl.pats[k], problem[k]) {
        SNo => {
          r = SNo
          break
        }
        SYes => ()
        s => if r is SYes { r = s }
      }
    }
    let after = clauses[j + 1:].to_owned()
    match r {
      SNo => continue
      SYes => {
        let slots : Array[Val] = []
        for k = 0; k < problem.length(); k = k + 1 {
          slot_values(v => force(cxt.subst(v)), cl.pats[k], problem[k], slots)
        }
        let n = base + slots.length()
        let leaf = (t : Tm) => {
          tm_subst(t, 0, (ix, k) => {
            let l = n - 1 - ix
            tm_shift_all(
              if l < base {
                node.at(l)
              } else {
                node.value(slots[l - base])
              },
              k,
            )
          })
        }
        return leaf_of(
          match cl.cond {
            None => leaf(cl.body)
            Some(g) =>
              if_tm(
                leaf(g),
                tm_shift_all(leaf(cl.body), 1),
                tm_shift_all(rest(node, after), 1),
              )
          },
        )
      }
      SVar(l) =>
        return split_on(
          node,
          base,
          l,
          problem,
          clauses[j:].to_owned(),
          goal,
          bs,
          depth,
        )
      SLit(l, lit) => {
        let slot = cxt.lvl
        let ty = cxt.types[l]
        // (`0.0` also matches `-0.0`: then the variable is not the literal,
        // and only the pattern is done)
        let (yes, clause) = if is_float(lit) {
          (
            cxt.define_local("_", ty, v_var(l)),
            {
              ..cl,
              pats: cl.pats.mapi((k, p) => {
                without_lit(cxt, p, problem[k], l, lit)
              }),
            },
          )
        } else {
          (cxt.define_var(l, VLit(lit)).define_local("_", ty, VLit(lit)), cl)
        }
        let no = cxt.define_local("_", ty, v_var(l))
        return leaf_of(
          Match([node.at(l)], [
            {
              pats: [CPLit(lit)],
              cond: None,
              body: rest(node.bind(yes, [slot]), [clause, ..after]),
            },
            {
              pats: [CPWild],
              cond: None,
              body: rest(node.bind(no, [slot]), after),
            },
          ]),
        )
      }
      SUnknown =>
        cxt.fail(
          "cannot decide which clause applies to " +
          problem.map(v => cxt.show(cxt.subst(v))).join(", "),
        )
    }
  }
  // impossible: some variable has an empty type
  let mut why : ElabError? = None
  for l = 0; l < cxt.lvl; l = l + 1 {
    if cxt.bound[l] &&
      force(cxt.subst(cxt.types[l])) is VData(d, _) &&
      d != "Bool" &&
      split_var(cxt, l) is Some([]) {
      // (it may need the K rule, and another one not)
      return split_on(node, base, l, problem, [], goal, bs, depth) catch {
        e => {
          why = Some(why.unwrap_or(e))
          continue
        }
      }
    }
  }
  if why is Some(e) {
    raise e
  }
  cxt.fail(
    "match is not exhaustive; missing case(s):\n  " +
    problem.map(v => cxt.show(cxt.subst(v))).join(", "),
  )
}

///|
/// The names of the arguments of the constructor `c` in the first pattern
/// that matches the variable `l` with it.
fn names_in_patterns(
  cxt : Cxt,
  problem : Array[Val],
  clauses : Array[Clause],
  l : Int32,
  c : String,
) -> Array[String?] {
  fn find(v : Val, p : CPat) -> Array[String?]? {
    match (force(cxt.subst(v)), p) {
      (VRigid(l2, []), CPCon(c2, qs)) if l2 == l && same_con(c2, c) =>
        Some(qs.map(q => if q is CPVar(x) { Some(x) } else { None }))
      (VCon(c1, sp), CPCon(c2, qs)) if same_con(c1, c2) &&
        sp.length() >= qs.length() => {
        let skip = sp.length() - qs.length()
        for k in 0..<qs.length() {
          if find(sp[skip + k].0, qs[k]) is Some(r) {
            return Some(r)
          }
        }
        None
      }
      _ => None
    }
  }

  for cl in clauses {
    for k = 0; k < problem.length() && k < cl.pats.length(); k = k + 1 {
      if find(problem[k], cl.pats[k]) is Some(r) {
        return r
      }
    }
  }
  []
}

///|
/// Bind the arguments of the constructor `c` after the parameters `ps`: the
/// context, the constructor applied to them and its type. `names`: how the
/// patterns call the arguments.
fn bind_con_args(
  cxt : Cxt,
  c : String,
  ps : Array[Val],
  names : Array[String?],
) -> (Cxt, Val, Val) raise ElabError {
  let ci = con_info(c).unwrap()
  let mut cty = global_entry(cxt, c).vty
  let args : Array[Val] = ps.copy()
  let mut cur = cxt
  for k = 0; k < ci.nparams + ci.nargs; k = k + 1 {
    match force(cty) {
      VPi(x, _, _, a, cl) =>
        if k < ci.nparams {
          cty = inst(cl, ps[k])
        } else {
          let v = v_var(cur.lvl)
          let x = match names.get(k - ci.nparams) {
            Some(Some(y)) => y
            _ => x
          }
          cur = cur.bind(x, a)
          args.push(v)
          cty = inst(cl, v)
        }
      _ => ()
    }
  }
  (cur, con_v(c, args), force(cty))
}

///|
fn split_on(
  node : Node,
  base : Int32,
  l : Int32,
  problem : Array[Val],
  clauses : Array[Clause],
  goal : Val,
  bs : Array[Boundary],
  depth : Int32,
) -> Tm raise ElabError {
  let cxt = node.cxt
  let rest = (n : Node) => {
    split_tree(n, base, problem, clauses, goal, bs, depth + 1)
  }
  let ty = force(cxt.subst(cxt.types[l]))
  let (d, sp) = match ty {
    VData("Bool", _) => {
      let clause = (b : Bool) => {
        let c = cxt
          .define_var(l, VLit(LBool(b)))
          .define_local("_", ty, VLit(LBool(b)))
        (
          {
            pats: [CPLit(LBool(b))],
            cond: None,
            body: rest(node.bind(c, [cxt.lvl])),
          } : Clause)
      }
      return Match([node.at(l)], [clause(true), clause(false)])
    }
    VData(d, sp) => (d, sp)
    _ => cxt.fail("cannot match on a value of type " + cxt.show(ty))
  }
  let di = match data_info(d) {
    Some(di) if !di.builtin => di
    _ => cxt.fail("cannot match on a value of type " + cxt.show(ty))
  }
  let ps = vals(sp[0:di.nparams])
  if is_special_data(d) {
    return split_special(
      node, base, l, di, sp, problem, clauses, goal, bs, depth,
    )
  }
  let out : Array[Clause] = []
  for c in di.cons {
    // the slots of the pattern: the value, then the arguments
    let slot = cxt.lvl
    let names = names_in_patterns(cxt, problem, clauses, l, c)
    let (c1, cv, _) = bind_con_args(cxt.bind("_", ty), c, ps, names)
    match c1.refine([(v_var(l), cv), (v_var(slot), cv)]) {
      ROk(c2) => {
        let ls = Array::makei(c1.lvl - slot, k => slot + k)
        out.push({
          pats: [CPCon(c, ls[1:].to_owned().map(k => CPVar(c1.names[k])))],
          cond: None,
          body: rest(node.bind(c2, ls)),
        })
      }
      _ => cxt.fail("internal error: a constructor that cannot be matched")
    }
  }
  Match([node.at(l)], out)
}

///|
/// The pattern of the index `v` (see `CaseInfo`); its variables go to `ys`.
fn index_pat(
  cxt : Cxt,
  v : Val,
  ty : Val,
  l : Int32,
  ps : Array[Tm],
  ys : Array[Int32],
) -> IdxPat raise ElabError {
  let k_needed = (why : String) => {
    if xtt() {
      IAny
    } else {
      cxt.fail(
        "cannot match on a value of type " +
        cxt.show(ty) +
        " without the K rule: " +
        why +
        ". Its indices must be distinct variables or constructors applied to such; generalize them with `match e as x in T return R`",
      )
    }
  }
  match force(v) {
    VRigid(y, []) if cxt.bound[y] && !cxt.muts[y] =>
      if ys.contains(y) {
        k_needed("the index " + cxt.names[y] + " occurs twice")
      } else if y == l || ps.iter().any(p => tm_uses(p, cxt.lvl, x => x == y)) {
        k_needed("the index " + cxt.names[y] + " is also in its parameters")
      } else {
        ys.push(y)
        IVar
      }
    VCon(c, sp) if con_info(c) is Some(ci) && !is_special_data(ci.data) =>
      ICon(
        c,
        sp[ci.nparams:].to_owned().map(a => index_pat(cxt, a.0, ty, l, ps, ys)),
      )
    VLit(l) => ILit(l)
    w => k_needed("the index " + cxt.show(w) + " is not a variable")
  }
}

///|
fn IdxPat::key(self : IdxPat) -> String {
  match self {
    IVar => "_"
    IAny => "*"
    ILit(l) => show_lit(l)
    ICon(c, ps) => c + "(" + ps.map(IdxPat::key).join(",") + ")"
  }
}

///|
fn split_special(
  node : Node,
  base : Int32,
  l : Int32,
  di : DataInfo,
  sp : Spine,
  problem : Array[Val],
  clauses : Array[Clause],
  goal : Val,
  bs : Array[Boundary],
  depth : Int32,
) -> Tm raise ElabError {
  let cxt = node.cxt
  let n = cxt.lvl
  let np = di.nparams
  let ty = force(cxt.subst(cxt.types[l]))
  let ps = vals(sp[0:np])
  let ps_tm = ps.map(p => cxt.quote(p))
  let ys : Array[Int32] = []
  let idx = sp[np:].to_owned().map(a => index_pat(cxt, a.0, ty, l, ps_tm, ys))
  // the variables whose types mention these
  let types = cxt.types.map(t => cxt.quote(cxt.subst(t)))
  let zs : Array[Int32] = []
  let moves = (x : Int32) => x == l || ys.contains(x) || zs.contains(x)
  for z = 0; z < n; z = z + 1 {
    if cxt.bound[z] && !moves(z) && tm_uses(types[z], n, moves) {
      zs.push(z)
    }
  }
  if ps_tm.iter().any(p => tm_uses(p, n, x => zs.contains(x))) ||
    ys.iter().any(y => tm_uses(types[y], n, x => zs.contains(x))) {
    cxt.fail(
      "cannot match on a value of type " +
      cxt.show(ty) +
      ": its type depends on variables whose types mention its indices",
    )
  }
  let group = concat(concat(ys, [l]), zs)
  // under the new binders, a variable defined with these is its definition
  let place = node.place.copy()
  for x = 0; x < n; x = x + 1 {
    if !cxt.bound[x] && tm_uses(cxt.quote(cxt.env[x]), n, moves) {
      place[x] = -1
    }
  }
  let node1 = { ..node, place, }
  let node2 = node1.bind(cxt, group)
  let names = group.map(x => cxt.names[x])
  let lam = (k : Int32, t : Tm) => {
    let mut t = t
    for j = k - 1; j >= 0; j = j - 1 {
      t = Lam(names[j], Expl, true, t)
    }
    t
  }
  let motive = node2.value(cxt.subst(goal))
  let depth0 = node.binders.length()
  let const_motive = !tm_uses(motive, node2.binders.length(), x => x >= depth0)
  let args : Array[Tm] = [lam(group.length(), motive)]
  for k = 0; k < zs.length(); k = k + 1 {
    let m = ys.length() + 1 + k
    args.push(lam(m, node1.bind(cxt, group[0:m].to_owned()).term(types[zs[k]])))
  }
  let cons : Array[String] = []
  let whole : Ref[Tm] = Ref(U(LAny))
  for c in di.cons {
    let names = names_in_patterns(cxt, problem, clauses, l, c)
    let (c1, cv, ret) = bind_con_args(cxt, c, ps, names)
    let eqs = [(v_var(l), cv)]
    match ret {
      VData(_, rsp) =>
        for k = np; k < sp.length() && k < rsp.length(); k = k + 1 {
          eqs.push((sp[k].0, rsp[k].0))
        }
      _ => ()
    }
    match c1.refine(eqs) {
      RConflict => ()
      RStuck(msg) =>
        cxt.fail(
          "cannot decide whether " +
          short_name(c) +
          " matches " +
          cxt.show(ty) +
          " (" +
          msg +
          "); use `match e as x in T return R`",
        )
      ROk(c2) => {
        cons.push(c)
        let ls = Array::makei(c1.lvl - n, k => n + k)
        let node3 = node2.bind(c2, ls)
        // an index that is also an argument of the constructor (or another
        // variable) is that: the indices are not computed
        for y in ys {
          let same = (v : Int32) => {
            !ys.contains(v) && c2.env[v] is VRigid(w, []) && w == y
          }
          match ls.iter().find_first(same) {
            Some(v) => node3.place[y] = node3.place[v]
            None =>
              if (0).until(n).find_first(v => !moves(v) && same(v)) is Some(v) {
                node3.place[y] = node3.place[v]
              }
          }
        }
        // the branches of path constructors agree with the match on their
        // boundaries
        let bs = match path_con(c) {
          Some(pc) => concat(bs, [{ node, con: cv, faces: pc.faces, whole, }])
          None => bs
        }
        let body = split_tree(
          node3,
          base,
          problem,
          clauses,
          goal,
          bs,
          depth + 1,
        )
        let mut t = body
        for k = ls.length() - 1; k >= 0; k = k - 1 {
          t = Lam(c1.names[ls[k]], Expl, true, t)
        }
        args.push(lam(group.length(), t))
      }
    }
  }
  for x in group {
    args.push(node.at(x))
  }
  let info : CaseInfo = {
    data: di.name,
    cons,
    idx,
    nvars: ys.length(),
    ndeps: zs.length(),
    const_motive,
    arity: args.length(),
  }
  let key = case_prim(info)
  let t = apps(Global(key), case_args(info, args))
  whole.val = t
  t
}

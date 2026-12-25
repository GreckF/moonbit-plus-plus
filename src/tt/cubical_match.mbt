///|
/// Matching on the special datatypes of cubical type theory (with indices or
/// path constructors, see cubical_kan.mbt). Their elements are not only
/// constructors: a match also has to compute on `hcomp` and `transpX`.
///
/// A match on `x : D(ps, idx)` is compiled to the eliminator
///
///     %case:k(M, Z.., b.., y.., x, z..)
///
/// where the indices `idx` are patterns (variables and constructors) over
/// the distinct variables `y..`, and `z.. : Z..` are the variables of the
/// context whose types depend on those or on `x`. `M` is the type of the
/// result, a function of `y.., x, z..`; so are the types `Z`; the branch `b`
/// of a constructor is a function of `y.., x, z..` and its arguments.
///
/// On `transpX(λ j. D(ps, p(j)), φ, x')`, the match on `x'` is transported
/// along `j` from `p(i0)` to `p(i1) = idx`: that needs `y..` at each `j`,
/// found by matching `p(j)` with the patterns. This is where constructors are
/// injective: if `p(i0)` and `p(i1)` are built with the constructor of the
/// pattern so is every `p(j)`, and its arguments are the projections
/// `%conarg(c, k, p(j))`, which compute once `p(j)` shows the constructor. So
/// `match (v : Vec(A, S(n))) { Cons(_, xs) => xs }` computes on a vector
/// transported along any path between `S(m)` and `S(n)`. (The index of a
/// pattern is never built with constructors of a higher inductive type,
/// which are not injective.)

///|
priv enum IdxPat {
  IVar
  ICon(String, Array[IdxPat])
  ILit(Lit)
  /// (set-level: equal to a term, by the uniqueness of identity proofs)
  IAny
}

///|
priv struct CaseInfo {
  data : String
  /// The constructors with a branch, in order (the others are impossible).
  cons : Array[String]
  /// The patterns of the indices; their variables are numbered from left to
  /// right.
  idx : Array[IdxPat]
  nvars : Int32
  ndeps : Int32
  /// The type of the result does not depend on `y.., x, z..`.
  const_motive : Bool
  arity : Int32
}

///|
let case_infos : Map[String, CaseInfo] = @percheck.names()

///|
fn is_case(n : String) -> Bool {
  case_infos.contains(n)
}

///|
/// The eliminator for `info`; it is made a global.
fn case_prim(info : CaseInfo) -> String {
  let key = "%case:" +
    [
      info.data,
      info.idx.map(IdxPat::key).join(","),
      info.ndeps.to_string(),
      info.cons.join(","),
      if info.const_motive {
        "const"
      } else {
        "dep"
      },
    ].join(";")
  case_infos.set(key, info)
  set_global(key, {
    name: key,
    ty: U(LAny),
    vty: VU(LAny),
    kind: GPrim(key, info.arity),
  })
  key
}

///|
/// The arguments `args` of the eliminator for `info`, of which the indices are
/// implicit: they are not computed.
fn case_args(info : CaseInfo, args : Array[Tm]) -> Array[(Tm, Icit)] {
  let first = 1 + info.ndeps + info.cons.length()
  args.mapi((k, a) => {
    (a, if k >= first && k < first + info.nvars { Impl } else { Expl })
  })
}

///|
/// `f(args)` where `f` was made by the elaborator: a substitution, not a
/// call.
fn subst_all(f : Val, args : Array[Val]) -> Val {
  let mut v = f
  for a in args {
    v = subst_app(v, a, Expl)
  }
  v
}

///|
/// Match an index with its pattern, adding the values of the variables. With
/// `inside` (at a point of a path whose ends match), the arguments of a
/// constructor that `v` does not show are projections.
fn match_index(
  p : IdxPat,
  v : Val,
  out : Array[Val],
  inside~ : Bool = false,
) -> Bool {
  match p {
    IVar => {
      out.push(v)
      true
    }
    IAny => true
    ILit(l) =>
      match force(v) {
        VLit(l2) => lit_same(l, l2)
        _ => inside
      }
    ICon(c, ps) =>
      match force(v) {
        VCon(c2, sp) if same_con(c2, c) => {
          let np = sp.length() - ps.length()
          for k = 0; k < ps.length(); k = k + 1 {
            if !match_index(ps[k], sp[np + k].0, out, inside~) {
              return false
            }
          }
          true
        }
        VCon(_, _) => false
        w => {
          guard inside else { return false }
          let np = nparams_of(c)
          for k = 0; k < ps.length(); k = k + 1 {
            let arg = vp("%conarg", [VLit(LStr(c)), VLit(LInt(np + k)), w])
            if !match_index(ps[k], arg, out, inside~) {
              return false
            }
          }
          true
        }
      }
  }
}

///|
fn case_rule(n : String, ci : CaseInfo, sp : Spine) -> Val? {
  let nd = ci.ndeps
  let nb = ci.cons.length()
  let xpos = 1 + nd + nb + ci.nvars
  let motive = sp[0].0
  let ys = vals(sp[1 + nd + nb:xpos])
  let zs = vals(sp[xpos + 1:xpos + 1 + nd])
  // the same match, elsewhere
  let again = (ys : Array[Val], x : Val, zs : Array[Val]) => {
    let sp2 : Spine = sp[0:1 + nd + nb].to_owned()
    for y in ys {
      sp2.push((y, Impl))
    }
    for v in [x, ..zs] {
      sp2.push((v, Expl))
    }
    cub_step(n, sp2, true).unwrap_or(v_prim(n, sp2))
  }
  // the dependents, moved from `i1` to `r` along `ys` and `x`
  let deps_at = (ys_at : (Val) -> Array[Val], x_at : (Val) -> Val, phi : Val) => {
    fn go(r : Val, k : Int32) -> Array[Val] {
      let out : Array[Val] = []
      for m = 0; m < k; m = m + 1 {
        out.push(
          transp_v(
            j => {
              let t = imax(r, ineg(j))
              subst_all(
                sp[1 + m].0,
                concat(concat(ys_at(t), [x_at(t)]), go(t, m)),
              )
            },
            imax(r, phi),
            zs[m],
          ),
        )
      }
      out
    }

    (r : Val) => go(r, nd)
  }
  match force(sp[xpos].0) {
    VPrim("%raise", _, ..) as r => Some(r)
    VCon(c, csp) as x => {
      let k = match con_place(ci.cons, c) {
        Some(k) => k
        None => return None
      }
      let args = vals(csp[nparams_of(c):])
      Some(
        subst_all(sp[1 + nd + k].0, concat(concat(concat(ys, [x]), zs), args)),
      )
    }
    VPrim("%transpX", [(m, _), (phi, _), (y, _)], ..) => {
      let np = telescope(ci.data).nparams
      let ys_of = (r : Val, inside : Bool) => {
        let out : Array[Val] = []
        match force(ap(m, r)) {
          VData(_, dsp) =>
            for k = 0; k < ci.idx.length(); k = k + 1 {
              if !match_index(ci.idx[k], dsp[np + k].0, out, inside~) {
                return None
              }
            }
          _ => return None
        }
        Some(out)
      }
      if ys_of(i0(), false) is None {
        return None
      }
      let d = fresh_dim()
      let generic = match ys_of(v_var(d), true) {
        Some(g) => g
        None => return None
      }
      let ys_at = (r : Val) => {
        ys_of(r, true).unwrap_or_else(() => generic.map(v => vsubst(d, r, v)))
      }
      let x_at = (r : Val) => {
        vp("%transpX", [line(k => ap(m, imin(r, k))), imax(phi, ineg(r)), y])
      }
      let zs_at = deps_at(ys_at, x_at, phi)
      let start = again(ys_at(i0()), y, zs_at(i0()))
      Some(
        if ci.const_motive {
          start
        } else {
          transp_v(
            j => {
              subst_all(motive, concat(concat(ys_at(j), [x_at(j)]), zs_at(j)))
            },
            phi,
            start,
          )
        },
      )
    }
    VPrim("%hcomp", [(ty, _), (phi, _), (u, _), (u0, _)], ..) => {
      let at = (i : Val) => pel(ap(u, i))
      let x_at = (r : Val) => {
        hcomp_v(ty, [(phi, i => at(imin(r, i))), (ineg(r), _ => u0)], u0)
      }
      let zs_at = deps_at(_ => ys, x_at, i0())
      let start = again(ys, u0, zs_at(i0()))
      let sides : Array[(Val, (Val) -> Val)] = [
        (phi, i => again(ys, at(i), zs_at(i))),
      ]
      let m_at = (i : Val) => {
        subst_all(motive, concat(concat(ys, [x_at(i)]), zs_at(i)))
      }
      Some(
        if ci.const_motive {
          hcomp_v(m_at(i1()), sides, start)
        } else {
          comp_v(m_at, sides, start)
        },
      )
    }
    _ => None
  }
}

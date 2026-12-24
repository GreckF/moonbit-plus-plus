///|
/// The Kan operations of cubical type theory (see cubical.mbt): how
/// `transp` and `hcomp` compute at each type.
///
/// Datatypes come in three kinds:
///
/// - structs are negative: both operations work field by field;
/// - plain datatypes: both operations go through the constructors, so
///   closed elements compute to constructors;
/// - *special* datatypes, those with indices or path constructors: `hcomp`
///   is a value, and transport along the indices is another constructor
///   `transpX` (as in Cubical Agda). What a function defined by matching
///   does on them is in cubical_match.mbt.

// ---------------------------------------------------------------------------
// Constructor telescopes

///|
/// Which arguments of a constructor (or which indices of a datatype) depend
/// on what, read off its type. Being about the declaration, not about
/// values, these choices are stable under substitution.
priv struct Tele {
  nparams : Int32
  nargs : Int32
  /// The type mentions the parameters, or an argument for which this holds:
  /// transporting the parameters has to transport the argument.
  moves : Array[Bool]
  /// The type mentions an earlier argument.
  dependent : Array[Bool]
  /// The indices of the result (or their types) move.
  result_moves : Bool
}

///|
let tele_cache : Map[String, Tele] = @percheck.map()

///|
/// Does `t`, under `k` binders, mention a variable `x` (counted from the
/// outside) with `f(x)`?
fn tm_uses(t : Tm, k : Int32, f : (Int32) -> Bool) -> Bool {
  let go = (x : Tm) => tm_uses(x, k, f)
  let cl = (c : Clause) => {
    let n = k + pats_slots(c.pats)
    c.cond.map(g => tm_uses(g, n, f)).unwrap_or(false) || tm_uses(c.body, n, f)
  }
  match t {
    Var(ix) => f(k - 1 - ix)
    InsertedMeta(_, mask) => {
      for l = 0; l < mask.length(); l = l + 1 {
        if mask[l] && f(l) {
          return true
        }
      }
      false
    }
    Lam(_, _, _, b) => tm_uses(b, k + 1, f)
    App(a, b, _) | Raises(a, b) | Seq(a, b) | Defer(a, b) => go(a) || go(b)
    Pi(_, _, _, a, b) => go(a) || tm_uses(b, k + 1, f)
    Let(_, a, v, b) | LetMut(_, a, v, b) =>
      go(a) || go(v) || tm_uses(b, k + 1, f)
    While(a, b, c) => go(a) || go(b) || go(c)
    Match(ss, cls) => ss.iter().any(go) || cls.iter().any(cl)
    Try(b, cls) => go(b) || cls.iter().any(cl)
    Assign(ix, b) => f(k - 1 - ix) || go(b)
    Return(b) | Raise(b) => go(b)
    ArrayLit(es) => es.iter().any(go)
    Global(_)
    | Meta(_)
    | U(_)
    | PropU
    | Lit(_)
    | Break
    | Continue
    | Native(_) => false
  }
}

///|
/// The telescope of the global `n` (a constructor or a datatype) after its
/// `nparams` parameters.
fn telescope(n : String) -> Tele {
  match tele_cache.get(n) {
    Some(t) => return t
    None => ()
  }
  let (np, nargs, data) = match globals.get(n) {
    Some({ kind: GCon(ci), .. }) => (ci.nparams, ci.nargs, Some(ci.data))
    Some({ kind: GData(di), .. }) => (di.nparams, di.nindices, None)
    _ => (0, 0, None)
  }
  let moves : Array[Bool] = []
  let dependent : Array[Bool] = []
  let moving = (x : Int32) => {
    x < np || (x < np + moves.length() && moves[x - np])
  }
  let mut t = globals.get(n).map(g => g.ty).unwrap_or(U(LAny))
  let mut k = 0
  let mut result_moves = false
  while true {
    match t {
      Pi(_, _, _, a, b) if k < np + nargs => {
        if k >= np {
          let m = tm_uses(a, k, moving)
          dependent.push(tm_uses(a, k, x => x >= np))
          moves.push(m)
        }
        k = k + 1
        t = b
      }
      _ => break
    }
  }
  match data {
    Some(d) => {
      let (_, args) = flatten_app(t)
      for j = np; j < args.length(); j = j + 1 {
        if tm_uses(args[j].0, k, moving) {
          result_moves = true
        }
      }
      if telescope(d).moves.iter().any(b => b) {
        result_moves = true
      }
    }
    None => ()
  }
  let r = { nparams: np, nargs, moves, dependent, result_moves, }
  tele_cache.set(n, r)
  r
}

///|
/// The type of argument `args.length()` of the global `n` after `ps` and
/// `args` (or the result type).
fn next_type(n : String, ps : Array[Val], args : Array[Val]) -> Val {
  let mut t = globals.get(n).map(g => g.vty).unwrap_or(VU(LAny))
  for a in ps {
    if force(t) is VPi(_, _, _, _, cl) {
      t = inst(cl, a)
    }
  }
  for a in args {
    if force(t) is VPi(_, _, _, _, cl) {
      t = inst(cl, a)
    }
  }
  force(t)
}

///|
fn next_domain(n : String, ps : Array[Val], args : Array[Val]) -> Val {
  match next_type(n, ps, args) {
    VPi(_, _, _, a, _) => a
    t => t
  }
}

///|
/// Transport the first `n_args` of `args` along a line `ps` of parameters of
/// the global `n`, up to the dimension `r`: at `i0` they are `args`.
fn tele_transp(
  n : String,
  ps : (Val) -> Array[Val],
  phi : Val,
  args : Array[Val],
  n_args : Int32,
  r : Val,
) -> Array[Val] {
  let tl = telescope(n)
  let out : Array[Val] = []
  for k = 0; k < n_args; k = k + 1 {
    out.push(
      if tl.moves[k] {
        transp_v(
          j => {
            let r2 = imin(r, j)
            next_domain(n, ps(r2), tele_transp(n, ps, phi, args, k, r2))
          },
          imax(phi, ineg(r)),
          args[k],
        )
      } else {
        args[k]
      },
    )
  }
  out
}

///|
/// The composition of the arguments of a constructor, up to the dimension
/// `r`: at `i0` they are `base`; where `phi` is true they are `tube`.
fn tele_comp(
  n : String,
  ps : Array[Val],
  phi : Val,
  tube : (Val) -> Array[Val],
  base : Array[Val],
  n_args : Int32,
  r : Val,
) -> Array[Val] {
  let tl = telescope(n)
  let out : Array[Val] = []
  for k = 0; k < n_args; k = k + 1 {
    let sides : Array[(Val, (Val) -> Val)] = [
      (phi, i => tube(imin(r, i))[k]),
      (ineg(r), _ => base[k]),
    ]
    out.push(
      if tl.dependent[k] {
        comp_v(
          i => {
            let r2 = imin(r, i)
            next_domain(n, ps, tele_comp(n, ps, phi, tube, base, k, r2))
          },
          sides,
          base[k],
        )
      } else {
        hcomp_v(next_domain(n, ps, out), sides, base[k])
      },
    )
  }
  out
}

///|
fn vals(sp : ArrayView[(Val, Icit)]) -> Array[Val] {
  sp.map(a => a.0)
}

///|
/// The icitness of the arguments of a constructor or datatype.
fn icits(n : String) -> Array[Icit] {
  let out : Array[Icit] = []
  let mut t = globals.get(n).map(g => g.ty).unwrap_or(U(LAny))
  while t is Pi(_, i, _, _, b) {
    out.push(i)
    t = b
  }
  out
}

///|
fn data_v(d : String, args : Array[Val]) -> Val {
  let ics = icits(d)
  VData(d, args.mapi((k, a) => (a, ics.get(k).unwrap_or(Expl))))
}

///|
fn con_v(c : String, args : Array[Val]) -> Val {
  let ics = icits(c)
  con_val(c, args.mapi((k, a) => (a, ics.get(k).unwrap_or(Expl))))
}

///|
/// A struct whose elements are the tuples of their fields for `transp` and
/// `hcomp` (its constructor); not those containing themselves, whose fields
/// never end.
fn negative_struct(d : String) -> (String, Array[String])? {
  match data_info(d) {
    Some({ fields: Some(fs), cons: [c], nindices: 0, .. }) =>
      if globals.get(c) is Some(g) &&
        !struct_recursive(d, g.ty) &&
        !fs.iter().any(f => mut_fields.contains(d + "::" + f)) {
        Some((c, fs))
      } else {
        None
      }
    _ => None
  }
}

///|
fn struct_recursive(d : String, t : Tm) -> Bool {
  match t {
    Pi(_, _, _, a, b) =>
      tm_mentions_any(a, Map([(d, true)])) || struct_recursive(d, b)
    _ => false
  }
}

// ---------------------------------------------------------------------------
// transp

///|
/// `transp(l, phi, x)`, `phi` not `i1`.
fn transp_rule(l : Val, phi : Val, x : Val) -> Val? {
  if regular(l) {
    return Some(x)
  }
  let d = fresh_dim()
  let ty = force(ap(l, v_var(d)))
  // the line of types, whose elements all have the head of `ty`
  let at = (r : Val) => {
    let w = force(ap(l, r))
    match (w, ty) {
      (VPi(_, _, _, _, _), VPi(_, _, _, _, _))
      | (VRaises(_, _), VRaises(_, _)) => w
      (VData(a, _), VData(b, _)) if a == b => w
      _ => force(vsubst(d, r, ty))
    }
  }
  match ty {
    VU(_) | VProp | VData("%I" | "%IsOne", _) => Some(x)
    VPi(name, icit, g, dom, _) => {
      let fixed = match force(dom) {
        VData("%I", _) => true
        VData("%IsOne", _) =>
          if occurs(1400000000, d, dom) {
            return None
          } else {
            true
          }
        _ => false
      }
      let dom_at = (r : Val) => {
        match at(r) {
          VPi(_, _, _, a, _) => a
          w => w
        }
      }
      let cod_at = (r : Val, a : Val) => {
        match at(r) {
          VPi(_, _, _, _, cl) => inst(cl, a)
          w => w
        }
      }
      Some(
        VLam(
          name,
          icit,
          g,
          native(b => {
            // `b` moved back to `i`
            let back = (i : Val) => {
              if fixed {
                b
              } else {
                transp_v(j => dom_at(imax(i, ineg(j))), imax(phi, i), b)
              }
            }
            transp_v(i => cod_at(i, back(i)), phi, app_val(x, back(i0()), icit))
          }),
        ),
      )
    }
    VData("%PathP", _) => {
      let part = (r : Val, k : Int32) => {
        match at(r) {
          VData(_, sp) => sp[k].0
          w => w
        }
      }
      let (a0, x0, y0) = (part(i0(), 0), part(i0(), 1), part(i0(), 2))
      Some(
        plam(part(i1(), 0), part(i1(), 1), part(i1(), 2), j => {
          let p = papp(a0, x0, y0, x, j)
          comp_v(
            i => ap(part(i, 0), j),
            [(phi, _ => p), (ineg(j), i => part(i, 1)), (j, i => part(i, 2))],
            p,
          )
        }),
      )
    }
    VData("%Sub", _) => None
    // a new array
    VData("Array", [(_, _)]) =>
      match force(x) {
        VArrLit(xs) => {
          let elem = line(r => {
            match at(r) {
              VData(_, [(a, _)]) => a
              w => w
            }
          })
          Some(VArrLit(xs.map(v => vp("%transp", [elem, phi, v]))))
        }
        VPrim("%raise", _, ..) as r => Some(r)
        _ => None
      }
    // the result of a call that has effects
    VRaises(_, _) => {
      let result = line(r => {
        match at(r) {
          VRaises(a, _) => a
          w => w
        }
      })
      match force(x) {
        VPrim("%raise", _, ..) as r => Some(r)
        x => Some(vp("%transp", [result, phi, x]))
      }
    }
    VPrim("%Glue", sp, ..) => {
      let sp = sp.map(a => a.0)
      Some(transp_glue(r => sp.map(a => vsubst(d, r, a)), phi, x))
    }
    VData(name, sp) => {
      let di = match data_info(name) {
        Some(di) => di
        None => return None
      }
      if sp.length() < di.nparams + di.nindices {
        return None
      }
      if di.builtin {
        // nothing is known about them: transport is only the identity along
        // constant lines
        return if occurs(1400000000, d, ty) { None } else { Some(x) }
      }
      if sp.is_empty() {
        return Some(x)
      }
      let np = di.nparams
      let params = (r : Val) => {
        match at(r) {
          VData(_, sp) => vals(sp[0:np])
          _ => vals(sp[0:np])
        }
      }
      match negative_struct(name) {
        Some((c, fs)) => {
          let x = force(x)
          if is_raise(x) {
            return Some(x)
          }
          let ics = icits(name)
          let ps0 : Spine = params(i0()).mapi((k, a) => (a, ics[k]))
          let args = Array::makei(fs.length(), k => project(name, ps0, fs, k, x))
          return Some(
            con_v(
              c,
              concat(
                params(i1()),
                tele_transp(c, params, phi, args, args.length(), i1()),
              ),
            ),
          )
        }
        None => ()
      }
      if di.nindices == 0 {
        return transp_data(l, name, params, None, phi, x)
      }
      // indices: first the parameters (`transpP`), then `transpX` along the
      // rest of the way
      let index = (r : Val) => {
        match at(r) {
          VData(_, sp) => vals(sp[np:np + di.nindices])
          _ => vals(sp[np:np + di.nindices])
        }
      }
      let n = di.nindices
      if np == 0 {
        return Some(vp("%transpX", [l, phi, x]))
      }
      let ix0 = index(i0())
      let y = vp("%transpP", [
        line(i => {
          data_v(
            name,
            concat(params(i), tele_transp(name, params, phi, ix0, n, i)),
          )
        }),
        phi,
        x,
      ])
      let ps1 = params(i1())
      Some(
        vp("%transpX", [
          line(k => {
            data_v(
              name,
              concat(
                ps1,
                tele_transp(
                  name,
                  i => params(imax(i, k)),
                  imax(phi, k),
                  index(k),
                  n,
                  i1(),
                ),
              ),
            )
          }),
          phi,
          y,
        ]),
      )
    }
    _ => None
  }
}

///|
/// `transpP(l, phi, x)`, `phi` not `i1`: `l` is a line of types of the same
/// datatype.
fn transp_params(l : Val, phi : Val, x : Val) -> Val? {
  match force(ap(l, i0())) {
    VData(d, _) => {
      let tl = telescope(d)
      let ps = (r : Val) => {
        match force(ap(l, r)) {
          VData(_, sp) => vals(sp[0:tl.nparams])
          _ => []
        }
      }
      transp_data(l, d, ps, Some(tl.nargs), phi, x)
    }
    _ => None
  }
}

///|
/// Transport along the parameters `ps` of the datatype `d`. For datatypes
/// with indices this is `transpP`: the indices are transported too (`index`
/// moves indices from `r` to `i1`), so that it goes through the constructors
/// up to `transpX`.
fn transp_data(
  l : Val,
  d : String,
  ps : (Val) -> Array[Val],
  indices : Int32?,
  phi : Val,
  x0 : Val,
) -> Val? {
  let np = telescope(d).nparams
  let ps1 = ps(i1())
  // indices at `r`, moved to `i1`
  let to_end = (r : Val, ix : Array[Val]) => {
    match indices {
      None => ix
      Some(n) => tele_transp(d, i => ps(imax(i, r)), imax(phi, r), ix, n, i1())
    }
  }
  let head = if indices is None { "%transp" } else { "%transpP" }
  // the same transport, of an element with other indices
  let again = (ix : Array[Val], phi : Val, r : Val, y : Val) => {
    let l2 = match indices {
      None =>
        if r is VPrim("%i0", _, ..) {
          l
        } else {
          line(i => ap(l, imax(i, r)))
        }
      Some(n) => {
        let ps2 = (i : Val) => ps(imax(i, r))
        line(i => data_v(d, concat(ps2(i), tele_transp(d, ps2, phi, ix, n, i))))
      }
    }
    vp(head, [l2, phi, y])
  }
  match force(x0) {
    VPrim("%raise", _, ..) as r => Some(r)
    VLit(_) as v => Some(v)
    VCon(c, sp) => {
      let tl = telescope(c)
      let args = vals(sp[np:])
      if args.length() != tl.nargs {
        return None
      }
      let args_at = (r : Val) => tele_transp(c, ps, phi, args, tl.nargs, r)
      let base = con_v(c, concat(ps1, args_at(i1())))
      // the indices of `c` at `~k`, moved to `i1`: from those of `base` to
      // those wanted
      let ix_at = (r : Val) => {
        match next_type(c, ps(r), args_at(r)) {
          VData(_, sp) => vals(sp[np:])
          _ => []
        }
      }
      let q = line(k => data_v(d, concat(ps1, to_end(ineg(k), ix_at(ineg(k))))))
      let moves = indices is Some(_) && tl.result_moves
      match path_con(c) {
        None => Some(if moves { vp("%transpX", [q, phi, base]) } else { base })
        Some(pc) => {
          // the boundary of `base` is that of the constructor transported
          let sides : Array[(Val, (Val) -> Val)] = [(phi, _ => base)]
          for f in pc.faces {
            let face = eval(concat(ps(i0()), args), f.0)
            sides.push(
              (
                face,
                k => {
                  let r = ineg(k)
                  let b = eval(concat(ps(r), args_at(r)), f.1)
                  again(ix_at(r), imax(phi, r), r, b)
                },
              ),
            )
          }
          Some(
            if moves {
              comp_x(q, sides, base)
            } else {
              hcomp_v(ap(q, i1()), sides, base)
            },
          )
        }
      }
    }
    VPrim("%transpX", [(m, _), (psi, _), (y, _)], ..) if indices is Some(_) => {
      let ix = (k : Val) => {
        match force(ap(m, k)) {
          VData(_, sp) => vals(sp[np:])
          _ => []
        }
      }
      Some(
        vp("%transpX", [
          line(k => data_v(d, concat(ps1, to_end(i0(), ix(k))))),
          psi,
          again(ix(i0()), phi, i0(), y),
        ]),
      )
    }
    VPrim("%hcomp", [(m, _), (psi, _), (u, _), (u0, _)], ..) if is_special_data(
        d,
      ) => {
      let ix = match force(m) {
        VData(_, sp) => vals(sp[np:])
        _ => []
      }
      Some(
        vp("%hcomp", [
          data_v(d, concat(ps1, to_end(i0(), ix))),
          psi,
          line(i => {
            VLam(
              "o",
              Expl,
              true,
              native(o => again(ix, phi, i0(), ap(ap(u, i), o))),
            )
          }),
          again(ix, phi, i0(), u0),
        ]),
      )
    }
    _ => None
  }
}

///|
/// Composition in a line `q` where only the indices vary.
fn comp_x(q : Val, tube : Array[(Val, (Val) -> Val)], base : Val) -> Val {
  hcomp_v(
    ap(q, i1()),
    tube.map(t => {
      let u = t.1
      (
        t.0,
        (i : Val) => vp("%transpX", [line(j => ap(q, imax(i, j))), i, u(i)]),
      )
    }),
    vp("%transpX", [q, i0(), base]),
  )
}

// ---------------------------------------------------------------------------
// hcomp

///|
/// `hcomp(ty, phi, u, u0)`, `phi` not `i1`.
fn hcomp_rule(ty0 : Val, phi : Val, u : Val, u0 : Val) -> Val? {
  let at = (i : Val) => pel(ap(u, i))
  match force(ty0) {
    VU(_) | VProp =>
      Some(
        vp("%Glue", [
          u0,
          phi,
          line_partial(() => at(i1())),
          line_partial(() => {
            v_global(prelude_fn("Equiv::from_line"), [
              (line(i => at(ineg(i))), Expl),
            ])
          }),
        ]),
      )
    VPi(x, icit, g, _, cl) =>
      Some(
        VLam(
          x,
          icit,
          g,
          native(a => {
            hcomp_v(
              inst(cl, a),
              [(phi, i => app_val(at(i), a, icit))],
              app_val(u0, a, icit),
            )
          }),
        ),
      )
    VData("%PathP", [(a, _), (x, _), (y, _)]) =>
      Some(
        plam(a, x, y, j => {
          hcomp_v(
            ap(a, j),
            [
              (phi, i => papp(a, x, y, at(i), j)),
              (ineg(j), _ => x),
              (j, _ => y),
            ],
            papp(a, x, y, u0, j),
          )
        }),
      )
    VPrim("%Glue", [(a, _), (psi, _), (t, _), (e, _)], ..) => {
      let un = (g : Val) => vp("%unglue", [a, psi, t, e, g])
      // on `psi`: the composition in `T`, up to `r`
      let top = (r : Val) => {
        hcomp_v(pel(t), [(phi, i => at(imin(r, i))), (ineg(r), _ => u0)], u0)
      }
      Some(
        vp("%glue", [
          a,
          psi,
          t,
          e,
          line_partial(() => top(i1())),
          hcomp_v(
            a,
            [
              (phi, i => un(at(i))),
              (psi, i => equiv_fun(pel(t), a, pel(e), top(i))),
            ],
            un(u0),
          ),
        ]),
      )
    }
    VData("%I" | "%IsOne" | "%Sub", _) => None
    VData(d, sp) => {
      if is_special_data(d) {
        return None
      }
      let di = match data_info(d) {
        Some(di) => di
        None => return None
      }
      let np = di.nparams
      let ps = vals(sp)
      match negative_struct(d) {
        Some((c, fs)) => {
          let fields = (v : Val) => {
            let v = force(v)
            Array::makei(fs.length(), k => project(d, sp, fs, k, v))
          }
          return Some(
            con_v(
              c,
              concat(
                ps,
                tele_comp(
                  c,
                  ps,
                  phi,
                  i => fields(at(i)),
                  fields(u0),
                  fs.length(),
                  i1(),
                ),
              ),
            ),
          )
        }
        None => ()
      }
      match force(u0) {
        VPrim("%raise", _, ..) as r => Some(r)
        VLit(v) as w =>
          if tube_all(phi, u, s => s is VLit(v2) && lit_same(v, v2)) {
            Some(w)
          } else {
            None
          }
        VArrLit(xs) => {
          guard sp is [(elem, _)] &&
            tube_all(phi, u, s => s is VArrLit(ys) && ys.length() == xs.length()) else {
            return None
          }
          Some(
            VArrLit(
              xs.mapi((k, x) => {
                hcomp_v(
                  elem,
                  [
                    (
                      phi,
                      i => {
                        vp("%conarg", [VLit(LStr("[]")), VLit(LInt(k)), at(i)])
                      },
                    ),
                  ],
                  x,
                )
              }),
            ),
          )
        }
        VCon(c, args) => {
          if di.builtin ||
            !tube_all(phi, u, s => s is VCon(c2, _) && same_con(c2, c)) {
            return None
          }
          let args = vals(args[np:])
          let side = (i : Val) => {
            let v = at(i)
            Array::makei(args.length(), k => {
              vp("%conarg", [VLit(LStr(c)), VLit(LInt(np + k)), v])
            })
          }
          Some(
            con_v(
              c,
              concat(ps, tele_comp(c, ps, phi, side, args, args.length(), i1())),
            ),
          )
        }
        _ => None
      }
    }
    _ => None
  }
}

///|
/// A partial element (a function of the proof that its face is true).
fn line_partial(u : () -> Val) -> Val {
  VLam("o", Expl, true, native(_ => u()))
}

///|
/// Do all sides of the tube `u` have a weak head normal form with `ok`?
fn tube_all(phi : Val, u : Val, ok : (Val) -> Bool) -> Bool {
  let faces = faces_of(phi)
  if faces.is_empty() {
    return true
  }
  let side = pel(ap(u, v_var(fresh_dim())))
  if ok(force(side)) {
    return true
  }
  faces
  .iter()
  .all(f => {
    match on_face(f, side) {
      Some(w) => ok(force(w))
      None => false
    }
  })
}

// ---------------------------------------------------------------------------
// transp in Glue types

///|
/// The names of the prelude used by the rules below.
fn contr_fields() -> Array[String] {
  ["center", "paths"]
}

///|
fn impls(args : Array[Val]) -> Spine {
  args.map(a => (a, Impl))
}

///|
/// `transp(λ i. Glue(A, φ, T, e), psi, g0)`, where `g(i)` is
/// `[A, φ, T, e]`.
fn transp_glue(g : (Val) -> Array[Val], psi : Val, g0 : Val) -> Val {
  let d = fresh_dim()
  let delta = forall_dim(d, g(v_var(d))[1])
  let g_0 = g(i0())
  let g_1 = g(i1())
  let (a1, phi1) = (g_1[0], g_1[1])
  let (t1, e1) = (pel(g_1[2]), pel(g_1[3]))
  let base = vp("%unglue", [g_0[0], g_0[1], g_0[2], g_0[3], g0])
  // where the face is true along the whole line: the transport in `T`
  let t_at = (r : Val) => {
    transp_v(j => pel(g(imin(r, j))[2]), imax(psi, ineg(r)), g0)
  }
  let a = comp_v(
    i => g(i)[0],
    [
      (psi, _ => base),
      (
        delta,
        i => {
          let gi = g(i)
          equiv_fun(pel(gi[2]), gi[0], pel(gi[3]), t_at(i))
        },
      ),
    ],
    base,
  )
  // where it is true at the end: a point of the fiber of `a`, given on
  // `psi` and `delta`
  let fib_ps = () => {
    let f = VLam("x", Expl, true, native(x => equiv_fun(t1, a1, e1, x)))
    [t1, a1, f, a]
  }
  let fiber = () => {
    let ps = fib_ps()
    let fib = data_v("Fiber", ps)
    let point = (x : Val) => {
      con_v("Fiber::mk", concat(ps, [x, plam(line(_ => a1), a, a, _ => a)]))
    }
    let contr = ap(
      project("Equiv", impls([t1, a1]), ["f", "is_equiv"], 1, force(e1)),
      a,
    )
    let center = project("Contr", impls([fib]), contr_fields(), 0, force(contr))
    let paths = project("Contr", impls([fib]), contr_fields(), 1, force(contr))
    let to = (x : Val) => {
      (i : Val) => papp(line(_ => fib), center, x, ap(paths, x), i)
    }
    force(
      hcomp_v(
        fib,
        [(psi, to(point(g0))), (delta, to(point(t_at(i1()))))],
        center,
      ),
    )
  }
  let fields = ["point", "path"]
  let fpoint = () => project("Fiber", impls(fib_ps()), fields, 0, fiber())
  let fpath = (r : Val) => {
    let ps = fib_ps()
    let f = fiber()
    let x = project("Fiber", impls(ps), fields, 0, f)
    papp(
      line(_ => a1),
      equiv_fun(t1, a1, e1, x),
      a,
      project("Fiber", impls(ps), fields, 1, f),
      r,
    )
  }
  vp("%glue", [
    a1,
    phi1,
    g_1[2],
    g_1[3],
    line_partial(fpoint),
    hcomp_v(a1, [(phi1, j => fpath(ineg(j))), (psi, _ => base)], a),
  ])
}

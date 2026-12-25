///|
/// Strict positivity of datatypes (doc/mbtpp/safe.md): a datatype may not
/// occur to the left of an arrow in the types of the arguments of its
/// constructors, nor anywhere it could end up there (as an argument of a
/// function that is not computed, in an index, as a parameter that another
/// datatype does not use strictly positively).
///
/// The occurrences form a graph: `D -> E` when a constructor of `D` takes
/// something that mentions `E`, strictly positively or not. A cycle through
/// an occurrence that is not strictly positive is an error.

///|
priv struct Occurrence {
  data : String
  /// The constructor it is in.
  con : String
  strict : Bool
  /// Why it is not strictly positive.
  why : String
}

///|
/// Which parameters each datatype uses strictly positively.
let positive_params : Map[String, Array[Bool]] = @percheck.names()

///|
priv struct OccWalk {
  con : String
  nparams : Int32
  /// The parameters used in a way that is not strictly positive.
  bad_params : Array[Bool]
  occs : Array[Occurrence]
  /// Functions whose bodies were looked at.
  seen : Map[String, Bool]
  /// Functions without a body yet are left for later.
  mut unknown : Bool
}

///|
/// The occurrences in the type (or term) `v`, under `lvl` variables. `why`
/// is empty where they are strictly positive.
fn OccWalk::walk(self : OccWalk, lvl : Int32, v : Val, why : String) -> Unit {
  let worse = (w : String) => if why == "" { w } else { why }
  let all = (sp : Array[(Val, Icit)], w : String) => {
    for a in sp {
      self.walk(lvl, a.0, worse(w))
    }
  }
  match force(v) {
    VData("%Effs", [(row, _), (err, _)]) => {
      // a function with effects takes their capabilities
      self.walk(lvl, row, worse("in the effects of a function"))
      self.walk(lvl, err, why)
    }
    VData("%Row" | "%Exn" | "%Async", sp) => all(sp, why)
    VData("%PathP", [(a, _), (x, _), (y, _)]) => {
      self.walk(lvl, a, why)
      self.walk(lvl, x, worse("in an end of a path"))
      self.walk(lvl, y, worse("in an end of a path"))
    }
    VData(d, sp) => {
      self.occs.push({ data: d, con: self.con, strict: why == "", why, })
      let pol = positive_params_of(d)
      for i = 0; i < sp.length(); i = i + 1 {
        if i < pol.length() {
          self.walk(
            lvl,
            sp[i].0,
            if pol[i] {
              why
            } else {
              worse(
                "as an argument of " +
                d +
                ", which does not use it strictly positively",
              )
            },
          )
        } else {
          self.walk(lvl, sp[i].0, worse("in an index of " + d))
        }
      }
    }
    VPi(_, _, _, a, cl) => {
      self.walk(lvl, a, worse("to the left of an arrow"))
      self.walk(lvl + 1, inst(cl, v_var(lvl)), why)
    }
    VLam(_, _, _, cl) => self.walk(lvl + 1, inst(cl, v_var(lvl)), why)
    VRaises(t, e) => {
      self.walk(lvl, t, why)
      self.walk(lvl, e, why)
    }
    VRigid(l, sp) => {
      if l < self.nparams && why != "" {
        self.bad_params[l] = true
      }
      all(sp, "as an argument of a variable")
    }
    // the parameters of a constructor are not part of a value
    VCon(c, sp) => all(sp[nparams_of(c):].to_owned(), "in a term")
    // nor are the type and the ends of a path part of it
    VPrim("%papp" | "%plam", [_, _, _, .. sp], ..) =>
      all(sp.to_owned(), "in a term")
    // (a function of another package is a primitive)
    VPrim(n, sp, ..) => {
      all(sp, "as an argument of " + short_name(n))
      self.function(n)
    }
    VGlobal(f, sp, ..) => {
      all(sp, "as an argument of " + short_name(f) + ", which is not computed")
      self.function(f)
    }
    VMatch(env, vs, cls, sp, ..) => {
      for x in vs {
        self.walk(lvl, x, worse("in a match"))
      }
      for cl in cls {
        self.walk(
          lvl + pats_slots(cl.pats),
          clause_body_val(env, lvl, cl),
          if sp.is_empty() {
            why
          } else {
            worse("in a match")
          },
        )
      }
      all(sp, "as an argument of a match")
    }
    VStuck(_, _, _) => {
      let t = quote(lvl, v)
      for l = 0; l < self.nparams; l = l + 1 {
        if tm_occurs(t, lvl - 1 - l) {
          self.bad_params[l] = true
        }
      }
      self.term(t)
    }
    VArrLit(vs) =>
      for x in vs {
        self.walk(lvl, x, worse("in a term"))
      }
    VU(_) | VProp | VLit(_) | VFlex(_, _) => ()
  }
}

///|
/// What the body of a function that is not computed mentions.
fn OccWalk::function(self : OccWalk, f : String) -> Unit {
  if self.seen.contains(f) {
    return
  }
  self.seen.set(f, true)
  match globals.get(f) {
    Some({ kind: GFunc(Some(b), _, _), .. }) => self.term(b)
    Some({ kind: GFunc(None, _, _) | GPrim(_, _), .. }) if is_foreign(f) =>
      if hides_error(f) {
        self.occs.push(hidden_error(self.con))
      }
    Some({ kind: GFunc(None, _, _), .. }) => self.unknown = true
    _ => ()
  }
}

///|
/// Does the definition `n` of another package, which is not seen, mention
/// `Error`? (It cannot mention the types of this package in another way.)
fn hides_error(n : String) -> Bool {
  !(foreign.get(n) is Some({ contents: { errors: false, .. }, .. }))
}

///|
fn hidden_error(con : String) -> Occurrence {
  {
    data: "Error",
    con,
    strict: false,
    why: "in a type of another package whose definition is not known",
  }
}

///|
fn OccWalk::term(self : OccWalk, t : Tm) -> Unit {
  match t {
    Global(n) =>
      match globals.get(n) {
        Some({ kind: GData(_), .. }) =>
          self.occs.push({
            data: n,
            con: self.con,
            strict: false,
            why: "in a function that is not computed",
          })
        Some({ kind: GFunc(_, _, _) | GPrim(_, _), .. }) => self.function(n)
        _ => ()
      }
    _ =>
      ignore(
        tm_map(t, x => {
          self.term(x)
          x
        }),
      )
  }
}

///|
/// Which parameters of `d` it uses strictly positively, as far as is known
/// (see `positivity_graph`).
fn positive_params_of(d : String) -> Array[Bool] {
  match positive_params.get(d) {
    Some(p) => p
    None => {
      let p = match data_info(d) {
        // arrays and code hold values; nothing is known of the types of
        // MoonBit
        Some(di) if di.builtin =>
          Array::make(di.nparams, d == "Array" || d == "Code")
        Some(di) => Array::make(di.nparams, true)
        None => []
      }
      positive_params.set(d, p)
      p
    }
  }
}

///|
/// The occurrences in the constructors of `d`. With `later`, functions that
/// have no body yet are noted there.
fn occurrences(d : String, later : Ref[Bool]) -> Array[Occurrence] {
  let di = match data_info(d) {
    Some(di) => di
    None => return []
  }
  // any suberror is an `Error`
  if d == "Error" {
    let out : Array[Occurrence] = []
    for n, g in globals {
      if g.kind is GData({ is_error: true, .. }) && n != "Error" {
        out.push({ data: n, con: n, strict: true, why: "", })
      }
    }
    return out
  }
  let bad = Array::make(di.nparams, false)
  let out : Array[Occurrence] = []
  if di.builtin && is_foreign(d) && hides_error(d) {
    out.push(hidden_error(d))
  }
  let walk = (con : String, f : (OccWalk) -> Unit) => {
    let w : OccWalk = {
      con,
      nparams: di.nparams,
      bad_params: bad,
      occs: out,
      seen: Map([]),
      unknown: false,
    }
    f(w)
    if w.unknown {
      later.val = true
    }
  }
  // the types of the indices: an equation between elements of these is part of
  // what a value says
  if globals.get(d) is Some(g) {
    walk(d, w => {
      let mut ty = g.vty
      for k = 0; force(ty) is VPi(_, _, _, a, cl); k = k + 1 {
        if k >= di.nparams {
          w.walk(k, a, "")
        }
        ty = inst(cl, v_var(k))
      }
    })
  }
  for c in di.cons {
    guard (globals.get(c), con_info(c)) is (Some(g), Some(ci)) else { continue }
    walk(c, w => {
      let mut ty = g.vty
      for k = 0; k < ci.nparams + ci.nargs; k = k + 1 {
        guard force(ty) is VPi(_, _, _, a, cl) else { break }
        if k >= ci.nparams {
          w.walk(k, a, "")
        }
        ty = inst(cl, v_var(k))
      }
      // the indices of the result
      match force(ty) {
        VData(_, sp) =>
          for i = di.nparams; i < sp.length(); i = i + 1 {
            w.walk(ci.nparams + ci.nargs, sp[i].0, "in an index of its result")
          }
        _ => ()
      }
      // a path constructor makes its ends equal
      if globals.get(path_wrapper(c)) is Some(g) {
        let mut ty = g.vty
        let mut lvl = 0
        while force(ty) is VPi(_, _, _, _, cl) {
          ty = inst(cl, v_var(lvl))
          lvl = lvl + 1
        }
        while force(ty) is VData("%PathP", [(line, _), (x, _), (y, _)]) {
          let why = "in an end of its paths"
          w.walk(lvl, x, why)
          w.walk(lvl, y, why)
          ty = ap(line, v_var(lvl))
          lvl = lvl + 1
        }
      }
    })
  }
  let pol = positive_params_of(d)
  for i = 0; i < bad.length(); i = i + 1 {
    if bad[i] {
      pol[i] = false
    }
  }
  out
}

///|
/// Check the datatypes `names` of the package. When not `last`, some
/// functions may not have a body yet: the datatypes that depend on one are
/// left for the last time.
fn check_positivity(names : Array[String], last : Bool) -> Unit raise ElabError {
  if !checks.val.positivity {
    return
  }
  // the greatest solution for the parameters: start from the datatypes
  // reachable, and remove until nothing changes
  positive_params.clear()
  let graph : Map[String, Array[Occurrence]] = Map([])
  let later : Map[String, Bool] = Map([])
  let count_bad = () => {
    let mut n = 0
    for _, p in positive_params {
      for b in p {
        if !b {
          n = n + 1
        }
      }
    }
    n
  }
  while true {
    let before = count_bad()
    graph.clear()
    let todo = names.copy()
    while todo.pop() is Some(d) {
      if graph.contains(d) {
        continue
      }
      let l = Ref(false)
      let occs = occurrences(d, l)
      if l.val {
        later.set(d, true)
      }
      graph.set(d, occs)
      for o in occs {
        if !graph.contains(o.data) {
          todo.push(o.data)
        }
      }
    }
    if count_bad() == before {
      break
    }
  }
  let reaches = (from : String, to : String) => {
    let seen : Map[String, Bool] = Map([])
    let todo = [from]
    let mut found = false
    while todo.pop() is Some(d) {
      if d == to {
        found = true
        break
      }
      if !seen.contains(d) {
        seen.set(d, true)
        for o in graph.get(d).unwrap_or([]) {
          todo.push(o.data)
        }
      }
    }
    found
  }
  for d, occs in graph {
    for o in occs {
      if o.strict || (later.contains(d) && !last) || !reaches(o.data, d) {
        continue
      }
      let msg = if o.data == d {
        d +
        " is not strictly positive: " +
        show_con(o.con) +
        " takes " +
        d +
        " " +
        o.why
      } else {
        d +
        " is not strictly positive: " +
        show_con(o.con) +
        " takes " +
        o.data +
        " " +
        o.why +
        ", and " +
        o.data +
        " contains " +
        d
      }
      // (it may be in a type of another package)
      let at = if is_foreign(o.con) {
        names.iter().find_first(n => reaches(n, d)).unwrap_or(o.con)
      } else {
        o.con
      }
      raise ElabError(def_pos(at), msg + safe_hint("positivity"))
    }
  }
}

///|
/// The constructor of an occurrence, for an error.
fn show_con(c : String) -> String {
  match con_info(c) {
    Some(ci) if is_effect(ci.data) => "an operation"
    Some(ci) if data_info(ci.data) is Some({ fields: Some(_), .. }) => "a field"
    None if data_info(c) is Some(_) => c
    _ => "the constructor " + short_name(c)
  }
}

///|
/// Which check an error comes from.
fn safe_hint(name : String) -> String {
  "\nhint: this is an error because of #extension(" +
  (if checks.val.all() {
    "safe"
  } else {
    safe_switches
    .iter()
    .find_first(s => s.0 == name)
    .map(s => if s.1 { s.0 } else { show_switch(s.0, s.1) })
    .unwrap_or(name)
  }) +
  ")"
}

///|
/// Printing the primitives of cubical type theory (see cubical.mbt) in the
/// syntax of elab_cubical.mbt.
fn show_cubical(
  names : Array[String],
  n : String,
  args : Array[(Tm, Icit)],
  prec : Int32,
) -> String? {
  let go = (t : Tm) => show_prec(names, t, 0)
  // the application of the result to the arguments after the first `k`
  let more = (k : Int32, s : String) => {
    if args.length() > k {
      s + "(" + args[k:].to_owned().map(a => go(a.0)).join(", ") + ")"
    } else {
      s
    }
  }
  let call = (f : String, k : Int32, xs : Array[String]) => {
    Some(more(k, f + "(" + xs.join(", ") + ")"))
  }
  match (n, args.map(a => a.0)) {
    ("%imin" | "%imax" | "%ineg", _) =>
      Some(show_interval(names, apps(Global(n), args), prec))
    ("%papp", [_, _, _, p, r, ..]) =>
      Some(more(5, show_prec(names, p, 3) + "(" + go(r) + ")"))
    ("%plam", [_, _, _, f, ..]) =>
      if args.length() > 4 {
        None
      } else {
        Some(show_prec(names, f, prec))
      }
    ("%PathP", [Lam(_, _, _, b), x, y]) if !tm_uses(b, 1, l => l == 0) =>
      Some("Path(" + go(x) + ", " + go(y) + ")")
    ("%sys", [_, _, _]) | ("%nil", []) =>
      Some(show_system(names, apps(Global(n), args)))
    ("%sys", [_, _, _, ..]) | ("%nil", [_, ..]) => {
      let k = if n == "%nil" { 0 } else { 3 }
      let s = show_system(names, apps(Global(n), args[:k].to_owned()))
      // (the proof that a face is true says nothing)
      if args.length() == k + 1 {
        Some(s)
      } else {
        Some(more(k + 1, s))
      }
    }
    ("%hcomp", [_, _, u, x, ..]) => call("hcomp", 4, [go(u), go(x)])
    ("%comp", [a, _, u, x, ..]) => call("comp", 4, [go(a), go(u), go(x)])
    ("%Glue", [a, _, t, e, ..]) => {
      let clauses = glue_clauses(names, t, e)
      match clauses {
        Some(s) => call("Glue", 4, [go(a), s])
        None => call("Glue", 4, [go(a), go(t), go(e)])
      }
    }
    ("%glue", [_, _, _, _, t, a, ..]) => call("glue", 6, [go(t), go(a)])
    ("%unglue", [_, _, _, _, g, ..]) => call("unglue", 5, [go(g)])
    ("%inS", [_, _, x, ..]) => call("inS", 3, [go(x)])
    ("%outS", [_, _, _, x, ..]) => call("outS", 4, [go(x)])
    // the argument of a constructor (see cubical_match.mbt)
    ("%conarg", [Lit(LStr(c)), Lit(LInt(k)), x, ..]) =>
      call(short_name(c) + "." + (k - nparams_of(c)).to_string(), 3, [go(x)])
    // (these two have no syntax)
    ("%transpX" | "%transpP", [a, phi, x, ..]) =>
      call(n.unsafe_substring(start=1, end=n.length()), 3, [
        go(a),
        go(phi),
        go(x),
      ])
    (_, xs) => show_case(names, n, xs)
  }
}

///|
fn show_interval(names : Array[String], t : Tm, prec : Int32) -> String {
  match flatten_app(t) {
    (Global("%imin"), [(a, _), (b, _)]) =>
      paren(
        prec > 1,
        show_interval(names, a, 2) + " && " + show_interval(names, b, 2),
      )
    (Global("%imax"), [(a, _), (b, _)]) =>
      paren(
        prec > 1,
        show_interval(names, a, 2) + " || " + show_interval(names, b, 2),
      )
    (Global("%ineg"), [(a, _)]) => "!" + show_interval(names, a, 3)
    _ => show_prec(names, t, prec)
  }
}

///|
/// An element of the interval as a face: `i = i0 && j = i1`.
fn show_faces(names : Array[String], t : Tm) -> String {
  match flatten_app(t) {
    (Global("%imin"), [(a, _), (b, _)]) => {
      let go = (x : Tm) => {
        let s = show_faces(names, x)
        if flatten_app(x).0 is Global("%imax") {
          "(" + s + ")"
        } else {
          s
        }
      }
      go(a) + " && " + go(b)
    }
    (Global("%imax"), [(a, _), (b, _)]) =>
      show_faces(names, a) + " || " + show_faces(names, b)
    (Global("%ineg"), [(a, _)]) => show_prec(names, a, 3) + " = i0"
    (Global("%i0"), []) => "never"
    (Global("%i1"), []) => "always"
    _ => show_prec(names, t, 3) + " = i1"
  }
}

///|
/// The clauses of a system: faces and their terms, functions of a proof.
fn system_clauses(t : Tm) -> Array[(Tm, Tm)]? {
  let out : Array[(Tm, Tm)] = []
  let mut t = t
  while true {
    match flatten_app(t) {
      (Global("%sys"), [(f, _), (u, _), (rest, _)]) => {
        out.push((f, u))
        t = rest
      }
      (Global("%nil"), []) => return Some(out)
      _ => return None
    }
  }
  None
}

///|
fn clause_text(names : Array[String], u : Tm) -> String {
  match u {
    Lam(_, _, _, b) => show_prec(push1(names, "_"), b, 0)
    _ => show_prec(names, u, 0)
  }
}

///|
fn show_system(names : Array[String], t : Tm) -> String {
  match system_clauses(t) {
    Some(cls) =>
      "[" +
      cls
      .map(c => show_faces(names, c.0) + " => " + clause_text(names, c.1))
      .join(", ") +
      "]"
    None => {
      let (_, args) = flatten_app(t)
      "[" +
      show_faces(names, args[0].0) +
      " => " +
      clause_text(names, args[1].0) +
      ", .." +
      show_prec(names, args[2].0, 3) +
      "]"
    }
  }
}

///|
fn glue_clauses(names : Array[String], t : Tm, e : Tm) -> String? {
  match (system_clauses(t), system_clauses(e)) {
    (Some(ts), Some(es)) if ts.length() == es.length() => {
      let out : Array[String] = []
      for k = 0; k < ts.length(); k = k + 1 {
        out.push(
          show_faces(names, ts[k].0) +
          " => (" +
          clause_text(names, ts[k].1) +
          ", " +
          clause_text(names, es[k].1) +
          ")",
        )
      }
      Some("[" + out.join(", ") + "]")
    }
    _ => None
  }
}

///|
/// An eliminator (see cubical_match.mbt) as a match.
fn show_case(names : Array[String], n : String, args : Array[Tm]) -> String? {
  let ci = match case_infos.get(n) {
    Some(ci) if args.length() >= ci.arity => ci
    _ => return None
  }
  let xpos = ci.arity - ci.ndeps - 1
  let nb = ci.cons.length()
  let first = 1 + ci.ndeps
  let arms : Array[String] = []
  for k = 0; k < nb; k = k + 1 {
    let c = ci.cons[k]
    let mut ns = names
    let mut b = args[first + k]
    let shown : Array[String] = []
    let own = telescope(c).nargs
    let outer = ci.nvars + 1 + ci.ndeps
    for j = 0; j < outer + own; j = j + 1 {
      match b {
        Lam(x, _, _, b2) => {
          let y = fresh_name(ns, x)
          if j >= outer {
            shown.push(y)
          }
          ns = push1(ns, y)
          b = b2
        }
        _ => ()
      }
    }
    let lhs = if shown.is_empty() {
      short_name(c)
    } else {
      short_name(c) + "(" + shown.join(", ") + ")"
    }
    arms.push(lhs + " => " + show_prec(ns, b, 0))
  }
  let s = "match " +
    show_prec(names, args[xpos], 3) +
    " { " +
    arms.join("; ") +
    " }"
  if args.length() > ci.arity {
    Some(
      s +
      "(" +
      args[ci.arity:].to_owned().map(a => show_prec(names, a, 0)).join(", ") +
      ")",
    )
  } else {
    Some(s)
  }
}

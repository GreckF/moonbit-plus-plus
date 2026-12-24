///|
/// `ptr_deq(a, b)`: when are two values equal because they are the same
/// object? A compiled value does not say everything that it is: erased
/// fields are missing, all types are one value, and a function does not have
/// its erased arguments. `MkTag[1]` and `MkTag[2]` are then the same object,
/// but they are not equal: the answer for them is `Unknown`, as for the
/// values whose type is only known when the program runs.

///|
let whole_types : Array[String] = [
  "Int", "UInt", "Int64", "UInt64", "BigInt", "Byte", "Nat", "Bool", "Char", "String",
  "Unit", "Json",
]

///|
/// Does a compiled value of the type `ty` say everything that the value is?
/// `known` says which variables are types that do; `seen`: the datatypes that
/// are being asked about, with a sign for each parameter that says whether it
/// does.
fn Gen::says_all(
  self : Gen,
  ty : @tt.Tm,
  known : Array[Bool],
  seen : Array[String],
) -> Bool {
  let (h, args) = flatten_app(ty)
  match h {
    Var(ix) => {
      let l = known.length() - 1 - ix
      args.is_empty() && l >= 0 && known[l]
    }
    Global(d) if whole_types.contains(d) => true
    // (it is mutable: one object is one array)
    Global("Array") => true
    Global(d) => {
      guard @tt.data_info(d) is Some(di) && !di.builtin && !di.is_trait else {
        return false
      }
      // the parameters that are types (the other ones, and the indices, are
      // the same in the two values)
      guard @tt.globals.get(d) is Some(g) else { return false }
      let mut t = g.ty
      let params : Array[Bool] = []
      for k = 0; k < di.nparams; k = k + 1 {
        guard t is Pi(_, _, _, a, b) else { return false }
        params.push(
          a is (U(_) | PropU) &&
          k < args.length() &&
          self.says_all(args[k], known, seen),
        )
        t = b
      }
      let key = d + params.map(p => if p { "+" } else { "-" }).join("")
      if seen.contains(key) {
        return true
      }
      seen.push(key)
      di.cons.iter().all(c => self.con_says_all(c, params, seen))
    }
    _ => false
  }
}

///|
fn Gen::con_says_all(
  self : Gen,
  c : String,
  params : Array[Bool],
  seen : Array[String],
) -> Bool {
  guard (@tt.con_info(c), @tt.globals.get(c)) is (Some(ci), Some(g)) else {
    return false
  }
  let known = params.copy()
  let mut t = g.ty
  for k = 0; k < ci.nparams + ci.nargs; k = k + 1 {
    guard t is Pi(_, _, _, a, b) else { return false }
    if k >= ci.nparams {
      // (proofs are equal, but in cubical type theory)
      let proof = !kan.val &&
        flatten_app(a).0 is Global(p) &&
        @tt.data_info(p) is Some({ is_prop: true, .. })
      if !proof &&
        (
          self.er.con_erased(c, k - ci.nparams) ||
          !self.says_all(a, known, seen)
        ) {
        return false
      }
      known.push(false)
    }
    t = b
  }
  true
}

///|
/// Is `t` a call of `ptr_deq` on values that say all that they are?
fn Gen::ptr_deq_known(self : Gen, args : Array[@tt.Tm]) -> Bool {
  args.length() > 0 && self.says_all(args[0], [], [])
}

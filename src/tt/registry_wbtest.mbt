///|
test "the per-check state registers its own reset" {
  // The compiler drops globals that no code reachable from the test uses, so
  // make the whole checker reachable first.
  check_program("registry.mbtpp", "fn main() -> Unit { }") catch {
    _ => ()
  }
  // the globals that are declared with the `@percheck` constructors
  assert_eq(@percheck.count(), 132)
}

///|
test "reset_all empties the per-check state" {
  metas.push({ sol: None, lax: false, })
  raises_cache.set("f", true)
  effect_decls.set("E", [])
  st.fresh = 7
  lifted_count.val = 3
  @percheck.reset_all()
  assert_eq(metas.length(), 0)
  assert_eq(raises_cache.length(), 0)
  assert_eq(effect_decls.contains("E"), false)
  assert_eq(effect_decls.contains("%Exn"), true)
  assert_eq(st.fresh, 0)
  assert_eq(lifted_count.val, 0)
}

///|
test "termination of the Prelude" {
  // These functions of the Prelude recurse on numbers: they were reviewed
  // (each call has a smaller argument). A new one has to be, too.
  for ext in ["", ", cubical", ", set-level-cubical"] {
    check_program("t.mbtpp", "#extension(termination" + ext + ")\nfn main { }") catch {
      CheckError(msg) => fail(msg)
    }
    let names = not_structural.keys().to_array()
    names.sort()
    assert_eq(
      names.join(" "),
      "Nat::gcd Nat::log2 int_to_nat nat_bitwise Nat::of_bigint",
    )
  }
}

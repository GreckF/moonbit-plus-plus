///|
test "a memo is forgotten when what it depends on changes" {
  check_program(
    "sharing.mbtpp",
    (
      #|fn pred(n : Nat) -> Nat {
      #|  match n {
      #|    Z => Z
      #|    S(m) => m
      #|  }
      #|}
      #|
      #|let two : Nat = S(S(Z))
      #|
      #|fn main() -> Unit { }
    ),
  )
  let m = new_meta()
  let two = v_global("two", [])
  let call = v_global("pred", [(VFlex(m, []), Expl)])
  // stuck on the meta, and remembered as such
  assert_true(force(call) is VGlobal("pred", _, ..))
  assert_true(memo_of(call) is Stuck(_))
  // the meta is solved: the call computes
  let snap = snapshot_metas()
  solve_meta(m, two)
  assert_true(force(call) is VCon("Nat::S", _))
  assert_true(memo_of(call) is Whnf(_, _))
  assert_true(physical_equal(force(call), force(call)))
  // the solution is taken back: the call is stuck again
  restore_metas(snap)
  assert_true(force(call) is VGlobal("pred", _, ..))
  // a constant has one value
  assert_true(
    physical_equal(force(v_global("two", [])), force(v_global("two", []))),
  )
}

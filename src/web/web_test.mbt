///|
let proof_src : String =
  #|lemma refl_all : forall n : Nat, n === n = proof {
  #|  intros n
  #|  rfl
  #|}
  #|
  #|fn main {
  #|  let x = 1
  #|  println(x)
  #|}
  #|

///|
test "types and goals at a position" {
  inspect(@web.check(proof_src), content="ok")
  inspect(@web.type_at(8, 11), content="x : Int")
  inspect(@web.type_at(6, 1), content="")
  inspect(@web.goals_at(1), content="⊢ (n : Nat) -> n === n")
  inspect(
    @web.goals_at(2),
    content=(
      #|n : Nat
      #|⊢ n === n
    ),
  )
  inspect(@web.goals_at(3), content="done")
  inspect(@web.goals_at(4), content="done")
  inspect(@web.goals_at(7), content="")
}

///|
test "goals before a failed tactic" {
  let src =
    #|lemma wrong : forall n : Nat, n === S(n) = proof {
    #|  intros n
    #|  rfl
    #|}
    #|
  inspect(@web.check(src) == "ok", content="false")
  inspect(
    @web.goals_at(3),
    content=(
      #|failed
      #|n : Nat
      #|⊢ n === S(n)
    ),
  )
}

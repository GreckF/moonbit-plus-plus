///|
/// Errors as values of the logic (see src/tt/raise.mbt).

///|
test "errors are values of the logic" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma head_nil() -> head(Nil) === raise Empty { Refl }
        #|lemma head_cons(x : Int, xs : List[Int]) -> head(Cons(x, xs)) === x { Refl }
        #|lemma caught() -> (try { head(Nil); true } catch { _ => false }) === false { Refl }
        #|lemma not_raised(x : Int, xs : List[Int]) ->
        #|  (try { head(Cons(x, xs)); true } catch { _ => false }) === true { Refl }
        #|lemma passed_on() -> (try { head(Nil) } catch { Other => 0 }) === raise Empty { Refl }
        #|lemma propagates() -> const0(head(Nil)) + 1 === raise Empty { Refl }
        #|lemma in_match() -> (match head(Nil) { _ => 0 }) === raise Empty { Refl }
        #|lemma sym() -> (raise Empty) === head(Nil) { Id::sym(head_nil()) }
        #|lemma variables_are_values(x : Int) -> const0(x) === 0 { Refl }
        #|enum Void {}
        #|lemma not_a_value(p : head(Nil) === 0) -> Void { match p {} }
      ),
    ),
    content=(
      #|ok
    ),
  )
}

///|
test "a call on an argument that may raise is not unfolded" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma bad(xs : List[Int]) -> const0(head(xs)) === 0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:55: error: type mismatch
      #|  expected: const0(head(xs)) === 0
      #|  actual:   ?870(xs) === ?870(xs)
    ),
  )
}

///|
test "an error is not a value" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma bad() -> head(Nil) === 0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:34: error: type mismatch
      #|  expected: head(Nil) === 0
      #|  actual:   ?871(_) === ?871(_)
    ),
  )
}

///|
test "errors are compared" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma bad() -> head(Nil) === raise Other { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:44: error: type mismatch
      #|  expected: head(Nil) === (raise Other)
      #|  actual:   ?871(_) === ?871(_)
    ),
  )
}

///|
test "a lambda does not catch the error of its argument" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma bad() -> ((x : Int) => 0)(head(Nil)) === 0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:52: error: type mismatch
      #|  expected: (raise Empty) === 0
      #|  actual:   ?873(_) === ?873(_)
    ),
  )
}

///|
test "a match does not catch the error of its scrutinee" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma bad() -> (match head(Nil) { _ => 0 }) === 0 { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:53: error: type mismatch
      #|  expected: (raise Empty) === 0
      #|  actual:   ?872(_) === ?872(_)
    ),
  )
}

///|
test "the implicit arguments of a lemma are values" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma zero[n : Int]() -> const0(n) === 0 { Refl }
        #|lemma bad() -> const0(head(Nil)) === 0 { zero() }
      ),
    ),
    content=(
      #|t.mbtpp:11:46: error: type mismatch
      #|  expected: const0(head(Nil)) === 0
      #|  actual:   const0(?872(_)) === 0
    ),
  )
}

///|
test "a function that returns a proof cannot raise" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|fn bad() -> 1 === 1 raise Empty { Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:27: error: a function that returns a proof cannot raise errors (proofs are erased at run time)
    ),
  )
}

///|
test "a proof cannot call a function that raises" {
  inspect(
    check(
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|lemma bad() -> head(Nil) === head(Nil) { let _ = head(Nil); Refl }
      ),
    ),
    content=(
      #|t.mbtpp:10:54: error: this call may raise an error; use it inside `try` or in a function declared with `raise`
    ),
  )
}

///|
test "at run time, the error of the argument comes first" {
  inspect(
    @mbtpp.run_source(
      "t.mbtpp",
      (
        #|suberror Empty
        #|suberror Other
        #|fn head(xs : List[Int]) -> Int raise Empty {
        #|  match xs {
        #|    Nil => raise Empty
        #|    Cons(x, _) => x
        #|  }
        #|}
        #|fn const0(x : Int) -> Int { 0 }
        #|fn main {
        #|  println(try { const0(head(Nil)) } catch { Empty => -1 })
        #|  println(try { const0(head(Cons(1, Nil))) } catch { Empty => -1 })
        #|}
      ),
    ),
    content=(
      #|-1
      #|0
      #|
    ),
  )
}

///|
test "the raise analysis is not remembered between checks" {
  let raising =
    #|suberror E
    #|fn fN(x : Int) -> Int raise E { if x == 0 { raise E } else { x } }
    #|fn const0(x : Int) -> Int { 0 }
    #|lemma l(x : Int) -> const0(fN(x)) === 0 { Refl }
  let pure_ =
    #|fn fN(x : Int) -> Int { if x == 0 { 1 } else { x } }
    #|fn const0(x : Int) -> Int { 0 }
    #|lemma l(x : Int) -> const0(fN(x)) === 0 { Refl }
  // a function of the same name is pure in one program and raises in another
  let a = check(raising.replace_all(old="fN", new="fa"))
  inspect(a.contains("type mismatch"), content="true")
  inspect(check(pure_.replace_all(old="fN", new="fb")), content="ok")
  let c = check(raising.replace_all(old="fN", new="fb"))
  inspect(c.contains("type mismatch"), content="true")
}

///|
/// Every error that a function may raise is one that it declares.
test "the types of errors are checked" {
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn main { println(try f1() catch { E1 => 1
        #| E1b(n) => n }) }
      ),
    ),
    content=(
      #|1
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn g() -> Int raise E2 { try { f1() + f2() } catch { E1 => 1
        #| E1b(n) => n } }
        #|fn main { println(try g() catch { E2 => 7 }) }
      ),
    ),
    content=(
      #|1
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn call(k : () -> Int raise) -> Int { try k() catch { _ => 9 } }
        #|fn main { println(call(f1)); println(call(() => f2())); println(call(() => 3))
        #| let h : H = { run: div }
        #| println(try? (h.run)(1, 0))
        #| let k : H = { run: pick(true) }
        #| println(try? (k.run)(4, 2)) }
        #|struct H { run : (Int, Int) -> Int raise }
        #|fn div(a : Int, b : Int) -> Int raise E2 { if b == 0 { raise E2 } else { a / b } }
        #|fn pick(b : Bool) -> (Int, Int) -> Int raise E2 { if b { div } else { (x, y) => x } }
      ),
    ),
    content=(
      #|9
      #|9
      #|3
      #|Err(E2)
      #|Ok(2)
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn main { let h = () => { try f1() catch { E1 => 1 } }
        #| println(try h() catch { _ => 4 }) }
      ),
    ),
    content=(
      #|1
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn main { println(try? f1())
        #| println(try (try f2() catch { E1 => 1 }) catch { E2 => 5 })
        #| println(try f1() catch { E1 => 1
        #|  e => 2 } noraise { x => x }) }
      ),
    ),
    content=(
      #|Err(E1)
      #|5
      #|1
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn[E] run(k : () -> Int raise E) -> Int raise E { k() }
        #|fn main { println(try run(f2) catch { E2 => 6 }) }
      ),
    ),
    content=(
      #|6
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn[A] each(xs : List[Int], k : (Int) -> A) -> Unit { match xs { Nil => ()
        #| Cons(x, r) => { ignore(k(x)); each(r, k) } } }
        #|fn main { println(try { each(Cons(1, Nil), x => if x > 0 { raise E2 } else { x }); 0 } catch { E2 => 8 }) }
      ),
    ),
    content=(
      #|8
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn re() -> Int raise { try f1() catch { e => raise e } }
        #|fn re1() -> Int raise E1 { try f1() catch { E1 => raise E1b(3)
        #|  E1b(n) => n } }
        #|fn main { println(try? re()); println(try? re1()) }
      ),
    ),
    content=(
      #|Err(E1)
      #|Err(E1b(3))
      #|
    ),
  )
  inspect(
    check(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn main { println(try f1() catch { E1 => 1 }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:19: error: this `try` does not catch every error of type E1, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    check(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn main { println(try fe() catch { E1 => 1
        #| E1b(n) => n
        #| E2 => 3 }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:19: error: this `try` does not catch every error of type Error, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    check(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn g() -> Int raise E1 { try { f1() + f2() } catch { E1 => 1
        #| E1b(n) => n } }
        #|fn main { }
      ),
    ),
    content=(
      #|t.mbtpp:6:26: error: this may raise an error of type E2, but the function is declared with `raise E1`
    ),
  )
  inspect(
    check(
      (
        #|suberror E1 { E1; E1b(Int) }
        #|suberror E2 { E2 }
        #|fn f1() -> Int raise E1 { raise E1 }
        #|fn f2() -> Int raise E2 { raise E2 }
        #|fn fe() -> Int raise { f1() + f2() }
        #|fn main { println(try f1() catch { E1b(n) if n > 0 => 1
        #| E1 => 2 }) }
      ),
    ),
    content=(
      #|t.mbtpp:6:19: error: this `try` does not catch every error of type E1, and the function is not declared with `raise`
      #|hint: `_ => ..` catches the other errors
    ),
  )
  inspect(
    check(
      (
        #|suberror E1 { E1 }
        #|suberror E2 { E2 }
        #|fn f() -> Int raise E1 { raise E2 }
      ),
    ),
    content=(
      #|t.mbtpp:3:26: error: this may raise an error of type E2, but the function is declared with `raise E1`
    ),
  )
}

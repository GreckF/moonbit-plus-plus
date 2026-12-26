///|
/// Behaviour of the MoonBit syntax: each program prints what MoonBit would.
fn run(src : String) -> String {
  @mbtpp.run_source("t.mbtpp", src)
}

///|
/// Run the `test` blocks of a program: one line per test.
fn run_tests(src : String) -> String {
  @parser.test_names.clear()
  @tt.check_program("t.mbtpp", src) catch {
    @tt.CheckError(msg) => return msg
  }
  let out : Array[String] = []
  for name, display in @parser.test_names {
    let res = try {
      @interp.run_global(name, _ => ())
      "ok"
    } catch {
      @interp.RunError(msg) => "failed: " + msg
    }
    out.push(display + ": " + res)
  }
  out.join("\n")
}

///|
test "guards are tried in order and fall through" {
  inspect(
    run(
      (
        #|fn f(n : Int) -> String {
        #|  match n {
        #|    x if x > 10 => "big"
        #|    x if x > 5 => "medium"
        #|    0 => "zero"
        #|    _ => "small"
        #|  }
        #|}
        #|fn main { println(f(11) + " " + f(6) + " " + f(0) + " " + f(3)) }
      ),
    ),
    content="big medium zero small\n",
  )
}

///|
test "nested or-patterns bind in every alternative" {
  inspect(
    run(
      (
        #|enum E { A(Int); B(Int); C }
        #|fn f(o : Option[E]) -> Int {
        #|  match o {
        #|    Some(A(x) | B(x)) => x
        #|    Some(C) | None => -1
        #|  }
        #|}
        #|fn main { println("\{f(Some(A(1)))} \{f(Some(B(2)))} \{f(Some(C))} \{f(None)}") }
      ),
    ),
    content="1 2 -1 -1\n",
  )
}

///|
test "is binds only where the test succeeded" {
  inspect(
    run(
      (
        #|fn f(a : Option[Int], b : Option[Int]) -> Int {
        #|  if a is Some(x) && b is Some(y) && x < y { y - x } else { 0 }
        #|}
        #|fn main { println("\{f(Some(1), Some(5))} \{f(Some(5), Some(1))} \{f(None, Some(1))}") }
      ),
    ),
    content="4 0 0\n",
  )
}

///|
test "guard keeps the bindings for the rest of the block" {
  inspect(
    run(
      (
        #|fn second(xs : List[Int]) -> Int {
        #|  guard xs is Cons(_, rest) else { return -1 }
        #|  guard rest is Cons(y, _) else { return -2 }
        #|  y
        #|}
        #|fn main { println("\{second(Nil)} \{second(Cons(1, Nil))} \{second(Cons(1, Cons(2, Nil)))}") }
      ),
    ),
    content="-1 -2 2\n",
  )
}

///|
test "noraise only runs without an error, and its errors are not caught" {
  inspect(
    run(
      (
        #|suberror E { E(Int) }
        #|fn g(n : Int) -> Int raise E { if n < 0 { raise E(n) }; n }
        #|fn f(n : Int) -> Int raise E {
        #|  try g(n) catch { E(k) => k * 10 } noraise { v => if v == 7 { raise E(99) } else { v + 1 } }
        #|}
        #|fn main {
        #|  println(try { f(1) } catch { E(k) => -k })
        #|  println(try { f(-2) } catch { E(k) => -k })
        #|  println(try { f(7) } catch { E(k) => -k })
        #|}
      ),
    ),
    content="2\n-20\n-99\n",
  )
}

///|
test "labelled continue goes on with the outer loop" {
  inspect(
    run(
      (
        #|fn main {
        #|  let out : Array[String] = []
        #|  outer~: for i = 0; i < 3; i = i + 1 {
        #|    for j = 0; j < 3; j = j + 1 {
        #|      if j > i { continue outer~ }
        #|      out.push("\{i}\{j}")
        #|    }
        #|  }
        #|  println(out)
        #|}
      ),
    ),
    content="[00, 10, 11, 20, 21, 22]\n",
  )
}

///|
test "break with a value from a nested loop, through a label" {
  inspect(
    run(
      (
        #|fn find(n : Int) -> (Int, Int) {
        #|  outer~: for i = 1; i < n; i = i + 1 {
        #|    for j = i; j < n; j = j + 1 {
        #|      if i * j == 12 { break outer~ (i, j) }
        #|    }
        #|  } nobreak {
        #|    (0, 0)
        #|  }
        #|}
        #|fn main {
        #|  let (a, b) = find(10)
        #|  let (c, d) = find(3)
        #|  println("\{a} \{b} \{c} \{d}")
        #|}
      ),
    ),
    content="2 6 0 0\n",
  )
}

///|
test "loop with guards and several values" {
  inspect(
    run(
      (
        #|fn gcd(a : Int, b : Int) -> Int {
        #|  loop a, b {
        #|    x, 0 => x
        #|    x, y if x < y => continue y, x
        #|    x, y => continue y, x % y
        #|  }
        #|}
        #|fn main { println("\{gcd(12, 18)} \{gcd(7, 5)} \{gcd(0, 4)}") }
      ),
    ),
    content="6 1 4\n",
  )
}

///|
test "defers run in reverse order, also on errors" {
  inspect(
    run(
      (
        #|fn f(fail : Bool) -> Int raise Failure {
        #|  defer println("first")
        #|  defer println("second")
        #|  if fail { raise Failure("boom") }
        #|  1
        #|}
        #|fn main {
        #|  println(try { f(false) } catch { _ => 0 })
        #|  println(try { f(true) } catch { _ => 0 })
        #|}
      ),
    ),
    content="second\nfirst\n1\nsecond\nfirst\n0\n",
  )
}

///|
test "a recursive local function sees the variables around it" {
  inspect(
    run(
      (
        #|fn powers(base : Int, n : Int) -> List[Int] {
        #|  fn go(k : Int, acc : Int) -> List[Int] {
        #|    if k == n { Nil } else { Cons(acc, go(k + 1, acc * base)) }
        #|  }
        #|  go(0, 1)
        #|}
        #|fn main { println(powers(3, 4)) }
      ),
    ),
    content="Cons(1, Cons(3, Cons(9, Cons(27, Nil))))\n",
  )
}

///|
test "array patterns: exact length, rest and suffix" {
  inspect(
    run(
      (
        #|fn f(xs : Array[Int]) -> String {
        #|  match xs {
        #|    [] => "empty"
        #|    [_] => "one"
        #|    [a, b] => "two \{a + b}"
        #|    [first, .. middle, last] => "\{first}..\{last} (\{middle.length()} inside)"
        #|  }
        #|}
        #|fn main {
        #|  println(f([]))
        #|  println(f([1]))
        #|  println(f([1, 2]))
        #|  println(f([1, 2, 3, 4]))
        #|}
      ),
    ),
    content="empty\none\ntwo 3\n1..4 (2 inside)\n",
  )
}

///|
test "array patterns on strings" {
  inspect(
    run(
      (
        #|fn f(s : String) -> String {
        #|  match s {
        #|    ['#', .. rest] => "comment: " + rest
        #|    [] => "empty"
        #|    _ => "other"
        #|  }
        #|}
        #|fn main { println(f("#hi")); println(f("")); println(f("x")) }
      ),
    ),
    content="comment: hi\nempty\nother\n",
  )
}

///|
test "range patterns: bounds included or not" {
  inspect(
    run(
      (
        #|fn f(n : Int) -> String {
        #|  match n {
        #|    _..<0 => "neg"
        #|    0..<10 => "digit"
        #|    10..=10 => "ten"
        #|    _ => "big"
        #|  }
        #|}
        #|fn main { println(f(-1) + f(0) + f(9) + f(10) + f(11)) }
      ),
    ),
    content="negdigitdigittenbig\n",
  )
}

///|
test "mutable fields are shared, updates copy them" {
  inspect(
    run(
      (
        #|struct Cell { mut v : Int; tag : String }
        #|fn bump(c : Cell) -> Unit { c.v += 1 }
        #|fn main {
        #|  let a = { v: 0, tag: "a" }
        #|  let b = a
        #|  bump(a)
        #|  bump(b)
        #|  let c = { ..a, tag: "c" }
        #|  bump(c)
        #|  println("\{a.v} \{b.v} \{c.v} \{c.tag}")
        #|}
      ),
    ),
    content="2 2 3 c\n",
  )
}

///|
test "tuple structs and newtypes" {
  inspect(
    run(
      (
        #|struct Pair(Int, String)
        #|type Id Int
        #|fn swap_id(p : Pair) -> Id { Id(p.0 + 1) }
        #|fn main {
        #|  let p = Pair(41, "x")
        #|  match p { Pair(n, s) => println(s + n.to_string()) }
        #|  println(swap_id(p).0)
        #|}
      ),
    ),
    content="x41\n42\n",
  )
}

///|
test "labelled constructor fields in any order" {
  inspect(
    run(
      (
        #|enum Shape { Rect(w~ : Int, h~ : Int) }
        #|fn area(s : Shape) -> Int { match s { Rect(h~, w~) => w * h } }
        #|fn wide(s : Shape) -> Bool { match s { Rect(w=10, ..) => true; _ => false } }
        #|fn main {
        #|  println(area(Rect(h=2, w=3)))
        #|  println("\{wide(Rect(w=10, h=1))} \{wide(Rect(w=9, h=1))}")
        #|}
      ),
    ),
    content="6\ntrue false\n",
  )
}

///|
test "default methods can be overridden" {
  inspect(
    run(
      (
        #|trait Greet { name(Self) -> String; hello(Self) -> String = _ }
        #|impl Greet with hello(self) { "hello " + self.name() }
        #|impl Greet for Int with name(self) { "n" + self.to_string() }
        #|impl Greet for Bool with name(_) { "b" }
        #|impl Greet for Bool with hello(_) { "hi" }
        #|fn main { println((1).hello() + ", " + true.hello()) }
      ),
    ),
    content="hello n1, hi\n",
  )
}

///|
test "numbers wrap around like MoonBit's" {
  inspect(
    run(
      (
        #|fn main {
        #|  println(0U - 1U)
        #|  println(9223372036854775807L + 1L)
        #|  println((255).to_byte() + (1).to_byte())
        #|  println(18446744073709551615UL + 1UL)
        #|  println(-7L / 2L)
        #|  println(-7L % 2L)
        #|  println(1L << 40)
        #|}
      ),
    ),
    content="4294967295\n-9223372036854775808\nb'\\x00'\n0\n-3\n-1\n1099511627776\n",
  )
}

///|
test "conversions between numeric types" {
  inspect(
    run(
      (
        #|fn main {
        #|  println((-1).to_uint())
        #|  println((300).to_byte().to_int())
        #|  println((1L << 33).to_int())
        #|  println((7).to_float().to_double() / 2.0)
        #|  println(b'A'.to_int())
        #|}
      ),
    ),
    content="4294967295\n44\n0\n3.5\n65\n",
  )
}

///|
test "maps keep the order of their keys" {
  inspect(
    run(
      (
        #|fn main {
        #|  let m = { "b": 1, "a": 2 }
        #|  m["c"] = 3
        #|  m["b"] = 10
        #|  m.remove("a")
        #|  println(m)
        #|  println("\{m.length()} \{m.contains("a")} \{m.get("c")}")
        #|  let keys : Array[String] = []
        #|  for k, v in m { keys.push(k + v.to_string()) }
        #|  println(keys)
        #|  let empty : Map[Int, Int] = {}
        #|  println("\{empty.is_empty()} \{empty[1]}")
        #|}
      ),
    ),
    content="{b: 10, c: 3}\n2 false Some(3)\n[b10, c3]\n" + "true None\n",
  )
}

///|
test "multiline strings keep their lines" {
  inspect(
    run(
      (
        #|fn main {
        #|  let n = 2
        #|  let s =
        #|    #|raw \{n} \n
        #|    $|interpolated \{n + 1}
        #|  println(s)
        #|}
      ),
    ),
    content="raw \\{n} \\n\ninterpolated 3\n",
  )
}

///|
test "test blocks: each test runs on its own" {
  inspect(
    run_tests(
      (
        #|fn inc(x : Int) -> Int { x + 1 }
        #|test "passes" { assert_eq(inc(1), 2) }
        #|test "fails" { assert_eq(inc(1), 3) }
        #|test "raises" { assert_true(inc(0) == 0) }
        #|test "not equal" { assert_not_eq(inc(1), 3) }
      ),
    ),
    content=(
      #|passes: ok
      #|fails: failed: uncaught error: Failure("`2 == 3`")
      #|raises: failed: uncaught error: Failure("`true` expected")
      #|not equal: ok
    ),
  )
}

///|
test "functions with loops compute in types" {
  inspect(
    @mbtpp.check_source(
      "t.mbtpp",
      (
        #|fn fact(n : Int) -> Int {
        #|  let mut acc = 1
        #|  for i = 2; i <= n; i = i + 1 { acc = acc * i }
        #|  acc
        #|}
        #|fn first_square_over(n : Int) -> Int {
        #|  loop 1 { k if k * k > n => k; k => continue k + 1 }
        #|}
        #|lemma a : fact(5) === 120 = Refl
        #|lemma b : first_square_over(50) === 8 = Refl
        #|fn main { let v : Array[Int] = Array::make(fact(3), 0); println(v.length()) }
      ),
    ),
    content="ok",
  )
}

///|
/// The types of `None` and `Nil` are found by what is done with them, whatever
/// variables are in scope where each is made.
test "the types of variables found later" {
  inspect(
    run(
      (
        #|fn f(xs : List[Int]) -> Int { loop xs, 0 { Cons(x, r), s => continue r, s + x; Nil, s => s } }
        #|fn main { println(f(Cons(1, Cons(2, Nil)))) }
      ),
    ),
    content=(
      #|3
      #|
    ),
  )
  inspect(
    run(
      (
        #|fn rev(xs : List[Int]) -> List[Int] { loop xs, Nil { Nil, acc => acc; Cons(x, r), acc => continue r, Cons(x, acc) } }
        #|fn main { println(rev(Cons(1, Cons(2, Nil)))) }
      ),
    ),
    content=(
      #|Cons(2, Cons(1, Nil))
      #|
    ),
  )
  inspect(
    run(
      (
        #|fn main { let mut r = None; let mut s = None; r = s; s = Some(3); println(r is None) }
      ),
    ),
    content=(
      #|true
      #|
    ),
  )
}

///|
test "floating-point patterns" {
  inspect(
    run(
      (
        #|fn f(x : Double) -> String {
        #|  match x {
        #|    2.5 => "a"
        #|    -0.5 => "b"
        #|    _ => "c"
        #|  }
        #|}
        #|fn main { println(f(2.5) + f(-0.5) + f(0.5)) }
      ),
    ),
    content=(
      #|abc
      #|
    ),
  )
}

///|
test "code and unfolding between brackets in a condition" {
  inspect(
    run(
      (
        #|fn f(b : Bool) -> Int { if (code { b }).run() { 1 } else { 2 } }
        #|fn main { println((f(true), g(false))) }
        #|fn g(b : Bool) -> Int { match (code { b }, [code { 1 }]) { (c, _) => if c.run() { 3 } else { 4 } } }
      ),
    ),
    content=(
      #|(1, 4)
      #|
    ),
  )
}

///|
/// A loop that is left for an outer one has no value, and its `nobreak` block does
/// not run.
test "labels of loops in loops with a value" {
  inspect(
    run(
      (
        #|fn trace(s : String) -> Unit { println(s) }
        #|fn main {
        #|  out~: for i in 0..<3 {
        #|    let v = for j = 0; j < 2; j = j + 1 {
        #|      if i == 0 { continue out~ }
        #|      if j == 1 { break 5 }
        #|      if i == 2 && j == 0 { break out~ }
        #|    } nobreak { trace("no break"); 0 }
        #|    println("v \{v}")
        #|  } nobreak { println("never") }
        #|  // three levels
        #|  let r = { out~: for i in 0..<5 {
        #|    let a = { mid~: for j in 0..<5 {
        #|      let b = for k in 0..<5 {
        #|        if k == 3 { break k * 10 }
        #|        if j == 2 && i == 1 { break out~ i * 100 + j }
        #|        if j == 3 { continue out~ }
        #|        if k == 1 && j == 1 { continue mid~ }
        #|      } nobreak { trace("inner nobreak"); 1 }
        #|      println("b \{b}")
        #|    } nobreak { trace("mid nobreak"); 7 } }
        #|    println("a \{a}")
        #|  } nobreak { -1 } }
        #|  println(r)
        #|  // `loop` inside
        #|  let s = { out~: for i in 0..<4 {
        #|    let t = loop i {
        #|      0 => continue out~
        #|      1 => break 11
        #|      2 => 22
        #|      n => break out~ n
        #|    }
        #|    println("t \{t}")
        #|  } nobreak { 0 } }
        #|  println(s)
        #|  // a while with a value
        #|  let mut o : Option[Int] = Some(3)
        #|  let w = while o is Some(n) { if n == 1 { break "one" }; o = Some(n - 1) } nobreak { "none" }
        #|  println(w)
        #|  out~: while true {
        #|    println({ let z = for i in 0..<3 { if i == 2 { break out~ } }; z })
        #|  }
        #|  out~: for i in 0..<2 { for j in 0..<2 { for k in 0..<2 { if k == 1 { continue out~ }; println("\{i}\{j}\{k}") } } }
        #|  println(1 + { for i in 0..<3 { if i == 1 { break i } } nobreak { 4 } })
        #|}
      ),
    ),
    content=(
      #|v 5
      #|b 30
      #|b 30
      #|b 30
      #|102
      #|t 11
      #|t 22
      #|3
      #|one
      #|000
      #|100
      #|2
      #|
    ),
  )
}

///|
test "`continue` with the next values of the variables of a `for`" {
  inspect(
    run(
      (
        #|fn g(n : Int) -> Int { n * 2 }
        #|fn main {
        #|  let r = out~: for i in 0..<5 {
        #|    for j in 0..<5 { if i * j == 6 { break out~ i } }
        #|  } nobreak { 9 }
        #|  println(r)
        #|  let u = l~: for i = 0; i < 6; i = i + 1 { if i == 4 { break l~ i } } nobreak { 0 }; println(g(u))
        #|  let s = l~: loop 5, 0 { 0, acc => acc; k, acc => { for i in 0..<9 { if i > 2 { continue l~ k - 1, acc + k } }; -1 } }
        #|  println(s)
        #|  // `continue` with the next values of the variables
        #|  let out : Array[(Int, Int)] = []
        #|  for i = 0, j = 10; i < j; i = i + 1 { if i == 2 { continue j - 3, i + 6 }; out.push((i, j)) }
        #|  for p in out { print("\{p.0},\{p.1} ") }; println("")
        #|  let q = for i = 0; i < 9; i = i + 2 { if i == 4 { continue 7 } } nobreak { 100 }
        #|  println(q)
        #|  let fs : Array[() -> Int] = []
        #|  for i = 0; { fs.push(() => i); i < 3 }; i = i + 1 { fs.push(() => i * 10) }
        #|  for f in fs { print("\{f()} ") }; println("")
        #|  for i = 0; ; { if i > 2 { break }; print(i); continue i + 1 }
        #|  println("")
        #|}
      ),
    ),
    content=(
      #|2
      #|8
      #|15
      #|0,10 1,10 7,8 
      #|100
      #|0 0 1 10 2 20 3 
      #|012
      #|
    ),
  )
  inspect(
    run(
      (
        #|fn g(n : Int) -> Int { n * 2 }
        #|fn main {
        #|  let r = out~: for i in 0..<5 {
        #|    for j in 0..<5 { if i * j == 6 { break out~ i } }
        #|  } nobreak { 9 }
        #|  println(r)
        #|  let u = l~: for i = 0; i < 6; i = i + 1 { if i == 4 { break l~ i } } nobreak { 0 }; println(g(u))
        #|  let s = l~: loop 5, 0 { 0, acc => acc; k, acc => { for i in 0..<9 { if i > 2 { continue l~ k - 1, acc + k } }; -1 } }
        #|  println(s)
        #|  // `continue` with the next values of the variables
        #|  let out : Array[(Int, Int)] = []
        #|  for i = 0, j = 10; i < j; i = i + 1 { if i == 2 { continue 1 }; out.push((i, j)) }
        #|  for p in out { print("\{p.0},\{p.1} ") }; println("")
        #|  let q = for i = 0; i < 9; i = i + 2 { if i == 4 { continue 7 } } nobreak { 100 }
        #|  println(q)
        #|  let fs : Array[() -> Int] = []
        #|  for i = 0; { fs.push(() => i); i < 3 }; i = i + 1 { fs.push(() => i * 10) }
        #|  for f in fs { print("\{f()} ") }; println("")
        #|  for i = 0; ; { if i > 2 { break }; print(i); continue i + 1 }
        #|  println("")
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:12:53: error: `continue` with values can only be used in a `loop`, or in a `for` with as many variables
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|fn main {
        #|  // the next value of `i`
        #|  l~: for i = 0; i < 6; i = i + 1 {
        #|    println(i)
        #|    for k in 0..<3 { if k == 1 { continue l~ undefined_name } }
        #|  }
        #|}
      ),
    ),
    content=(
      #|t.mbtpp:6:46: error: unknown name undefined_name
    ),
  )
}

///|
test "a handler in tail position saves the variables" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Ch(Int) -> Int }
        #|effect Dh { ctl Dh(Int) -> Int }
        #|fn f() -> Int!Ch {
        #|  let mut n = 0
        #|  try { n = n + 1; let b = perform Ch(1); n = n + b; let c = perform Dh(n); n * 100 + c } catch { Dh(x) => resume(x + 1) }
        #|}
        #|fn g() -> Int!Ch {
        #|  let mut n = 0
        #|  let r = try { n = n + 1; let b = perform Ch(1); n = n + b; let c = perform Dh(n); n * 100 + c } catch { Dh(x) => resume(x + 1) }
        #|  r
        #|}
        #|fn main {
        #|  println(try { f() } catch { Ch(x) => resume(x) * 1000 + resume(x) })
        #|  println(try { g() } catch { Ch(x) => resume(x) * 1000 + resume(x) })
        #|}
      ),
    ),
    content=(
      #|203203
      #|203203
      #|
    ),
  )
}

///|
test "what a loop computes once, and what its updates see" {
  inspect(
    run(
      (
        #|fn bound(s : String, n : Int) -> Int { println(s); n }
        #|fn main {
        #|  for i = 0, f = () => -1; i < 3; i = i + 1, f = () => i { println(f()) }
        #|  for i = 0, j = 5; i < 3; i = i + 1, j = i { println(j) }
        #|  let mut n = 3
        #|  for i in 0..<n { n = n - 1; println("r\{i}") }
        #|  for i in bound("lo", 1)..=bound("hi", 3) { if i == 2 { continue }; println(i) }
        #|  let a = [1, 2, 3]
        #|  for x in a { if x < 3 { a.push(x + 10) }; println("x\{x}") }
        #|  for k, x in a { println("\{k}y\{x}") }
        #|  let mut s = "abc"
        #|  for c in s { s = s + "d"; println(c) }
        #|  let mut b = [1, 2]
        #|  for x in b { b = [7, 8, 9]; println("b\{x}") }
        #|  let fs : Array[() -> Int] = []
        #|  for i in 0..<a.length() { fs.push(() => i) }
        #|  for f in fs { println(f()) }
        #|  let mut lo = 0
        #|  for i in { lo = 5; lo }..<{ lo = lo + 2; lo } { println(i) }
        #|}
      ),
    ),
    content=(
      #|-1
      #|0
      #|1
      #|5
      #|0
      #|1
      #|r0
      #|r1
      #|r2
      #|lo
      #|hi
      #|1
      #|3
      #|x1
      #|x2
      #|x3
      #|0y1
      #|1y2
      #|2y3
      #|3y11
      #|4y12
      #|a
      #|b
      #|c
      #|b1
      #|b2
      #|0
      #|1
      #|2
      #|3
      #|4
      #|5
      #|6
      #|
    ),
  )
}

///|
test "loops without a condition" {
  inspect(
    run(
      (
        #|fn f(n : Int) -> Int { for i = n; ; i = i * 2 { if i > 100 { break i } } }
        #|fn main {
        #|  println(f(3))
        #|  let x = 0
        #|  println(match x { 1 => Some("a"); _ => None })
        #|  println((if x == 0 { Nil } else { Cons(1, Nil) }).append(Nil))
        #|  println({ let mut k = 0; while true { k = k + 1; if k == 5 { break k * 2 } } })
        #|  println({ out~: for ;; { for j in 0..<9 { if j == 4 { break out~ j } } } })
        #|  let e : Result[Int, String] = Ok(1)
        #|  match e { Ok(_) => println("ok"); Err(m) => println(m.to_upper()) }
        #|}
      ),
    ),
    content=(
      #|192
      #|None
      #|Nil
      #|10
      #|4
      #|ok
      #|
    ),
  )
  inspect(
    run(
      (
        #|fn main {
        #|  let q = for i = 0; ; i = i + 1 { if i > 3 { break i } }
        #|  println(q)
        #|}
      ),
    ),
    content=(
      #|4
      #|
    ),
  )
}

///|
test "the type of a match on a known value" {
  inspect(
    run(
      (
        #|fn main {
        #|  let debug = false
        #|  let r = match debug { true => Some(8); false => None }
        #|  match r { Some(x) => println(x); None => println("none") }
        #|}
      ),
    ),
    content=(
      #|none
      #|
    ),
  )
}

///|
test "a tuple as a parameter" {
  inspect(
    run(
      (
        #|fn f(g : ((Int, Int)) -> Int) -> Int { g((1, 2)) }
        #|fn main { println(f((p : (Int, Int)) => p.0 + p.1)); println(f(p => p.0 * 10 + p.1)) }
      ),
    ),
    content=(
      #|3
      #|12
      #|
    ),
  )
}

///|
test "trait objects in the arguments of a call" {
  inspect(
    run(
      (
        #|trait Tm { go(Self, Int) -> Int }
        #|impl Tm for Int with go(self, x) { self + x }
        #|fn[T : Tm] g1(a : T) -> Int { a.go(1) }
        #|fn main { println(g1({ let o : &Tm = (1 : Int); o.go(2) })) }
      ),
    ),
    content=(
      #|4
      #|
    ),
  )
  inspect(
    run(
      (
        #|fn main {
        #|  println({ let x = later(1); x.length() })
        #|  println({ let y = konst; 3 })
        #|  println({ let y = Cc::Mk(3); 4 })
        #|  println({ let y : T2[Int] = { a: 3 }; 5 })
        #|  println({ let y : (List[Int]) -> Int = (_) => 1; Zz::w(6) })
        #|}
        #|fn later(x : Int) -> Array[Int] { [x, x] }
        #|let konst = [1].length()
        #|enum Cc { Mk(Int) }
        #|struct T2[A] { a : A }
        #|trait Zz { w(Self) -> Int }
        #|impl Zz for Int with w(s) { s }
      ),
    ),
    content=(
      #|2
      #|3
      #|4
      #|5
      #|6
      #|
    ),
  )
}

///|
/// With `ctl` effects they have other versions (tt/ctl.mbt), also where they are
/// not called.
test "functions with effect variables" {
  inspect(
    run(
      (
        #|effect Choose { ctl Choose() -> Bool }
        #|effect Log { Log(Int) -> Unit }
        #|fn main {
        #|  // compose, defined later
        #|  println(try { (compose((_ : Unit) => perform Choose(), (b : Bool) => if b { 1 } else { 2 }))(()) } catch { Choose() => resume(true) * 10 + resume(false) })
        #|  println(try { let m : (List[Int], (Int) -> Bool!Choose) -> List[Bool]!Choose = List::map; m(Cons(1, Nil), _ => perform Choose()) } catch { Choose() => resume(true).append(resume(false)) })
        #|  // a parameter of a struct
        #|  println(try { let b = mkbox(x => if perform Choose() { x } else { 0 - x }); Cons(use_box(b)(3), Cons(use_box(b)(4), Nil)) } catch { Choose() => resume(true).append(resume(false)) })
        #|  println(try { let b = mkbox(x => if perform Choose() { x } else { 0 - x }); Cons(run_box(b, 5), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  // the same function
        #|  println(try { Cons(same(x => if perform Choose() { x } else { 7 })(1), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  // one of two is ctl
        #|  println(try { let (p, q) = both(x => x + 10, x => if perform Choose() { x } else { 0 }); Cons(p(1) * 100 + q(5), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  println(try { let (p, q) = both(x => if perform Choose() { x } else { 0 }, x => x + 10); Cons(p(1) * 100 + q(5), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  // a fixed one and a variable
        #|  println(try { Cons(mixed(x => x + 1), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  println(try { Cons(mixed(x => if perform Choose() { x } else { 0 }), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  // recursion
        #|  println(try { Cons(iter(2, x => if perform Choose() { x + 1 } else { x * 2 })(1), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  println(try { Cons(local(x => if perform Choose() { x + 1 } else { x * 2 }, 2), Nil) } catch { Choose() => resume(true).append(resume(false)) })
        #|  // without effects
        #|  println(compose((x : Int) => x + 1, (x : Int) => x * 2)(4))
        #|  println(iter(3, x => x * 2)(1))
        #|}
        #|fn[A, B, C, e] compose(f : (A) -> B!e, g : (B) -> C!e) -> (A) -> C!e { x => g(f(x)) }
        #|fn[e] mkbox(f : (Int) -> Int!e) -> Box[e] { { run: f } }
        #|struct Box[e] { run : (Int) -> Int!e }
        #|fn[e] use_box(b : Box[e]) -> (Int) -> Int!e { x => (b.run)(x) + 1 }
        #|fn[e] run_box(b : Box[e], x : Int) -> Int!e { use_box(b)(x) }
        #|fn[e] same(f : (Int) -> Int!e) -> (Int) -> Int!e { f }
        #|fn[e1, e2] both(f : (Int) -> Int!e1, g : (Int) -> Int!e2) -> ((Int) -> Int!e1, (Int) -> Int!e2) { (x => f(x) + 1, x => g(x) + 2) }
        #|fn[e] mixed(f : (Int) -> Int!e) -> Int!Choose + e { let a = f(3); if perform Choose() { a } else { a + 100 } }
        #|fn[e] iter(n : Int, f : (Int) -> Int!e) -> (Int) -> Int!e { if n == 0 { x => x } else { x => iter(n - 1, f)(f(x)) } }
        #|fn[e] local(f : (Int) -> Int!e, n : Int) -> Int!e { fn go(k : Int, x : Int) -> Int!e { if k == 0 { x } else { go(k - 1, f(x)) } }; go(n, 1) }
      ),
    ),
    content=(
      #|12
      #|Cons(true, Cons(false, Nil))
      #|Cons(4, Cons(5, Cons(4, Cons(-3, Cons(-2, Cons(5, Cons(-2, Cons(-3, Nil))))))))
      #|Cons(6, Cons(-4, Nil))
      #|Cons(1, Cons(7, Nil))
      #|Cons(1207, Cons(1202, Nil))
      #|Cons(217, Cons(117, Nil))
      #|Cons(4, Cons(104, Nil))
      #|Cons(3, Cons(103, Cons(0, Cons(100, Nil))))
      #|Cons(3, Cons(4, Cons(3, Cons(4, Nil))))
      #|Cons(3, Cons(4, Cons(3, Cons(4, Nil))))
      #|10
      #|8
      #|
    ),
  )
}

///|
/// Every traversal of the syntax tree goes through all the forms of expressions
/// (`Expr::map_parts`).
test "loops and local functions in `noraise` functions and splices" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn main { for i = 0, j = 0; i < 3; i = i + 1, j = i { println("\{i} \{j}") } }
      ),
    ),
    content=(
      #|0 0
      #|1 0
      #|2 1
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn main { for i = 0, j = 0; i < 3; i = i + 1, j = (try { ok(1) } catch { _ => 0 } noraise { _ => i }) { println("\{i} \{j}") } }
      ),
    ),
    content=(
      #|0 0
      #|1 0
      #|2 1
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn main { let fs : Array[() -> Int] = []; for i = 0; (try { ok(1) } catch { _ => false } noraise { _ => { fs.push(() => i); i < 3 } }); i = i + 1 { }; for f in fs { println(f()) } }
      ),
    ),
    content=(
      #|0
      #|1
      #|2
      #|3
      #|
    ),
  )
  inspect(
    run(
      (
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn main { fn go(n : Nat) -> Int { match n { Z => 0; S(k) => try { ok(1) } catch { _ => 0 } noraise { v => v + go(k) } } }; println(go(3)) }
      ),
    ),
    content=(
      #|3
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn main { let a = [0, 0, 0]; fn go(n : Nat) -> Int { match n { Z => 0; S(k) => { a[go(k)] = 7; 1 } } }; println(go(2)); println(a) }
      ),
    ),
    content=(
      #|1
      #|[7, 7, 0]
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn main { let a = [5, 6, 7]; for i = 0, j = 0; i < 2; i = i + 1, j = { a[i] = 1; 0 } { println(j) }; println(a) }
      ),
    ),
    content=(
      #|0
      #|0
      #|[1, 1, 7]
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn main { println(for i = 0; i < 3; i = i + 1 { if i > 5 { break 1 } } nobreak { try { ok(1) } catch { _ => 0 } noraise { _ => i } }) }
      ),
    ),
    content=(
      #|3
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|suberror Er { Er(Int) }
        #|fn ok(x : Int) -> Int raise Er { if x > 100 { raise Er(x) } else { x } }
        #|fn pw(n : Nat, x : Code[Int]) -> Code[Int] { match n { Z => code { 1 }; S(k) => code { ${x} * ${pw(k, x)} } } }
        #|fn f(y : Int) -> Int { ${ code { (z : Int) => ${ try { ok(1) } catch { _ => code { 0 } } noraise { _ => code { z } } } } }(y) }
        #|fn main { println(f(4)) }
      ),
    ),
    content=(
      #|4
      #|
    ),
  )
}

///|
test "jumps out of handlers" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int { let e = try { perform Ch(); return 5 } catch { Ch() => { let r = () => resume(()); r() + 100 } }; e + 1000 }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|5
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int { let e = try { perform Ch(); return 5 } catch { Ch() => { resume(()) + 100 } }; e + 1000 }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|5
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int {
        #|  let mut n = 0
        #|  for i in 0..<3 {
        #|    n += 1
        #|    let e = try { perform Ch(); break } catch { Ch() => { let mut s = 0; for j in 0..<2 { s += resume(()) }; s } }
        #|    n += 100 + e
        #|  }
        #|  n
        #|}
        #|fn main { println(t()) }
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
        #|#extension(safe)
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int {
        #|  let mut n = 0
        #|  for i in 0..<3 {
        #|    n += 1
        #|    let e = try { perform Ch(); continue } catch { Ch() => { let mut s = 0; for j in 0..<2 { s += resume(()) }; s } }
        #|    n += 100 + e
        #|  }
        #|  n
        #|}
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|3
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Ch() -> Unit }
        #|struct Ex { p : False }
        #|fn[A] is_some(o : Option[A]) -> Bool { match o { Some(_) => true; None => false } }
        #|fn t() -> Int {
        #|  let mut n = 0
        #|  for i in 0..<3 {
        #|    n += 1
        #|    let e = try { perform Ch(); break } catch { Ch() => { let mut s = 0; s += resume(()); s } }
        #|    n += 100 + e
        #|  }
        #|  n
        #|}
        #|fn main { println(t()) }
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
        #|#extension(safe)
        #|effect Ch { ctl Ch() -> Int }
        #|effect D { ctl D(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|// a `return` of an arm, in a `resume` of the other one
        #|fn a() -> Int { let e = try { perform Ch() + perform D(3) } catch { Ch() => ap(_ => resume(1), 0) + 100; D(k) => { let g = () => resume(k); if g() > 100 { 1 } else { return k * 7 } } }; e + 1000 }
        #|// in a function with effects of its own, and nested
        #|fn b(x : Int) -> Int!D {
        #|  let mut n = 0
        #|  for i in 0..<4 {
        #|    n = n + 1
        #|    let e = try { let u = perform Ch(); let w = try { perform D(u) + perform Ch() } catch { D(k) => { let q = () => resume(k); q() + 10 } }; if w > 12 { break }; if i == 1 { continue }; w } catch { Ch() => { let r = () => resume(i); r() * 2 } }
        #|    n = n + 100 + e + perform D(e)
        #|  }
        #|  if x == 0 { return n }
        #|  n * 1000
        #|}
        #|fn c() -> Int { let mut t = 0; let r = try { let v = perform Ch(); t = t + v; if v == 2 { return t * 50 }; v } catch { Ch() => { let mut s = 0; for j in 0..<4 { s = s + ap(k => resume(k), j) }; s } }; r }
        #|fn main {
        #|  println(a())
        #|  println(try { b(0) } catch { D(k) => resume(k) })
        #|  println(try { b(1) } catch { D(k) => resume(k + 1) })
        #|  println(c())
        #|}
      ),
    ),
    content=(
      #|21
      #|183
      #|184000
      #|150
      #|
    ),
  )
}

///|
test "nested handlers of an effect" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { try { ap(a => try { perform Stop(a) } catch { Go(k) => 1 }, 3) } catch { Go(k) => 4; Stop(k) => resume(k * 2) } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|7
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn t() -> Int { try { let g = () => perform Stop(3); ap(a => try { g() + perform Stop(a) } catch { Go(k) => 1; Stop(k) => 7 }, 3) } catch { Go(k) => 4; Stop(k) => resume(k * 2) } }
        #|fn main { println(t()) }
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
        #|#extension(safe)
        #|effect Ch { ctl Go(Int) -> Int; ctl Stop(Int) -> Int }
        #|effect T { Get(Int) -> Int }
        #|fn[e] ap(f : (Int) -> Int!e, x : Int) -> Int!e { f(x) + 1 }
        #|fn two(x : Int) -> Int!Ch { perform Go(x) + perform Stop(x) }
        #|// (a closure of the inner `try` in another `try` of the same effect)
        #|fn inner() -> Int { try { let a = perform Go(1); a + try { let g = (x : Int) => perform Go(x); g(2) + ap(g, 3) + two(5) } catch { Go(k) => resume(k); Stop(k) => resume(k * 10) } } catch { Go(k) => resume(k * 100); Stop(_) => 0 } }
        #|fn pure_use(f : (Int) -> Int) -> Int { f(1) + f(2) }
        #|fn local() -> Int { pure_use(a => try { perform Go(a) + 1 } catch { Go(k) => resume(k + 1); Stop(k) => k }) }
        #|fn tail() -> Int { let mut n = 0; let r = try { let g = (x : Int) => perform Get(x); ap(a => try { g(a) + perform Get(a) } catch { Get(k) => resume(k) }, 3) } catch { Get(k) => { n = n + k; resume(k * 2) } }; r * 10 + n }
        #|fn main { println(inner()); println(local()); println(tail()) }
      ),
    ),
    content=(
      #|161
      #|7
      #|103
      #|
    ),
  )
}

///|
test "operations of the same effect with other types" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Y[A] { ctl Y(A) -> Int }
        #|effect Z[A] { Z(A) -> Int }
        #|fn two(x : Int) -> Int!Y[Int] { perform Y(x) + 1 }
        #|fn both() -> Int!Y[Int] {
        #|  // the inner handler is for another type
        #|  try { perform Y(true) + two(3) } catch { Y(b) => if b { resume(10) } else { 0 } }
        #|}
        #|fn up(x : Int) -> Int!Z[Int] { perform Z(x) }
        #|fn main {
        #|  println(try { both() } catch { Y(n) => resume(n * 100) })
        #|  // the `resume` of an outer handler, in the arm of an inner one
        #|  println(try { perform Y(1) + 5 } catch { Y(n) => try { perform Y("a") } catch { Y(_s) => resume(n) + resume(2) } })
        #|  println(try { try { perform Z("x") + up(2) } catch { Z(s) => resume(s.length()) } } catch { Z(n) => resume(n * 7) })
        #|}
      ),
    ),
    content=(
      #|311
      #|3
      #|15
      #|
    ),
  )
}

///|
test "operations in a match on a type with indices, with cubical" {
  inspect(
    run(
      (
        #|#extension(safe, cubical)
        #|effect E { ctl Op(Nat) -> Nat; ctl Amb() -> Bool }
        #|effect T { Get(Nat) -> Nat }
        #|enum V[A] : (Nat) -> Type { Nil : V[A](0); Cons[n : Nat](A, V[A](n)) : V[A](S(n)) }
        #|fn[n : Nat] sum(v : V[Nat](n)) -> Nat!E { match v { Nil => perform Op(0); Cons(x, xs) => { let y = perform Op(x); y + sum(xs) } } }
        #|fn[n : Nat] hd(v : V[Nat](S(n))) -> Nat!E { let mut k : Nat = 0; match v { Cons(x, _) => { k = k + 1; if perform Amb() { k = k + 5; k } else { k * 100 } } } }
        #|fn[n : Nat] early(v : V[Nat](n)) -> Nat!E { for i = 0; i < 3; i = i + 1 { match v { Nil => (); Cons(x, _) => { let z = perform Op(x + 1); if z == 3 { return 50 }; if i == 1 { break } } } }; 7 }
        #|fn f(v : V[Nat](0)) -> Nat!T { match v { Nil => { let _z = perform Get(4); 5 } } }
        #|fn g(v : V[Nat](0)) -> Nat { let mut n : Nat = 7; let _v = try { f(v) } catch { Get(k) => { n = k; resume(0) } }; n }
        #|lemma q() -> g(V::Nil) === 4 { Refl }
        #|fn all(v : V[Nat](2)) -> Nat { try { sum(v) } catch { Op(k) => resume(k + 1); Amb() => resume(true) } }
        #|lemma q2() -> all(V::Cons(1, V::Cons(2, V::Nil))) === 6 { Refl }
        #|fn main {
        #|  let v : V[Nat](2) = V::Cons(1, V::Cons(2, V::Nil))
        #|  println(all(v))
        #|  println(try { hd(v) } catch { Op(k) => resume(k); Amb() => resume(true) * 1000 + resume(false) })
        #|  println(try { early(v) } catch { Op(k) => resume(k); Amb() => 0 })
        #|  println(try { early(v) } catch { Op(k) => resume(k + 1); Amb() => 0 })
        #|  println(g(V::Nil))
        #|}
      ),
    ),
    content=(
      #|6
      #|6100
      #|7
      #|50
      #|4
      #|
    ),
  )
}

///|
test "closures that perform operations of an outer handler" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn call(g : () -> Int!Ch) -> Int!Ch { g() }
        #|fn pu(f : () -> Int) -> Int { f() + 1 }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); pu(() => try { call(g) } catch { Go(k) => 100 }) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|5
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn Cb() -> Type { () -> Int!Ch }
        #|fn call(g : Cb()) -> Int!Ch { g() }
        #|fn pu(f : () -> Int) -> Int { f() + 1 }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); pu(() => try { call(g) } catch { Go(k) => 100 }) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|5
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Go(Int) -> Int }
        #|enum U { A; B }
        #|fn El(u : U) -> Type { match u { A => () -> Int!Ch; B => Int } }
        #|fn call(u : U, g : El(u)) -> Int!Ch { match u { A => g(); B => g } }
        #|fn pu(f : () -> Int) -> Int { f() + 1 }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); pu(() => try { call(U::A, g) } catch { Go(k) => 100 }) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|5
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect Ch { ctl Go(Int) -> Int }
        #|fn mk(o : Option[() -> Int!Ch]) -> Int { try { match o { Some(g) => g(); None => 0 } } catch { Go(k) => 100 } }
        #|fn t() -> Int { try { let g : () -> Int!Ch = () => perform Go(1); mk(Some(g)) } catch { Go(k) => 5 } }
        #|fn main { println(t()) }
      ),
    ),
    content=(
      #|t.mbtpp:3:42: error: o performs Ch where it was made, outside of this `try`, which does not handle it
      #|hint: add `!Ch` to the effects of the function, and handle it in the caller
    ),
  )
}

///|
test "operations that a handler counts" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|// a handler that counts, as an argument
        #|effect T { Get(Nat) -> Nat }
        #|fn[e] ap(f : (Nat) -> Nat!e) -> Nat!e { let _ = f(1); 3 }
        #|fn cnt() -> Nat { let mut n : Nat = 0; let _ = try { ap(x => perform Get(x)) } catch { Get(x) => { n = n + 1; resume(x) } }; n }
        #|fn plain(m : Nat) -> Nat { try { ap(x => m + perform Get(x)) } catch { Get(x) => resume(x) } }
        #|lemma one() -> cnt() === 1 { Refl }
        #|lemma three(m : Nat) -> plain(m) === 3 { Refl }
        #|fn main { println(cnt()); println(plain(1)) }
      ),
    ),
    content=(
      #|1
      #|3
      #|
    ),
  )
}

///|
test "methods with effects" {
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect T { Get(Nat) -> Nat }
        #|trait Wr { wr(Self) -> Nat!T }
        #|impl Wr for Nat with wr(self) { perform Get(self) }
        #|fn main { println(try { (3 : Nat).wr() } catch { Get(k) => resume(k + 1) }) }
      ),
    ),
    content=(
      #|4
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect T { Get(Nat) -> Nat }
        #|effect C { ctl Stop(Nat) -> Nat }
        #|trait Wr { wr(Self) -> Nat!T; both(Self, Nat) -> Nat!T + C = _; no(Self) -> Nat }
        #|impl Wr with both(self, n) { self.wr() + (if n == 0 { perform Stop(5) } else { n }) }
        #|impl Wr for Nat with wr(self) { perform Get(self) }
        #|impl Wr for Nat with no(self) { self }
        #|impl Wr for Bool with wr(self) { if self { perform Get(1) } else { 0 } }
        #|impl Wr for Bool with both(self, n) { perform Stop(n) + perform Get(n) }
        #|impl Wr for Bool with no(_) { 0 }
        #|fn[X : Wr] twice(x : X) -> Nat!T { x.wr() + x.wr() }
        #|fn all(xs : List[&Wr]) -> Nat!T + C { match xs { Nil => 0; Cons(x, r) => x.both(1) + all(r) } }
        #|fn run(xs : List[&Wr]) -> Nat { let mut n : Nat = 0; let r = try { all(xs) } catch { Get(k) => { n = n + 1; resume(k + n) }; Stop(k) => resume(k * 10) }; r + n }
        #|fn main {
        #|  println(try { twice((3 : Nat)) } catch { Get(k) => resume(k + 1) })
        #|  println(run(Cons((3 : Nat), Cons(true, Cons((4 : Nat), Nil)))))
        #|  println(try { (3 : Nat).both(0) } catch { Get(k) => resume(k); Stop(k) => 100 + k })
        #|}
        #|lemma l() -> (try { twice((3 : Nat)) } catch { Get(k) => resume(k + 1) }) === 8 { Refl }
      ),
    ),
    content=(
      #|8
      #|29
      #|105
      #|
    ),
  )
  inspect(
    run(
      (
        #|#extension(safe)
        #|effect St[S] { Get() -> S; Put(S) -> Unit }
        #|trait Tick { tick(Self) -> Nat!St[Nat]; fn[X] two(Self, X) -> X!St[Nat] }
        #|impl Tick for Nat with tick(self) { let n = perform Get(); perform Put(n + self); n }
        #|impl Tick for Nat with two(self, x) { let _ = self.tick(); let _ = self.tick(); x }
        #|impl[A : Tick] Tick for List[A] with tick(self) { match self { Nil => 0; Cons(x, r) => { let a = x.tick(); a + r.tick() } } }
        #|impl[A : Tick] Tick for List[A] with two(self, x) { let _ = self.tick(); x }
        #|fn[A : Tick] run(s : Nat, a : A) -> (Nat, Nat) { let mut c = s; let r = try { a.tick() } catch { Get() => resume(c); Put(x) => { c = x; resume(()) } }; (r, c) }
        #|fn run2(s : Nat) -> (String, Nat) { let mut c = s; let r = try { (2 : Nat).two("a") } catch { Get() => resume(c); Put(x) => { c = x; resume(()) } }; (r, c) }
        #|fn main {
        #|  println(run(1, (2 : Nat)))
        #|  println(run(1, Cons((2 : Nat), Cons((3 : Nat), Nil))))
        #|  println(run2(1))
        #|}
        #|lemma a() -> run(1, (2 : Nat)) === ((1 : Nat), (3 : Nat)) { Refl }
      ),
    ),
    content=(
      #|(1, 3)
      #|(4, 6)
      #|(a, 5)
      #|
    ),
  )
}

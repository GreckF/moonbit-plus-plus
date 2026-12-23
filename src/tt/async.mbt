///|
/// `async` is an effect of function types, kept with `raise` in the
/// codomain: `async fn f() -> T raise E` has the codomain `T raise
/// %Async[E]`, and `%Async[%NoRaise]` for `noraise` (async functions raise
/// `Error` by default). An async function can only be called in an async
/// function, and is compiled to native MoonBit code.

///|
/// The effect of a codomain `T raise e`: whether it is async, and the type
/// of the errors it may raise (`None`: it does not raise).
pub fn effect_of(e : Val) -> (Bool, Val?) {
  match force(e) {
    // effects with errors (see effects.mbt); an effect variable may stand
    // for errors (`%Exn[E]`) and async (`%AsyncE`)
    VData("%Effs", [(row, _), (err, _)]) => {
      let (items, _) = row_flat(row)
      let is_async = items.iter().any(it => force(it) is VData("%AsyncE", _))
      match force(err) {
        VData("%NoRaise", _) => {
          let mut exn : Val? = None
          for it in items {
            if force(it) is VData("%Exn", [(x, _)]) && exn is None {
              exn = Some(x)
            }
          }
          (is_async, exn)
        }
        _ => (is_async, Some(err))
      }
    }
    VData("%Async", [(err, _)]) =>
      match force(err) {
        VData("%NoRaise", _) => (true, None)
        _ => (true, Some(err))
      }
    _ => (false, Some(e))
  }
}

///|
/// `effect_of` on a core term.
pub fn tm_effect(e : Tm) -> (Bool, Tm?) {
  match e {
    App(App(Global("%Effs"), row, _), err, _) => {
      let mut is_async = false
      let mut exn : Tm? = None
      let mut r = row
      while r is App(App(Global("%Row"), item, _), rest, _) {
        match item {
          Global("%AsyncE") => is_async = true
          App(Global("%Exn"), x, _) => if exn is None { exn = Some(x) }
          _ => ()
        }
        r = rest
      }
      match err {
        Global("%NoRaise") => (is_async, exn)
        _ => (is_async, Some(err))
      }
    }
    App(Global("%Async"), Global("%NoRaise"), _) => (true, None)
    App(Global("%Async"), err, _) => (true, Some(err))
    _ => (false, Some(e))
  }
}

///|
/// The body of a function with result type `ty`: its type, the errors that it
/// may raise and whether it is async.
fn body_effects(ty : Val) -> (Val, Val?, Bool) {
  match force(ty) {
    VRaises(a, e) => {
      let (is_async, err) = effect_of(e)
      (a, err, is_async)
    }
    other => (other, None, false)
  }
}

///|
/// Is the global `name` an async function (or an async `main`)?
pub fn is_async_global(name : String) -> Bool {
  match globals.get(name) {
    Some(g) => {
      // the codomain after its own parameters (it may return an async
      // function without being one)
      let n = match g.kind {
        GFunc(_, _, n) | GPrim(_, n) => n
        _ => return false
      }
      let mut t = g.ty
      for _ in 0..<n {
        match t {
          Pi(_, _, _, _, b) => t = b
          _ => return false
        }
      }
      t is Raises(_, e) && tm_effect(e).0
    }
    None => false
  }
}

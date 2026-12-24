///|
/// The strongly connected components (Tarjan) of the graph `next` that are
/// reachable from `roots`: those that a component leads to come before it.
fn components(
  roots : Array[String],
  next : (String) -> Array[String],
) -> Array[Array[String]] {
  let index : Map[String, Int32] = Map([])
  // the first node on the stack that each one leads to
  let low : Map[String, Int32] = Map([])
  let stack : Array[String] = []
  let on_stack : Map[String, Bool] = Map([])
  let groups : Array[Array[String]] = []
  fn visit(v : String) -> Unit {
    let i = index.length()
    index.set(v, i)
    low.set(v, i)
    stack.push(v)
    on_stack.set(v, true)
    for w in next(v) {
      if !index.contains(w) {
        visit(w)
        low.set(v, low[v].min(low[w]))
      } else if on_stack.contains(w) {
        low.set(v, low[v].min(index[w]))
      }
    }
    if low[v] == i {
      let g : Array[String] = []
      while stack.pop() is Some(w) {
        on_stack.remove(w)
        g.push(w)
        if w == v {
          break
        }
      }
      groups.push(g)
    }
  }

  for v in roots {
    if !index.contains(v) {
      visit(v)
    }
  }
  groups
}

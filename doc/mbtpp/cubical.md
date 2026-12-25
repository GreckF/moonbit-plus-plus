# MoonBit++ 立方类型论

使用方法见手册：[立方类型论](../../book/src/lang/cubical.md)、[高阶归纳类型](../../book/src/lang/hits.md)、
[不用 K 的匹配](../../book/src/lang/cubical-match.md)、[集合层面的立方类型论](../../book/src/lang/set-level.md)。
这里记录设计决定、规则和实现。文献见 [references.md](references.md#立方类型论)。

## 0. 总体

| 项目 | 决定 |
| --- | --- |
| 开关 | `#extension(cubical)`、`#extension(set-level-cubical)`（文件开头），或 `moon.pkg` 的 `"mbtpp-extensions"`；对整个包有效 |
| 理论 | CCHM：de Morgan 区间、`transp` + `hcomp`（Cubical Agda 的分解）、`Glue` |
| `Prop` | 仍是一个宇宙，消去限制不变，但没有定义上的证明无关 |
| K | 关闭；`set-level-cubical` 中由边界分离得到，因此允许 |
| 索引类型 | 每个索引类型多一个构造子 `transpX`；匹配编译成消去子，自动得到它的分支 |
| 高阶归纳类型 | 构造子返回 `Path`/`PathP`；`hcomp` 自由生成；不检查严格正性 |
| 泛等公理 | 在 Prelude 中由 `Glue` 证明；`set-level-cubical` 没有 `Glue` |
| 运行 | 用到传输或复合时由检查器的求值器运行；编译到 MoonBit 时类型是值 |

`cubical_level`（0、1、2）在检查 Prelude 之前确定。普通 Prelude 以宽松模式重新检查：定义需要 K 或证明
无关的函数连同用到它们的函数一起去掉（`drop_unproved`，否则只剩签名，就成了公理），然后检查
`src/tt/prelude_cubical.mbt`。

## 1. 基元

基元是名字以 `%` 开头、带参数列表的 `VPrim`，由 `cub_step`（`src/tt/cubical.mbt`）计算；`I`、`IsOne`、
`PathP`、`Extension` 是内建类型。面 `phi` 就是区间的元素，“`phi` 成立”即 `phi = i1`；部分元素是
`IsOne(phi)` 出发的函数，任意两个 `IsOne` 的证明按定义相等。

- 区间元素的相等按析取范式（`dnf`、`absorb`）判断；`i && !i` 不是 `i0`。
- 在面上比较两个值（`on_faces`、`unify_on`）：对 `phi` 的每个合取项，代入维度的值再比较。
- 路径 `%plam` 与应用 `%papp` 都带端点，因此 `p(i0)` 不需要查类型就能计算；`Path` 有 eta，结构体在
  立方模式下也有 eta（`unify_fields`），`Glue` 按 `unglue` 比较。
- 值中的闭包需要宿主函数（例如 `transp` 在函数类型上的结果），所以核心项多了 `Native`。它只出现在
  值里，读回时应用到新变量。

## 2. 传输与复合

`transp_rule`、`hcomp_rule`（`src/tt/cubical_kan.mbt`）按类型的形状计算：函数、路径、结构体（逐字段）、数据类型
（逐参数）、宇宙（`hcomp` 是 `Glue`，沿反向的 `Equiv::from_line`）、`Glue`。`Glue` 的传输需要纤维可缩性：
在 `forall i. phi` 上直接沿 `T` 传输，其余由 `is_equiv` 的中心和路径修正。

数据类型分两类：

- 普通数据类型没有自己的 `hcomp`：`hcomp` 在所有侧边和底面都露出同一个构造子时推进参数
  （侧边的参数用投影 `%conarg`），对闭项总能算完；
- **特殊**数据类型（有索引或有路径构造子，`is_special_data`）中 `hcomp` 是自由的，是一个值。

数组是新的数组，逐元素传输。

## 3. transpX

`transpX` 沿用 Cubical Agda 的叫法；下面的规则（包括第 4 节的消去子和 `%conarg`）是这里自己的设计。

记索引类型为 `D(A..)(I..)`，`A` 是参数，`I` 是索引。沿 `L(i) = D(A(i))(I(i))` 的传输分成两步：

1. `transpP`：先沿 `(i) => D(A(i))(I~(i))` 传输参数，其中 `I~` 是把 `I(i0)` 沿 `A` 传输得到的索引；它推进
   构造子内部，碰到 `transpX` 和 `hcomp` 也推进；
2. `transpX(q, phi, x)`：剩下的只是索引的变化，`q(j) = D(A(i1))(p(j))`。它是值，`phi = i1` 时等于 `x`。

构造子的结果索引依赖参数时，第 1 步传输参数后索引只在路径意义下正确，于是在构造子外面补一个
`transpX`（`tl.result_moves`）。

## 4. 匹配

对特殊数据类型的匹配编译成 case tree（`src/tt/cubical_tree.mbt`），节点是消去子（`src/tt/cubical_match.mbt`）

```text
%case:k(M, Z.., b.., y.., x, z..)
```

`x : D(ps)(idx)`，`idx` 是变量 `y..` 上的构造子模式，`z..` 是类型依赖 `y..` 或 `x` 的变量（相当于 Agda 对
上下文的推广，它们作为参数传入，所以分支中看到的是细化后的类型）。规则：

- 构造子：选分支；不可能的构造子（索引冲突）没有分支；
- `hcomp`：匹配的 `hcomp`（`M` 依赖 `x` 时是沿填充的 `comp`）；
- `transpX(q, phi, x')`，`q(j)` 的索引是 `p(j)`：匹配 `x'` 的结果沿 `j` 传输，类型是
  `M(y(j), transpX(q 到 j, ..), z(j))`。

### 限制与单射性

没有 K 时，索引必须是互不相同、不出现在参数中的变量，或作用在它们上的构造子（`index_pat`）。

上面的第三条规则需要每个 `j` 处的 `y(j)`，它由 `p(j)` 与模式匹配得到。`p(j)` 可能不是构造子形式（例如 `p` 是
变量）。这时使用构造子的单射性：如果 `p(i0)` 与 `p(i1)` 都由模式中的构造子 `c` 构成，那么每个 `p(j)` 也是，
它的第 `k` 个参数记作 `%conarg(c, k, p(j))`；`p(j)` 露出构造子时它就能计算。只要求 `p(i0)` 露出构造子
（`p(i1)` 由类型保证），否则匹配停住。这对没有路径构造子的类型是正确的，所以高阶归纳类型的索引只能是
变量，它们的构造子在合一中也不是单射、不互斥（`Cxt::refine`）。

### 边界

路径构造子的分支要与整个匹配在构造子的边界上一致。检查在 case tree 的每个叶子上进行
（`check_leaf`）：此时子句看到的参数都已知，与 Agda 对子句逐条检查一致。检查推迟到声明完成之后
（`later_checks`），因为边界上的值要用到函数自己。

有效应、错误、可变变量的匹配保留原来的 `Match`，只在构造子上计算；对有路径构造子的类型则拒绝，因为
无法检查边界。

## 5. 高阶归纳类型

`elab_path_con`（`src/tt/elab_cubical.mbt`）：返回类型是 `PathP(A, x, y)` 时引入维度 `i`，记录面 `!i ↦ x`、
`i ↦ y`，已有的面上的值变成它在 `i` 处的应用，类型变成 `A(i)`，直到得到数据类型本身。维度是构造子最后的
参数；某个面为 `i1` 时构造子就是那里的值（`con_val`）。作为表达式的构造子名是包装 `%path:c`，即一条路径。

传输经过路径构造子时，边界上的值也变了，用 `hcomp` 修正（CHM 的做法）。

## 6. set-level-cubical

依据 XTT（Sterling、Angiuli、Gratzer）：

- **边界分离**（`separated`，只用于有传输的类型：`i || !i` 与 `i1` 在两端相等，却是不同的维度）：普通的比较失败时，如果两个值用到某个维度变量，分别代入 `i0`、`i1` 再比较；
  两条路径（或到路径的函数）则先应用到新维度；
- **正则性**（`regular`）：两端相等的类型族是常值的，沿它的传输是恒等；
- 索引模式多一种 `IAny`：索引等于某个项即可，这就是 K；
- 没有 `Glue`，因此宇宙中没有复合：`hcomp` 在 `Type` 上停住。

与论文不同：区间仍是 de Morgan 的，有高阶归纳类型（都是集合，由边界分离得到），没有类型分析
（type-case）。

## 7. 运行

解释器擦除类型，而 `transp` 对类型计算。`needs_evaluator`（`src/tt/cubical_run.mbt`）检查从 `main` 能到达的定义：
没有传输、复合、`Glue` 和路径构造子时照常由 `src/interp` 运行（它认识消去子、路径和区间的端点），否则由
检查器的求值器运行，与分阶段元编程的拼接是同一机制（[staging.md](staging.md)）。

求值是按需调用（call by need，`src/tt/sharing.mbt`）：能继续计算的值（折叠的调用、基元、停住的匹配）记住 `force`
的结果，全局常量只算一次。传输和复合的规则会多次用到同一个元素，例如 `Glue` 的每个面、之后的每次匹配；没有共享
时，对传输的结果再做传输，时间随嵌套层数指数增长。元变量的解被撤回、可展开的函数改变时，记住的结果作废
（`reduces_less`）；解出元变量、函数得到函数体时，只有“停住”的结论作废（`reduces_more`）。

求值器是惰性的，运行程序时（`unfold_everything`）要让每个调用按顺序只做一次：可能有副作用的语句、参数和 `let`
先算出来（`run_now`，`src/tt/exec.mbt`；有没有副作用由 `reaches_effect` 沿全局定义查找），算不出来时报错
（`is_left`），不能跳过。等式公理（`Int::eq_sound` 等）对闭的值成立，运行时就是 `Refl`。规则自己写出的调用也一样：函数沿 `(A) -> B`
传输后是新的函数，它调用原来的函数，这个调用要在新函数被调用时做一次（`run_call`），不能留在结果里。原语的类型和路径端点则
只是提到程序的项，不运行（`runs_cubical_arg`，解释器、求值器与编译器共用）：`p(f(x))(i)` 的端点里也有 `f(x)`。

### 编译

编译有两种方式，由 `compiles_transport`（`src/tt/cubical_code.mbt`）选择：被编译的定义能不能到达传输、复合、
`Glue` 或路径构造子。

- **不能到达**：`with_plain_globals` 在编译期间把定义改写成普通的项，消去子变回 `match`，路径变成函数，区间
  只剩两个端点。之后与没有扩展时完全一样，包括擦除和原生代码。
- **能到达**：`src/codegen/cubical.mbt` 中的 `kan` 为真，类型是值。运行时 `mbtpp_cubical.mbt`
  （`src/codegen/cubical_runtime.mbt`）是第 2 至 5 节规则的移植。

第二种方式的要点：

- **擦除**：类型、索引、证明默认保留，只有完全不用的函数参数才擦除（`erase.mbt`）。
- **区间**是析取范式。项总是闭的，自由的只有运行时自己引入的维度（`kan_fresh`），例如 `transp` 把类型族应用到
  新维度上，看它的头部是什么。
- **面上的值**：`kan_with` 把约束（维度 ↦ 端点）压入 `kan_env`，再计算；函数把约束带到被调用时。所以一个值可能
  在某个面成立之前就造好了，`kan_view` 按现在的约束重新看它。匹配和 `as_int` 等转换在遇到意外的形状时也会重新
  看一次（`rt_again`）。
- **数据类型的描述**（`KanData`）：参数和索引的 telescope，每个参数是否随类型参数移动、用到前面哪些参数
  （`code_tele`），路径构造子的边界。
- **匹配**：特殊数据类型的消去子编译成 `kan_case`，分支是对构造子的原生 `match`，对 `transpX`、`hcomp` 和路径
  构造子的处理在运行时中。类型按需计算。
- **常值类型族**：没有自由维度的类型，传输直接返回原来的元素。这与规则的结果只差一条路径，闭程序的可观察结果
  不变。

`node scripts/check-compiled.mjs` 比较两种运行方式的输出，`scripts/compiled/` 是为此写的程序。

路径构造子的参数由程序计算一次，它的两端只是提到这些参数（`only_mentioned`），不再计算。规则造出的函数记住它会调用的函数，
所以捕获了有副作用的函数的 lambda 也只在调用它时执行（`carries_effect`）。求参数时遇到错误，后面的参数就不求了（`raised_arg`）。

## 8. 隐式效应变量

普通模式下，只被调用的函数参数自动获得效应变量（[effects.md](effects.md)）。立方模式的用户代码中关闭
（`implicit_effects`）：`(i) => f(p(i))` 可能是路径，路径不能有效应。Prelude 中的函数不受影响。

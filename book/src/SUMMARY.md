# Summary

[介绍](README.md)
[快速开始](quickstart.md)

# 语言

- [词法](lang/lexical.md)
- [表达式与语句](lang/expressions.md)
- [函数](lang/functions.md)
  - [带标签参数](lang/labelled.md)
  - [方法与运算符](lang/methods.md)
- [类型](lang/types.md)
  - [类型层计算](lang/type-level.md)
  - [宇宙多态](lang/universes.md)
- [enum 与索引类型](lang/enum.md)
- [struct 与依赖字段](lang/struct.md)
- [模式匹配](lang/match.md)
  - [依赖匹配与细化](lang/dependent-match.md)
  - [覆盖检查与不可能分支](lang/coverage.md)
  - [return 子句](lang/return-clause.md)
- [命题与证明](lang/proofs.md)
  - [命题相等](lang/equality.md)
  - [lemma](lang/lemma.md)
  - [策略](lang/tactics.md)
  - [受控展开](lang/unfolding.md)
  - [安全模式](lang/safe.md)
- [trait](lang/traits.md)
  - [高阶 trait 与 monad](lang/monad.md)
  - [trait 对象](lang/trait-objects.md)
- [可变状态与循环](lang/mutation.md)
- [错误处理](lang/errors.md)
- [async 函数](lang/async.md)
- [代数效应](lang/effects.md)
- [分阶段元编程](lang/staging.md)
- [立方类型论](lang/cubical.md)
  - [高阶归纳类型](lang/hits.md)
  - [不用 K 的匹配](lang/cubical-match.md)
  - [集合层面的立方类型论](lang/set-level.md)
- [Prelude](lang/prelude.md)

# moonpp

- [安装](moonpp/install.md)
- [项目结构](moonpp/project.md)
- [命令](moonpp/commands.md)
- [依赖](moonpp/deps.md)
- [构建产物](moonpp/build.md)
- [编辑器](moonpp/editor.md)

# 与 MoonBit 交互

- [导入 MoonBit 包](interop/import.md)
  - [类型对应与不导入的项](interop/types.md)
- [编译到 MoonBit](interop/compile.md)
  - [调用 MoonBit 函数](interop/ffi.md)
- [#mbt 类型与 trait](interop/mbt-types.md)
- [#mbt 函数](interop/mbt-functions.md)
- [在 MoonBit 中使用编译结果](interop/use-from-moonbit.md)

---

[已知限制](limitations.md)

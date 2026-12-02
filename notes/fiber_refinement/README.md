# Fiber Refinement 检查器

对应文稿：[`../fiber-refinement-system.tex`](../fiber-refinement-system.tex)。

Python 3.10 及以上版本；依赖见 `requirements.txt`。在仓库根目录执行：

```sh
python3.10 -m venv notes/.fiber-refinement-build/venv
notes/.fiber-refinement-build/venv/bin/python -m pip install -r notes/fiber_refinement/requirements.txt
notes/.fiber-refinement-build/venv/bin/python notes/fiber_refinement/examples.py
notes/.fiber-refinement-build/venv/bin/python -m unittest discover -s notes/fiber_refinement -v
```

`checker.py` 提供程序与类型的 Python AST。`Checker(definitions).check(bindings, expression, target)` 检查给定输入类型上下文中的表达式是否满足目标类型，返回单次执行义务、两次执行义务、判定结果与反例。

结果类型对应关系：

| 文稿记号 | Python AST |
| --- | --- |
| `{ν:b ∣ φ}` | `Refinement(b, predicate)` |
| `X.{ρ}` | `Dot(frozenset(X), body)` |
| `□ρ` | `Persistent(body)` |

qualifier 中的 `ν` 使用 `Variable("nu")`；qualifier-dot 增加的声明支持使用 `Refinement.padding` 表示。声明支持参与 persistence 检查，即使对应变量没有出现在谓词实际运算中。

程序支持整数、布尔值、线性运算、条件、let 以及无环的可见函数调用。函数签名的检查通过将参数规格作为 `bindings`、函数体作为 `expression`、返回规格作为 `target` 完成。函数调用使用精确函数体摘要。抽象函数规格的模块化调用规则尚未实现。

`examples.py` 包含 17 个接受或拒绝实例；14 项 unittest 覆盖这些实例、真实泄漏反例、基本类型及片段边界。验证使用 Z3 4.12.5。检查器拒绝递归和变量乘法；求解器返回 `unknown` 时抛出错误。

文稿给出数学证明。该检查器尚无 Rocq soundness 证明。

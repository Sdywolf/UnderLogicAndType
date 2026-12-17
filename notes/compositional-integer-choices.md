# G1 与 G3 的双向检查

给定开放的 CoreLang 项和分离目标，检查器要回答两个问题。在一个固定输入下，哪些整数能由一次执行返回？哪些输入必须共享这些结果？G1 的每个秘密输入都能产生任意整数。G3 则先固定公开自然数 `l`，同一 fiber 内每个秘密输入都恰好能产生大于等于 `l` 的整数。[讲义第 8、9 章](https://github.com/Sdywolf/UnderLogicAndType/blob/c8554685c205e7c475e3d0b64fd195536d857ef4/notes/higher-order-gni/HigherOrderGNI.pdf) · [Issue #31](https://github.com/Sdywolf/UnderLogicAndType/issues/31)

## 期望类型给出比较范围

记 `O = CTOver TNat qual_top`。整数 `z` 在 CoreLang 中表示为自然数值 `int_value z = vnat (encode_nat z)`。G1 的环境为 `high : O`，目标为 `CTResultSep {high} O`。G3 的环境为 `CtxComma (low : O) (high : O)`，目标为 `CTDot {low} (CTResultSep {high} O)`。这里集合中的名字表示自由逻辑变量。Dot 取输入 world 在公开列上的 fiber，保留 fiber 内原有的列间相关性。[G1 开放项与目标](../ContextTyping/examples/UnboundedInteger.v) · [G3 开放项与目标](../ContextTyping/examples/PublicMinimum.v)

在每个满足环境的 world（G3 取其中一个非空公开 fiber）中，记 `F(a,z)` 表示存在一份秘密列投影为 `a` 的 store，使程序返回 `int_value z`。完成执行的分离要求 `F(a,u) ∧ F(b,v) → F(a,v)`，并检查每个返回值具有目标的基础类型。量词中的两个 key 都已有完成执行。整数规则采用一个更强的充分条件，对公开列相同的任意两行输入（G1 的公开列集为空），都在第一行对应的 store 上重建第二行的结果。全正确性另需证明每个 admissible store 上的必然终止。[completed_separation_mix](../Denotation/theories/ResultSeparation.v) · [completed_nat_separation 与 completed_fiber_separation](../ContextTyping/theories/CompletedChecking.v)

## 从局部合成到局部检查

讲义第 2.1–2.3 节以全正确性的非依赖片段为例。Var 合成变量的上下文类型，App 从函数类型取得定义域以检查实参，Conv 允许复用可转换的类型，Let 将右侧合成的类型带入主体。仅从这些规则取得的 `O` 看不出绑定的整数和返回值之间的等式。第 5 章的 `infer_coverage` 跳过 let 的右侧，在两支之间用双向包含比较已推断的范围。G1 的主体使用刚抽到的整数，G3 的范围还随公开输入改变。这两处需要记录**绑定值与返回值的关系**。入口 `check_choice_separation` 从 `choice_term p` 和期望目标选择全局或 fiber 规则，再检查环境及目标良构性、擦除类型、整数环境和作用域。抽样变量须新鲜，绑定后的主体须在扩展的作用域下有定义。[ProgramInference.bidirectional](../ContextTyping/theories/ProgramInference.v) · [infer_coverage](../ContextTyping/theories/BranchCoverage.v) · [整数检查规则](../ContextTyping/theories/IntegerChoices.v)

对一行 `r : atom → Z`，`synth_point p = Some e` 自下而上给出一个确定性整数表达式。`candidate r p` 提议一个结果谓词 `Q : Z → Prop`，随后 `derive_choice_range` 构造 `ChoiceRanges.checks r p Q`。这个判断的输入包含期望的精确像 `Q`，可单独用于子项。`Q` 是 Rocq 中描述整数集合的谓词，其有效性由下列局部规则证明。[ChoiceRanges](../ContextTyping/theories/IntegerChoices.v)

| 子项 | 合成的信息 | 下传的要求或产生的 VC |
| --- | --- | --- |
| `Emit e` 与 `Block` | 前者给出 `e`，候选为单点。后者候选为空集。 | `CheckEmit` 检查 `Q(z) ↔ z = integer_denote r e`。`CheckBlock` 检查 `∀ z, ¬ Q(z)`。 |
| `WhenLess a b t f` | 若两支均合成确定性表达式 `u,v`，候选为 `IIfLess a b u v` 的单点像。其余情况先由第一支提议共同的范围。失败时再按条件选择各支自己的候选。 | `CheckWhen` 把同一 `Q` 传给两支，在 `a < b` 下检查 `t`，在 `b ≤ a` 下检查 `f`。 |
| `BindChoice x (NaturalInput a) body` | 右侧只有一个值 `m = Z.of_nat (encode_nat (operand_denote r a))`，在 `r[x ↦ m]` 中取得主体候选。 | `CheckInput` 在更新后的行中检查主体，期望仍为 `Q`。 |
| `BindChoice x src body` 的抽样 | `source_allows` 给出允许的抽样。主体合成一个表达式 `e`，写 `f(d) = integer_denote (r[x ↦ d]) e`。抽样名在表达式中自由出现时，有符号抽样提议全集，自然数抽样提议 `z ≥ f(0)`。未出现时提议单点 `z = f(0)`。 | `CheckDraw` 对所有合法 `d` 证明 `Q(f(d))`，并对每个满足 `Q(z)` 的 `z` 给出合法 `d` 且证明 `f(d) = z`。 |
| 可能阻塞的抽样主体 | 固定合法样本 `d` 后，`B(d,z)` 表示主体能完成且返回 `z`。某个样本的像可以为空。 | `CheckDrawImage` 递归检查每个合法样本的主体精确像，证明 `B(d,z) → Q(z)`，又为每个 `Q(z)` 构造合法 `d` 和 `B(d,z)`。 |

算术子项用已有的操作语义组合。变量从行中读取，字面量给出自身，`IAdd` 将两个整数操作数的值相加。`add_integer_run`、`less_integer_run` 分别给出带符号加法和比较结果。它们覆盖了相应 CoreLang 模板内部的 application，例如 `add_nat a b = tapp (iterate TNat a successor) b` 由 `iterate_correct` 和 `succ_run` 证明。`integer_term_runs` 组合这些结论，`if_test_exact` 将 guard 返回的布尔值交给所选分支。`source_exact` 说明 `op_natGen` 的所有自然数编码恰好覆盖整个有符号域，经过 `natural_integer` 转换的抽样恰好覆盖非负整数。`choice_term_exact` 用 let 的求值分解和 opening 引理，把这些局部结果连接到开放项的多步求值。该路径的 application 证据限于已有运行定理覆盖的模板。[IntegerExpressions](../CoreLang/theories/IntegerExpressions.v) · [IntegerOperations](../CoreLang/theories/IntegerOperations.v) · [NatIteration](../CoreLang/theories/NatIteration.v)

讲义第 2.5 节的 `covers(e,R)` 在某个 store 有完成执行时才要求该 store 的完整结果集合为固定的 `R`。这里的 `checks r p Q` 要求在当前行上无条件精确，因而也必须为没有完成执行的行证明 `Q` 为空。它允许 `Q` 随行变化。提升到分离目标时，再由 `stable_on` 限制哪些行必须有相同范围。G3 使用这个差别让下界随公开列变化。这个充分条件可能拒绝在某些行从不返回、在其他行有完成执行的程序，即使它满足完成执行下的分离。

## G1 与 G3 的逐项推导

**G1 · 有符号平移**

1. `DrawInteger draw addition` 中，抽样 `y` 可以取任意整数。`addition` 的两个操作数是 `IVar high` 和 `IVar draw`。在扩展的行中，加法合成 `f(y) = r(high) + y`。
2. 抽样节点以全集为 `Q`。正向 VC 对每个 `y` 成立。反向 VC 给定任意 `z`，取 `y = z − r(high)`。代入后结果恰为 `z`，即使所需的 `y` 为负也合法。
3. `Q` 独立于输入。局部精确像证明与空公开集上的稳定性一同交给 `ChoiceRanges.coverage`，得到 `choice_coverage_vc`。最终 `choice_separates` 给出原目标所需的 `completed_nat_separation`。[UnboundedInteger.shift](../ContextTyping/examples/UnboundedInteger.v)

**G3 · 公开下界**

1. 外层 `NaturalInput (IVar low)` 绑定 `minimum`。记其值为 `m`。若 store 中公开列是原始自然数 `vnat l`，则 `encode_nat (read_integer s low) = l`，故 `m = Z.of_nat l ≥ 0`。秘密列仍按带符号整数读取。[PublicMinimum.source_observations](../ContextTyping/examples/PublicMinimum.v)
2. 对 `m < high` 的分支，抽样 `t ≥ 0`，主体合成 `f(t) = m + t`。在 `t = 0` 时得到候选下界 `m`。正向由 `t ≥ 0` 得 `m + t ≥ m`。反向给定 `z ≥ m`，取 `t = z − m ≥ 0`。
3. 在 `high ≤ m` 的分支，外层 `CheckWhen` 传入同一个 `Q(z) ≡ z ≥ m`。两个 `IReturn` 分别合成抽样值 `x` 和绑定值 `m`，内层条件合成为 `if m < x then x else m`，即 `max(m,x)`。两个比较分支都保证返回值至少为 `m`。反向取 `x = z`，由 `z ≥ m ≥ 0` 知其合法。当 `z = m` 时比较走 else，仍返回 `z`。
4. 令 `Qᵣ` 和 `Qₜ` 分别表示两行 `r,t` 上的结果谓词。公开列相等时，两行有相同的下界 `m`，故 `Qₜ(z) → Qᵣ(z)`。`ChoiceRanges.fiber_coverage` 用这一稳定性导出 `fiber_coverage_vc`，再由 `choice_fiber_separates` 得原目标的 `completed_fiber_separation`。例如 `l = 3` 时可以在 `high = 2` 的右支抽到 8，也可以在 `high = 7` 的左支抽到 5，两条执行均返回 8。[PublicMinimum.expression](../ContextTyping/examples/PublicMinimum.v)

## VC 与证明边界

`synth_point_exact` 证明合成表达式准确描述确定性主体的唯一结果。`checks_exact` 对局部推导作归纳，得到 `choice_outputs r p (int_value z) ↔ Q(z)`。正向确保所有完成结果落在候选内，反向确保其中每个值确实可达。对合成为确定性表达式的主体，若候选本身已提供逆像，Ltac 直接提取见证。否则依次尝试 `z`、`z − f(0)`、`f(0) − z`，还可以根据各条返回路径选择不同的平移逆像。展开分支条件后，用 Rocq 的等式推理和 `lia` 证明抽样约束与结果等式。稳定性证明只可利用公开集合中成员的跨行相等。`choice_world_results` 最后证明，对当前 world 的每份 store，整数行给出的结果恰好是开放项在该 store 上的完成结果。[局部证明、求解器与 world 桥接](../ContextTyping/theories/IntegerChoices.v)

`shift_image` 和 `minimum_image` 直接调用 `derive_choice_range` 构造上述精确像的推导。`shift_separation` 和 `minimum_separation` 直接调用 `check_choice_separation`，在原环境和目标列上分别证明全局分离和 fiber 内分离。这四个证明的目标分别是局部 `checks` 和语义分离，均无需通过 `ModeChecking` 搜索。另有 `shift_verified` 和 `conditional_separation` 从统一入口检查两个开放项。这些正向证明独立于源程序的 `G1_GNI`、`G3_GNI`。[G1 推导](../ContextTyping/examples/UnboundedInteger.v) · [G3 推导](../ContextTyping/examples/PublicMinimum.v) · [源程序](../ContextTyping/examples/FirstOrderNI.v)

### 和统一 API 的核对

`SecurityChecker.inspect` 的合成部分给出 `synthesized_choice Γ p`，即带有 `runs false false p` 公式的原生 Over 类型。它的 support 包含环境中的自由列和结果列。对被选中的行和结果，`checked_runs` 证明运行公式成立当且仅当局部谓词 `Q` 成立。具体行上的这个等价没有将 Over 本身改成一个要求可达性的类型。

`inspect` 还返回一个混合公式 `mix keys p`。在共享公开列且两次执行均完成的前提下，需要在第一行重建第二行的结果。`checked_mix` 用第二行的正向包含、公开稳定性及第一行的反向覆盖依次证明这个公式。G1 取空列，G3 取 `[low]`。两条测试分别检查实际合成类型、义务列表恰有这一个公式及其有效性。默认的分离检查直接使用同一局部证据，无需把这个公式交给外部求解器。另有秘密分支交换加法顺序和公开分支选择不同常数的测试。[公式解释与桥接](../ContextTyping/theories/QuantifiedVC.v) · [两个 API 报告与组合测试](../ContextTyping/examples/ChoiceRangeComposition.v) · [公开条件](../ContextTyping/examples/PublicMinimum.v)

### 评审中的三个回归

[评审及原始查询](https://github.com/Sdywolf/UnderLogicAndType/pull/33#pullrequestreview-6381099480) · [独立范围证明和统一入口断言](../ContextTyping/examples/ChoiceRangeComposition.v)

在 Rocq 9.1.1 中对相同开放环境和目标调用 `SecurityChecker.verdict CompletedExecutions`。基线 `4fd0600` 的三项均为 `Verified`，首版 `f4c177d` 均为 `Unknown`，修复后三项均恢复为 `Verified`。对这三条查询改用 `TotalCorrectness` 时均得到 `Unknown`。

| 查询 | 候选范围与见证 | 稳定性 |
| --- | --- | --- |
| `p` 丢弃样本，返回 low | 取 `z = f(0) = r(low)`。每个样本都返回该值，零在两个抽样域内都合法。 | 公开列相等即可。把返回值换成 high 后检查失败。 |
| `q` 公开条件选分支 | 若 `r(low) < 0` 则可返回任意整数，见证是 `z − r(high)`。否则只能返回 1。 | 同一 fiber 的行选择同一支，因此允许两支范围不同。若按 high 选支则无法证明稳定性。G3 仍优先用共同范围。 |
| `s` 大于 9 的抽样阻塞 | `B(d,z) ≡ d ≤ 9 ∧ z = d`，所以 `Q(z) ≡ z ≤ 9`。反向取 `d = z`。 | 固定上界与输入无关。若改为 high，仍能证明单行范围 `z ≤ r(high)`，但 `secret_cap_unstable` 证明两行之间的覆盖条件为假。 |

`uses_sample` 只指导搜索。即使抽样值出现在条件中，两支也可能总是返回同一个值。`check_choice_image` 在前面的候选失败后，还会为可合成表达式的抽样尝试单点像，照常检查两个方向和稳定性。`redundant_draw_guard` 覆盖了这种情况。

对于含有 `Block` 的主体，自动化用 `sample_choice (r[x ↦ d]) body [] = Some z` 提议 `B(d,z)`。返回 `None` 也可能因为后续抽样缺少样本，所以必须对每个合法 `d` 构造 `checks (r[x ↦ d]) body (B d)`，才可使用这个提议。

### 阻塞路径中的整数平移

[后续评审](https://github.com/Sdywolf/UnderLogicAndType/pull/33#discussion_r4954418112) 将 `s` 中成功路径的返回值改为 `d + 1`。若只尝试 `d = z`，每个完成结果都会比目标大 1。在相同的 G1 开放环境和目标下，基线 `4fd0600` 的完成执行判定为 `Verified`，`63afdcc` 退化为 `Unknown`。

`return_offsets` 将抽样变量暂时绑定到零，收集 `WhenLess` 两支中各个 `Emit` 表达式的值。它沿确定性输入绑定更新当前行，跳过 `Block` 和需要新样本的绑定。即使样本零在实际执行中会阻塞，也能从返回表达式取得平移量。对目标结果 `z`，`partial_candidate` 提议样本 `z` 以及每个偏移量 `c` 对应的 `z − c`。候选范围要求其中至少一个样本 `d` 满足 `source_allows r src d ∧ B(d,z)`，包括原程序从入口到返回值的全部分支条件。

`partial_candidate_witness` 从上述条件提取合法见证。`CheckDrawImage` 还要求证明主体精确像、每个合法样本的完成结果均落在候选范围内，再由 `stable_on` 检查跨行稳定性。即使收集到不可达分支的偏移量，也必须通过这些检查。共同范围、按分支选取范围、单点像和下文的不动点策略在这个阻塞例中会给出相同的候选。搜索在展开候选后比较它们，避免重复检查同一范围。[局部规则与自动化](../ContextTyping/theories/IntegerChoices.v)

| [回归](../ContextTyping/examples/ChoiceRangeComposition.v) | 完成条件与输出 | 精确像与逆像 |
| --- | --- | --- |
| `capped_successor` | 有符号样本 `d ≤ 9` 时返回 `d + 1` | `z ≤ 10`，取 `d = z − 1`。边界 10 来自样本 9。 |
| `shifted_naturals` | 自然数样本 `d > 1` 时返回 `3 + d` | `z ≥ 5`，取 `d = z − 3 ≥ 2`。样本零会阻塞。 |

两例都直接用 `derive_choice_range` 证明精确像，并在统一入口得到 `Verified`。评审原例的 `TotalCorrectness` 仍为 `Unknown`。

`split_shift_image` 还检查了需要两个不同逆像的情况。负样本返回 `d − 1`，从 0 到 9 的样本返回 `d + 1`。两个分支的并集为 `z ≤ −2 ∨ 1 ≤ z ≤ 10`。若不重新检查路径条件，就可能错误地把 −1 或 0 包含在内。

`shifted_cap` 用同一个上界分别测试公开偏移和秘密偏移。前者在同一 fiber 内保持稳定。G2 的偏移量是秘密输入 high。即使可以对单行取 `d = z − high`，该行也只能产生 `z ≤ high + 9` 的结果。改变 high 会改变上界，原反例仍然成立。

### 有符号抽样后取最小值或最大值

[复审中的两个程序](https://github.com/Sdywolf/UnderLogicAndType/pull/33#pullrequestreview-6382451492) 都能合成确定性主体。以行 `r` 上的返回函数 `fᵣ(d)` 表示主体对样本 `d` 的结果。最小值和最大值会把整个整数域映到半直线，全集和单点像都不精确。前面的策略失败后，`candidate_using` 可改用 `fixed_point_candidate`，提议

`Qᵣ(z) ≡ source_allows r src z ∧ z = fᵣ(z)`。

`CheckDraw` 要求正向证明每个合法样本的结果仍是合法样本，且再次代入时结果不变。反向取 `d = z`，上述两个条件分别证明样本合法和结果相等。只有公开列相等能保证跨行稳定性时，才能从这个局部推导得到覆盖。

| [回归](../ContextTyping/examples/ChoiceRangeComposition.v) | 精确像 | 跨行检查 |
| --- | --- | --- |
| `min(d, 9)` | `z ≤ 9` | 上界是常数，`clipped_draw_coverage` 无需行相等假设。 |
| `max(d, low)` | `r(low) ≤ z` | `public_floor_coverage` 用两行的 low 相等匹配下界。 |
| `max(d, high)` | `r(high) ≤ z` | 固定 low，将 high 从 0 改为 1 后无法重建结果 0。`secret_floor_unstable` 证明该覆盖条件为假。 |

前两个程序在基线 `4fd0600` 的完成执行模式均为 `Verified`，在 `63afdcc` 和仅修复阻塞路径的 `521c07b` 均为 `Unknown`。加入不动点候选后两者恢复为 `Verified`。秘密下界仍为 `Unknown`。全正确性模式下三项均为 `Unknown`。

### 确定性主体的分支逆像

[行内评审](https://github.com/Sdywolf/UnderLogicAndType/pull/33#discussion_r4955131263) 的程序对有符号样本 `d` 作一次比较。令阈值为 `k`。当 `d < k` 时返回 `d + 1`，否则返回 `d + 2`。两支都能完成，`synth_point` 能合成一个确定性表达式，但在零点求值只会看到其中一个偏移量。

| 路径 | 正向包含 | 给定结果 z 时的合法样本 |
| --- | --- | --- |
| `d < k` | 整数 `d ≤ k − 1`，所以 `d + 1 ≤ k`。 | 当 `z ≤ k`，取 `d = z − 1 < k`。 |
| `k ≤ d` | `k + 2 ≤ d + 2`。 | 当 `k + 2 ≤ z`，取 `d = z − 2 ≥ k`。 |

因此精确像为 `z ≤ k ∨ k + 2 ≤ z`。唯一缺失的整数是 `k + 1`。在评审原例中，`k = 0`，故 0 和 2 均可达，1 不可达。全集包含了 1，单点像漏掉了 0，而这个函数没有不动点。

原有候选失败时，`candidate_with_draw` 把抽样主体交给 `partial_candidate`，即使它能合成确定性表达式。`return_offsets` 在两个 `WhenLess` 分支分别得到 1 和 2，再用原主体逐一检查逆像。`partial_point_witness` 通过 `sample_choice_sound` 和 `synth_point_exact` 把通过检查的样本转成 `CheckDraw` 所需的逆向证据。正向包含和跨行稳定性仍分别证明。[局部规则](../ContextTyping/theories/IntegerChoices.v) · [回归证明](../ContextTyping/examples/ChoiceRangeComposition.v)

在 G3 原始环境与目标下，`piecewise_shift_coverage` 和 `public_piecewise_shift_coverage` 直接调用 `check_choice_image`。阈值为 0 或公开列 low 时，同一 fiber 的两行缺失相同的整数。统一入口在基线 `4fd0600` 均为 `Verified`，在 `041fce6` 均为 `Unknown`，本次恢复为 `Verified`。若用秘密列 high 作阈值，结果 1 在 high 为 1 时可达，在 high 为 0 时不可达。`secret_piecewise_shift_unstable` 证明固定 low 后的覆盖仍失败，统一入口保持 `Unknown`。三项全正确性判定均为 `Unknown`。

[仓库作者的复审](https://github.com/Sdywolf/UnderLogicAndType/pull/33#pullrequestreview-6383073303) 还在抽样主体外包了一层 `if 0 < 0 then Block else …`。`wrapped_piecewise_shift_outputs` 用 `reflexivity` 证明任意行和返回值的 `choice_outputs` 不变。这个包装会使 `synth_point` 失败，所以 `041fce6` 可以借助 `CheckDrawImage` 验证包装版本，却不能验证直接版本。本次两者分别从统一入口得到 `Verified`，去掉不可达分支不会再丢失分支见证。

同一程序还可用 `Emit (IIfLess …)` 写出。`piecewise_shift_expr_term` 通过定义相等证明两种写法产生相同的 CoreLang 项。`expression_offsets` 递归收集表达式条件两支的偏移，遇到其他表达式则对整个表达式求值，例如不会继续拆分 `ILet` 内的条件。两种写法各自从统一入口验证，后者没有改写为前者再调用检查器。内联写法在基线和 `041fce6` 均为 `Unknown`，本次为 `Verified`。

### 负例和论文范围

| 对照 | 可检查的结论 |
| --- | --- |
| G1 改为自然数抽样 | 可达范围收缩为 `z ≥ high`。例如 `high = 0` 可返回 0，`high = 1` 无法返回 0。 |
| G3 去掉公开相等 | 下界随输入变化，例如 `m = 3` 可返回 3，`m = 5` 无法返回 3。`empty_public_coverage_fails` 反驳原程序的无条件跨行 VC。 |
| G3 只把加法支改为有符号抽样 | 加法支可以返回 `m − 1`，同一公开输入的最大值支无法匹配。 |
| G2 保留原有上界 `draw ≤ 9` | 两个输入的 `high` 为 10 和 11，均抽到 9，分别返回 19 和 20。第一行的每个完成结果都至多为 19。两种模式均有 `Refuted` 证据。 |

前三个对照分别证明相应匹配 VC 为假，并检查统一入口的结果与 `Verified` 不同。判为 `Refuted` 还需要满足环境的反例 world 及缺失结果的证明，G2 的 `bounded_counterexample` 给出了这样的可检查数据。[ChoiceRangeControls](../ContextTyping/examples/ChoiceRangeControls.v) · [G2 反例](../ContextTyping/examples/UnboundedInteger.v)

论文可声称，对 G1 和 G3 的原开放项，给定分离目标后，检查器能沿程序结构构造精确像证据，借助局部算术 VC 及公开稳定性证明完成执行的分离。目标中的秘密列、公开列和检查模式由调用者给定。候选选择和算术见证搜索只覆盖部分程序。需要除法等其他逆像的主体或嵌套抽样可能仍需额外的局部证明。自动化失败时仍可显式提供满足双向 VC 的证据。讲义第 2 章的基本规则说明信息流向，第 8、9 章的跨行匹配在这里由局部 VC 实现。G1 与 G3 的完成执行模式为 `Verified`，全正确性仍为 `Unknown`。

## 复现与结果

使用仓库的 [Rocq 环境](../README.md)（本次为 Rocq 9.1.1 和 OCaml 4.14.2），在项目根目录运行。以下给出构建和聚焦两个回归模块的内核检查命令。全仓检查还将 `_CoqProject` 中的全部模块传给 `rocq check -silent`。

```bash
rocq makefile -f _CoqProject -o Makefile
make -j5
rocq check -silent $(awk '/^-R /' _CoqProject | xargs) \
  ContextTypingExamples.ChoiceRangeComposition ContextTypingExamples.ChoiceRangeControls
python3 -B -m unittest tools.test_evaluate_security
python3 -B tools/evaluate_security.py --jobs 2 --output /tmp/niBranch33matrix.json
python3 -B tools/evaluate_security.py --jobs 2 H5_invariant G4_precise --output /tmp/niBranch33extras.json
```

全仓 215 个模块构建和内核检查通过。评测工具的两个集成测试通过。22 个完整目标在完成执行模式得到 17 个 `Verified`、5 个 `Refuted`，全正确性模式得到 18 个 `Unknown`、4 个 `Refuted`。额外的 H5 不变式和 G4 精确范围目标均为 `Verified` / `Unknown`。下表给出本次两线程评测的语句 elaboration / 证明检查及闭合耗时（秒），不含整个文件的编译时间。

| 原始目标 | CompletedExecutions | TotalCorrectness |
| --- | --- | --- |
| G1 | Verified 0.044 / 0.012 | Unknown 0.141 / 0.000 |
| G2 | Refuted 0.451 / 0.049 | Refuted 0.412 / 0.085 |
| G3 | Verified 0.134 / 0.029 | Unknown 0.002 / 0.000 |

为单独比较 G2，在两个已构建的版本上依次使用 `python3 -B tools/evaluate_security.py --jobs 1 G2` 复测。完成执行与全正确性两种模式的语句 elaboration 耗时在 `63afdcc` 分别为 0.239、0.206 秒，在 `041fce6` 分别为 0.557、0.373 秒。去重后仍需检查更多逆像。这是单次测量，数值受机器负载影响。

在已构建的环境中执行以下 Rocq 命令可以区分局部定理与 world 层证明的依赖。

```coq
From ContextTyping Require Import IntegerChoices QuantifiedVC.
From ContextTypingExamples Require Import UnboundedInteger PublicMinimum ChoiceRangeComposition ChoiceRangeControls.
Print Assumptions ChoiceRanges.synth_point_exact.
Print Assumptions ChoiceRanges.checks_exact.
Print Assumptions ChoiceRanges.coverage.
Print Assumptions ChoiceRanges.fiber_coverage.
Print Assumptions QuantifiedVC.checked_runs.
Print Assumptions QuantifiedVC.checked_mix.
Print Assumptions UnboundedInteger.shift_image.
Print Assumptions PublicMinimum.minimum_image.
Print Assumptions ChoiceRangeComposition.shift_obligation.
Print Assumptions ChoiceRangeComposition.minimum_obligation.
Print Assumptions ChoiceRangeControls.natural_shift_loses_coverage.
Print Assumptions ChoiceRangeControls.empty_public_coverage_fails.
Print Assumptions ChoiceRangeControls.signed_addition_coverage_fails.
Print Assumptions UnboundedInteger.shift_separation.
Print Assumptions PublicMinimum.minimum_separation.
Print Assumptions ChoiceRangeComposition.discarded_signed_image.
Print Assumptions ChoiceRangeComposition.public_guard_image.
Print Assumptions ChoiceRangeComposition.capped_draw_image.
Print Assumptions ChoiceRangeComposition.secret_cap_image.
Print Assumptions ChoiceRangeComposition.secret_cap_unstable.
Print Assumptions ChoiceRanges.partial_candidate_witness.
Print Assumptions ChoiceRangeComposition.capped_successor_image.
Print Assumptions ChoiceRangeComposition.shifted_naturals_image.
Print Assumptions ChoiceRangeComposition.split_shift_image.
Print Assumptions ChoiceRangeComposition.clipped_draw_image.
Print Assumptions ChoiceRangeComposition.clipped_draw_coverage.
Print Assumptions ChoiceRangeComposition.public_floor_image.
Print Assumptions ChoiceRangeComposition.public_floor_coverage.
Print Assumptions ChoiceRangeComposition.secret_floor_image.
Print Assumptions ChoiceRangeComposition.secret_floor_unstable.
Print Assumptions ChoiceRanges.partial_point_witness.
Print Assumptions ChoiceRangeComposition.piecewise_shift_image.
Print Assumptions ChoiceRangeComposition.piecewise_shift_coverage.
Print Assumptions ChoiceRangeComposition.piecewise_shift_expr_term.
Print Assumptions ChoiceRangeComposition.wrapped_piecewise_shift_outputs.
Print Assumptions ChoiceRangeComposition.public_piecewise_shift_image.
Print Assumptions ChoiceRangeComposition.public_piecewise_shift_coverage.
Print Assumptions ChoiceRangeComposition.secret_piecewise_shift_image.
Print Assumptions ChoiceRangeComposition.secret_piecewise_shift_unstable.
```

局部定理（含 `partial_candidate_witness` 和 `partial_point_witness`）、两种条件写法的定义等式、不可达分支的观察等价证明、原例和评审回归的精确像证明、四条覆盖证明及六条覆盖反证均报告 `Closed under the global context`。两个 API 报告的义务证明以及两条 world 层分离证明仅依赖已有的 `ProofIrrelevance.proof_irrelevance`。G2 的 world 反例沿用已有的证明无关性、函数外延性及命题外延性。本次未引入新的可信假设。

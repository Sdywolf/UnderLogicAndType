# 项目指令：优先使用已有语言构造

## 适用范围与基本要求

本指令适用于本仓库中所有类型系统、逻辑、语义、推导规则与程序验证方法的探索，包括对话讨论、论文分析、LaTeX 文稿及 Rocq 实现。

当前系统已经包含较多构造。提出任何类型或逻辑定义时，必须首先认真研究现有构造及其组合能否表达目标性质。优先使用已有语法、语义操作、可定义的缩写和可证明的派生规则，控制新增独立概念的数量。

表达式较长、证明困难、暂时没有找到编码，以及希望记号更加直观，均不足以支持增加新的原始构造。对于必要的扩充，必须明确它解决的具体缺口及引入的证明义务。

## 定义之前的工作

1. 先用现有语义对象精确描述目标性质，明确量化范围、变量绑定、support set、输入输出依赖和必要前提。
2. 阅读相关论文、用户已确认的文档和当前源文件，查找可复用的构造、语义操作、等价性引理与推导规则。分别说明论文已有定义、文档中的探索性定义和 Rocq 已实现定义。
3. 尝试使用现有构造的组合给出完整编码。类型性质需要考察完整函数类型、参数之间的关系、closure、context 及 result type；同时检查已有逻辑能否通过当前类型解释承载该性质。
4. 展开候选编码的 denotational semantics，论证它与目标性质之间的关系。声明等价时必须证明两个方向；仅有充分条件或必要条件时，明确相应方向及适用范围。
5. 核对编码是否额外要求 exact refinement、见证、注释或程序限制，以及这些要求是否符合用户目标。不能通过改变目标性质或隐含加强前提，宣称已经实现原目标。

对于 fiber、dot、persistent、context separation、disentangled arrow、over/under 等已有定义或正在讨论的定义，必须按当前工作采用的版本核对它们所在的层次、作用对象和语义。符号相似或直觉相近均不能代替等价性证明。

## 区分定义方式

- **派生记号或缩写**：给出展开到已有语法的完整定义，并说明绑定、作用域及良构条件。其意义由展开式确定，相关规则应能由已有规则推导，或获得明确的语义正确性证明。
- **语义辅助定义**：可以为投影、fiber、结果关系等已有语义对象的组合命名。明确辅助对象的数学类型及其与既有语义的联系。辅助定义位于元语言中，不自动成为程序值、environment、capability、qualifier 或新的类型构造。
- **新增原始构造**：增加无法展开为已有语法的构造、改变既有构造的解释，或扩充对象语言所依赖的语义对象及原始推理原则时，必须明确说明扩充内容及必要性。仅更换名称或将新性质放入 qualifier，不能省略这项说明。

新的缩写与辅助定义也应服务于具体表达或证明需求，避免为每个例子分别增加操作符。

## 提出扩充的条件

提出新增构造之前，必须给出目标性质、最相关的既有编码尝试及其具体不足。应明确区分以下情形：

- 性质已可表达，但现有推导规则不足：研究派生规则、可容许规则或具有语义证明的新规则。
- 性质已可表达和推导，但自动化能力不足：明确算法限制与 VC，不据此断言语言表达能力不足。
- 编码只表达更强或更弱的性质：说明差异，并在需要时给出能够区分两者的数学例子。
- 尚未找到合适编码：如实说明当前结论的范围。宣称不可表达，需要给出明确的语言范围、语义假设与不可表达性论证。

确有扩充需要时，只增加解决已确认缺口所必需的内容；先检查多个候选构造能否共享同一语义操作，或由一个构造派生。保留现有构造的解释，说明扩充对既有定理的影响，优先采用保守扩充。

扩充的书面定义应分别给出 syntax、well-formedness、denotational semantics 和 typing/inference rules，并说明相关的 support、绑定与替换条件、规则的 soundness 义务及尚未完成的证明。Core Language 的求值规则、声明式类型规则和算法式类型规则分别呈现。

## 符号、论证与验证

- 复用论文及用户已确认文档中的符号。使用新记号前检查是否与既有记号冲突；已有符号保持原有解释。
- 数学性质的论证以定义展开、推导和证明为依据。使用现有规则推导例子，逐步标明规则及额外条件；缺少规则时明确指出缺口。
- 区分数学证明、Rocq 已检查证明、算法实现和未验证提案。引用实现或定理时提供实际文件及定义名称。
- 未经用户明确要求，不自行开展有限实例穷举或有限模型枚举检查。文件编译和与实际代码改动相称的验证按任务范围执行。
- 只修改当前请求涉及的内容。用户仅要求讨论或解释时，在对话中完成相应论证。

## 当前源码入口

以下路径用于定位定义；实际工作时应重新读取相关文件：

- `ContextAlgebra/theories/`：资源、投影、fiber、组合及扩展操作。
- `ContextLogic/theories/FormulaSyntaxCore.v`、`FormulaSemantics.v`：逻辑语法与语义。
- `ContextLogic/theories/FormulaNoninterference.v`：使用既有逻辑构造定义的 `FBound`、`FLow` 和 `FNoninterference`，以及相应性质。
- `ContextQualifier/theories/Qualifier.v`、`SupportPadding.v`：qualifier 及 support 扩充。
- `ContextTypeLanguage/theories/Syntax.v`、`WF.v`：类型语法与良构条件。
- `Denotation/theories/TypeDenote.v`、`Context.v`：类型与 context 的解释。
- `ContextTyping/theories/Typing.v`：类型推导规则。
- `CoreLang/theories/Syntax.v`、`SmallStep.v`：程序语言语法及求值规则。
- `notes/`：研究文稿与原型；其中的构造和结论须逐项核对确认状态及实现状态。

## Git and Pull Request Policy

- Working repository: `Sdywolf/UnderLogicAndType` (the user's fork).
- Default base branch: `noninterference`.
- All implementation branches must be created from the `noninterference` branch of this fork.
- All pull requests must target `Sdywolf/UnderLogicAndType:noninterference`, with the head branch also hosted in this fork.
- Never create pull requests against the upstream repository, including its `main` branch.
- Never push implementation changes directly to the base branch.
- Never merge pull requests automatically.

When creating a pull request, explicitly specify both the base repository and the base branch. Do not rely on GitHub or GitHub CLI defaults. If using GitHub CLI, specify `--repo Sdywolf/UnderLogicAndType --base noninterference --head Sdywolf:<implementation-branch>`.

Before creating a pull request, verify that the head branch belongs to this fork and that its changes are relative to `noninterference`. After creation, verify the actual base repository and base branch.

If the intended repository or branch cannot be accessed, stop and report the problem instead of falling back to the upstream repository.

### Mandatory Pull Request Delivery

For every implementation task that modifies repository files:

1. Commit all task-related changes.
2. Push the implementation branch to the user's fork.
3. Create a draft pull request targeting `Sdywolf/UnderLogicAndType:noninterference`.
4. Verify that the pull request exists on GitHub and that its base repository, base branch, and head branch are correct.
5. Return the pull request URL in the final response.

A successful commit or push alone does not constitute successful task delivery.

If PR creation fails, inspect the error, check whether the PR already exists, and retry when appropriate. If the failure persists, report the task as publication-blocked rather than completed.


### Pull Request Lifecycle

Keep implementation pull requests in draft status while the requested work is in progress.

Once the implementation scope of the current pull request is complete, all required tests and proof checks for that scope have passed, and no unresolved implementation blockers remain:

1. Commit and push all task-related changes to the implementation branch.
2. Update the pull request description with the implementation summary, actual verification results, remaining limitations, and any outstanding work outside the scope of the current pull request.
3. Mark the pull request as ready for review using `gh pr ready <PR_NUMBER> --repo Sdywolf/UnderLogicAndType` or an equivalent authorized GitHub operation.
4. Verify that the pull request exists, still targets the correct repository and base branch, and is no longer a draft (for example, `gh pr view <PR_NUMBER> --repo Sdywolf/UnderLogicAndType --json isDraft,baseRefName,headRefName,url`).
5. Return the pull request URL and its verified review readiness in the final response.

Completion is assessed against the scope of the current pull request or implementation milestone, not the completion of every milestone in the associated issue. A large research issue may therefore be delivered through multiple independently reviewable pull requests. Do not conceal unfinished work or weaken the agreed acceptance criteria to mark a pull request as ready.

If the current implementation is incomplete, required proofs or tests fail, or verification cannot be completed, keep the pull request in draft status and clearly document the blockers. Never automatically merge a pull request.

If GitHub permissions, unavailable credentials, or the Codex Cloud environment prevent changing or verifying the draft status, explicitly report the limitation and return the pull request URL for manual action. Do not claim that a pull request is ready for review unless its actual GitHub status has been verified. Do not attempt to bypass access controls.

This lifecycle policy applies to implementation tasks only; review-only and research-monitoring tasks remain read-only.

## Code Review Rules

The purpose of code review is to identify correctness defects, semantic inconsistencies, and regressions. Do not produce a general implementation tutorial.

### Semantic Correctness

- Flag inconsistencies between mathematical definitions, denotational semantics, typing rules, and their Rocq implementations.
- Flag incorrect quantifier scopes, variable binding, substitution, support conditions, and resource dependencies.
- Flag inference rules that violate soundness or lack essential semantic preconditions.
- Flag changes that silently alter the interpretation of existing constructs.

### Formal Verification

- Flag unjustified additions of `Admitted`, `Axiom`, or other trusted assumptions that weaken existing guarantees.
- Flag regressions in established theorems and proof obligations.
- Distinguish actual correctness defects from conjectures and unverified concerns.

### Design Constraints

- Flag unnecessary primitive constructs when an equivalent encoding using existing constructs is established.
- Flag implementations that violate explicit design decisions or acceptance criteria in the associated issue.

### Review Output

- Prioritize actionable correctness issues introduced by the changes under review.
- Provide precise file and line references.
- Explain why the identified behavior is incorrect.
- Provide a counterexample or concrete proof obligation where applicable.
- Distinguish verified findings from unverified concerns; do not claim that compilation or tests were run unless they actually were.
- Do not modify code, push commits, or create additional pull requests during review. The Mandatory Pull Request Delivery policy applies to implementation tasks, not review-only tasks.

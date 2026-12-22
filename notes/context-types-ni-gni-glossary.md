# Context Types 与 NI/GNI 术语表

[程序与求值](#程序与求值) · [资源](#资源) · [Context Logic](#context-logic) · [类型与上下文](#类型与上下文) · [声明式规则](#声明式规则)

[观察与可达性](#观察与可达性) · [NI 与 GNI](#ni-与-gni) · [结果类型](#结果类型) · [双向推导与检查](#双向推导与检查) · [高阶契约](#高阶契约)

## 程序与求值

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 核心语言 · core language | $\lambda C$ | 论文中的确定性语言，采用按值调用和单子范式（MNF）。 |
| 非确定性扩展 · nondeterministic extension | $\lambda C^{+}$ | 在 $\lambda C$ 中加入非确定性生成器。 |
| 程序项、表达式 · term, expression | $e$ · `tm` | 可以求值的程序语法对象。 |
| 值 · value | $v$ · `value` | 包括变量、常量和函数值。 |
| 变量 · variable | $x,y,z$ | 指代绑定的值。 |
| 数据构造器 · data constructor | $d$ | 论文中构造数据值的符号，如列表的 Cons。 |
| 原语操作 · primitive operation | $\mathsf{op}$ · `prim_op` | 由语言直接给出求值规则的操作。 |
| 函数抽象 · abstraction | $\lambda x:s.e$ · `vlam` | 在函数体 $e$ 中绑定类型为 $s$ 的形参 $x$。 |
| 递归函数 · recursive function | $\mathsf{fix}\ f.\lambda x.e$ · `vfix` | 函数体中的 $f$ 指代函数自身。 |
| 闭包 · closure | $\mathsf{let}\ f=\lambda x.e\ \mathsf{in}\ e'$ 中的 $f$ | 函数值保留其捕获的外层绑定。若该绑定来自一次非确定选择，后续对同一闭包的调用共享该选择的结果。 |
| 非确定选择 · nondeterministic choice | $e_1\oplus e_2$ · 观察计算中的 `choose` | 执行任一分支，可达结果集合为两侧结果集合的并。 |
| 自由变量集 · free variables | $\mathrm{FV}(e)$ · `fv_tm` | 在 $e$ 中自由出现的变量集合。集合为空时称 $e$ 闭合。 |
| 替换 · substitution | $e[x\mapsto v]$，$e[v/x]$ · `tm_subst` | 用 $v$ 替换 $e$ 中自由出现的 $x$，避免变量捕获。 |
| 打开绑定体 · opening | $b[x]$ · `open_tm` | 推导伪代码用新鲜自由变量 $x$ 打开绑定体 $b$。 |
| 一步归约 · small step | $e\longrightarrow e'$ · `step` | 程序执行一步后得到 $e'$。 |
| 求值到返回值 · evaluation to a value | $e\hookrightarrow^{\ast}v$，$e\longrightarrow^{\ast}\mathsf{ret}\,v$，$e\Downarrow v$ · `steps e (tret v)` | 存在一条经过零步或多步返回 $v$ 的执行。 |
| 环境中的求值 · evaluation in a store | $\sigma\vdash e\Downarrow v$，$\sigma(e)\hookrightarrow^{\ast}v$ · `tm_eval_in_store σ e v` | 用环境 $\sigma$ 实例化开放项后可以返回 $v$。 |
| 必然终止 · must-termination | $\mathrm{Total}(e)$ · `must_terminating` · 数值片段的 $T(u)$、`totalb u` | 每条执行路径都终止。对数值表示 $u$，`total_exact` 给出布尔检查与其对应程序项的必然终止性之间的等价关系。 |

Zhe Zhou、Benjamin Delaware、Suresh Jagannathan，*Context Types: Bunched Modalities for Unifying Safety and Reachability*（arXiv:2611.13471v1），图 1、第 5 节 · [CoreLang 语法](../CoreLang/theories/Syntax.v) · [小步语义](../CoreLang/theories/SmallStep.v) · [环境求值](../ContextBasicDenotation/theories/TermEval.v)

## 资源

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 环境、赋值 · environment, store | $\sigma:\mathrm{Var}\rightharpoonup\mathrm{Value}$ | 从变量到值的部分映射。$\sigma(x)$ 读取变量，$\sigma[x\mapsto v]$ 更新绑定。 |
| 上下文能力、资源、良构世界 · contextual capability, resource, well-formed world | $r\in\mathcal R$，$m$ · `WfWorld` | 一组非空、同域的环境。$\mathcal R$ 是所有此类资源的集合。 |
| 资源的变量域 · domain | $\mathrm{dom}(r)$ · `world_dom` | 资源中每个环境共同绑定的变量集合。 |
| 投影、限制 · projection, restriction | $r\vert_X$，$r\upharpoonright_X$ · `res_restrict` | $\lbrace\sigma\vert_X\mid\sigma\in r\rbrace$。每份环境只保留 $X$ 中已绑定的变量。 |
| 变量取值集合 · value projection | $r(x)$，$\pi_x(r)$ | $\lbrace\sigma(x)\mid\sigma\in r\rbrace$。元素是值，单列资源投影的元素则是绑定了 $x$ 的环境。 |
| 纤维 · fiber | $\mathrm{Fib}(r,X,\eta)$，$\mathrm{Fiber}(r,X,\eta)$。单变量形式为 $\mathrm{Fib}(r,[x\mapsto v])$、$\mathrm{Fib}(r,x=v)$ · `res_fiber_from_projection` | 对 $\eta\in r\vert_X$，取 $\lbrace\sigma\in r\mid\sigma\vert_X=\eta\rbrace$，保留匹配环境的全部变量。 |
| 相容性 · compatibility | $r_1\uparrow r_2$ · `world_compat` | 两侧各取任意一份环境，它们在公共变量上取值一致。 |
| 资源乘积 · product | $r_1\times r_2$ · `res_product` | 两侧相容时，取所有 $\sigma_1\cup\sigma_2$，其中 $\sigma_i\in r_i$。 |
| 乘积单位元 · unit | $\mathbf 1=\lbrace\varnothing\rbrace$ | 只含空环境的资源。 |
| 资源和 · sum | $r_1+r_2$ · `res_sum` | 两侧变量域相同时取 $r_1\cup r_2$，允许共同的环境。 |
| 资源扩展关系、精化序、Kripke 可达关系 · refinement order, accessibility | $r_1\sqsubseteq r_2$ | $r_1=r_2\vert_{\mathrm{dom}(r_1)}$。扩展可以增加变量，原有变量的全部取值组合保持不变。 |

论文定义 4.1–4.2、第 4.2 节 · [资源代数](../ContextAlgebra/theories/ResourceAlgebra.v) · [资源操作](../ContextAlgebra/theories/ResourceInterfaceCore.v)

## Context Logic

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 满足关系 · forcing, satisfaction | $r\models P$ · `res_models` | 公式 $P$ 在资源 $r$ 上成立。 |
| 语义蕴含 · entailment | $P\models Q$ | 对任意 $r$，若 $r\models P$，则 $r\models Q$。 |
| Kripke 单调性 · Kripke monotonicity | $r\sqsubseteq r'\land r\models P\Longrightarrow r'\models P$ | 公式在资源扩展下保持成立。 |
| 原子公式 · atomic formula | $\mathrm{Atom}(\phi)$ · `FAtom` | 资源在 $\mathrm{FV}(\phi)$ 上的投影恰为满足 $\phi$ 的全部赋值组成的集合。 |
| 恶魔式模态 · demonic modality | $\mathsf{o}\,P$，$\mathsf{D}\,P$ · `FOver` | 存在同域资源 $r'\supseteq r$ 满足 $P$。 |
| 天使式模态 · angelic modality | $\mathsf{u}\,P$ · `FUnder` | 存在非空资源 $r'\subseteq r$ 满足 $P$。 |
| 真 · truth | $\top$ · `FTrue` | 在所有资源上成立。 |
| 假 · falsity | $\bot$ · `FFalse` | 在所有资源上均不成立。 |
| 加法合取 · additive conjunction | $P\land Q$ · `FAnd` | 同一资源同时满足两个公式。 |
| 析取 · disjunction | $P\lor Q$ · `FOr` | 当前资源至少满足其中一个公式。 |
| 加法蕴含 · additive implication | $P\Rightarrow Q$ · `FImpl` | 每个扩展 $r'\sqsupseteq r$ 满足 $P$ 时也满足 $Q$。 |
| 全称量化 · universal quantification | $\forall x.P$ · `FForall` | 论文要求所有引入新鲜变量 $x$ 的资源扩展都满足 $P$。 |
| 存在量化 · existential quantification | $\exists x.P$ | 论文要求至少一个引入新鲜变量 $x$ 的资源扩展满足 $P$。 |
| 分离合取、乘法合取 · separating conjunction, multiplicative conjunction | $P\ast Q$ · `FStar` | 存在相容的 $r_1\models P$ 和 $r_2\models Q$，使 $r_1\times r_2\sqsubseteq r$。 |
| 分离蕴含、乘法蕴含 · separating implication, magic wand | $P\mathbin{-\!\ast}Q$ | 对每个与 $r$ 相容且满足 $P$ 的资源 $r'$，都有 $r'\times r\models Q$。 |
| 公式之和 · sum of formulas | $P\oplus Q$ · `FPlus` | 存在同域资源 $r_1\models P$、$r_2\models Q$，且 $r_1+r_2\sqsubseteq r$。 |
| 绑定引用算子 · binding reference operator | $x\triangleright P$，$X\triangleright P$ · `FFibVars` | 对每个 $\eta\in r\vert_X$，要求 $\mathrm{Fib}(r,X,\eta)\models P[\eta]$。集合形式迭代单变量算子，将固定赋值代入公式。 |
| 持久模态 · persistent modality | $\Box P$ · `FPersist` | 论文要求存在 $\lbrace\sigma\rbrace\sqsubseteq r$ 满足 $P$。Rocq 在 $P$ 的自由变量投影上检查单例资源及公式。 |
| 变量已绑定 · binding assertion | $B_x$ · `FBound x` | $x\in\mathrm{dom}(r)$，具体取值任意。 |
| 取值一致性、投影一致性 · agreement, constancy | $\mathsf{Low}(x)$，$B_x\ast B_x$ · `FLow x`<br>HHL 对投影 $I$ 写作 $\mathrm{Low}(I)$ | 在非空资源上，两个因子都绑定 $x$，相容性迫使所有环境的 $x$ 取值相同。HHL 对任意两条记录比较 $I$ 的取值，空记录集也满足该断言。 |

论文定义 4.3、定理 4.4、定义 5.1 · [公式语法](../ContextLogic/theories/FormulaSyntaxCore.v) · [满足关系](../ContextLogic/theories/FormulaSemantics.v) · [一致性公式](../ContextLogic/theories/FormulaNoninterference.v)

## 类型与上下文

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 基础类型 · base type | $b$ · `base_ty` | 如 $\mathsf{unit},\mathsf{bool},\mathsf{nat}$。 |
| 基本类型 · basic type | $s$ · `ty` | 基础类型或由基本类型构成的函数类型。 |
| 基本类型上下文 · basic type context | $\Sigma$ | 为变量指定基本类型。 |
| 上下文类型、精化类型 · context type, refinement type | $\tau$，推导中的 $A,B$ · `context_ty` | 描述程序在给定上下文中的行为。 |
| 限定词 · qualifier | $\phi$，$q$ · `type_qualifier` | 约束取值的谓词，可引用外层绑定。 |
| 结果变量 · result variable | $\nu$ | 在基础精化的限定词中绑定返回值。例如 $\nu=l+1$ 中的 $l$ 由外层绑定。 |
| 声明支持集 · declared support set | $\mathrm{FV}(\phi)$ · `qual_vars` | 限定词声明观察的变量集合，可以包含不影响谓词真值的变量。绑定结果后，外部支持为 $\mathrm{FV}(\phi)\setminus\lbrace\nu\rbrace$。 |
| 限定词的 dot、支持集扩充 · qualifier dot, support padding | $X.\lbrace\phi\rbrace$ · `qual_pad X q` | 将支持扩大为 $X\cup\mathrm{FV}(\phi)$，在原支持的投影上判定 $\phi$。 |
| 类型擦除 · type erasure | $\lfloor\tau\rfloor$ · `erase_ty` | 去除精化和模态，得到基本类型。 |
| 类型上下文 · type context | $\Gamma$ · `ctx` | 记录变量的类型及绑定之间的组合方式。 |
| 空上下文 · empty context | $\varnothing$ · `Emp`，`CtxEmpty` | 没有变量绑定的上下文。 |
| 类型绑定 · type binding | $x:\tau$ · `x ∷ τ`，`CtxBind x τ` | 在上下文中为 $x$ 指定类型 $\tau$。 |
| 上下文擦除 · context erasure | $\lfloor\Gamma\rfloor$ · `erase_ctx` | 保留每个变量及其擦除后的基本类型。 |
| 依赖合取 · entangled conjunction, dependent conjunction | $\Gamma_1,\Gamma_2$ · `CtxComma` | 两侧在同一资源上成立，右侧可以引用左侧的绑定。 |
| 独立合取、分离上下文 · independent conjunction, separating context | $\Gamma_1\ast\Gamma_2$ · `CtxStar` | 两侧分别良构，互不引用对方的绑定。上下文解释使用分离合取。 |
| 上下文之和 · context sum | $\Gamma_1\oplus\Gamma_2$ · `CtxSum` | 用公式之和组合两组分别满足相应上下文的环境。 |
| 依赖函数类型 · entangled function type | $x:\tau_x\to\tau$ · `CTArrow` | 实参可以与闭包捕获的变量相关。 |
| 独立函数类型 · independent function type | $x:\tau_x\mathbin{-\!\ast}\tau$ · `CTWand` | 实参资源与闭包资源独立组合。两种箭头都允许返回类型 $\tau$ 引用 $x$。 |

### 精化与类型组合

固定限定词引用的外部变量后，$S$ 表示该组输入的可达结果集合，$Q$ 表示满足限定词的值集。以下结果约束均沿用[类型解释的共同前提](#声明式规则)。

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 恶魔式上下文类型、Over 类型 · demonic context type | $\lbrace\nu:b\mid\phi\rbrace$ · `CTOver`，`over_ty` | 安全性（safety）要求 $S\subseteq Q$。所有可达结果都满足 $\phi$。 |
| 天使式上下文类型、Under 类型 · angelic context type | $[\nu:b\mid\phi]$ · `CTUnder`，`under_ty` | 可达性（reachability）要求 $Q\subseteq S$。每个要求的值都需要一次执行作为见证。 |
| 无额外结果限制的 Over 类型 · unrestricted Over type | $O_b$，$\tau_{\top,b}$，$\lbrace\nu:b\mid\top\rbrace$ · `CTOver b qual_top`<br>观察编码中的 $B=O_{\mathsf{nat}}$ | 允许基础类型 $b$ 的任意返回值。 |
| 交类型 · intersection type | $\tau_1\sqcap\tau_2$，$\tau_1\cap\tau_2$ · `CTInter` | 同一项在同一资源上同时满足两个类型。 |
| 精确范围类型 · precise type, exact range type | $\lbrace\nu:b\mid\phi\rbrace\sqcap[\nu:b\mid\phi]$ · `precise_ty`。闭合数值实例 $\tau_Q$，$\mathsf{Exact}(Q)$，`range_type Q` | 上下界使用同一限定词，得到 $S=Q$。取 $\phi=\lbrace h,l\rbrace.\lbrace\nu\in Q(l)\rbrace$ 时，每个固定输入都要恰好覆盖公开范围 $Q(l)$。 |
| 和类型 · sum type | $\tau_1\oplus\tau_2$ · `CTSum` | 将求值结果放入新鲜变量，再按公式之和组织结果。 |
| 并类型 · union type | $\tau_1\sqcup\tau_2$ · `CTUnion` | Rocq 使用逻辑析取解释，当前资源满足任一侧即可。 |
| 持久类型 · persistent type | $\Box\tau$ · `CTPersist` | 引入新鲜变量记录程序的全部求值结果，再对该变量的类型解释施加持久模态。 |
| 公开结果类型 · low result type | $\mathsf{Low}_b$，$\Box O_b$ · `low_context_ty b` | 当前资源中全部返回值一致，具体取值可以随资源改变。 |
| 持久绑定的复制 · resource duplication | $\Gamma=(x:\Box\tau)$ 时 $[\![\Gamma]\!]\equiv[\![\Gamma\ast\Gamma]\!]$ · `ctx_bind_persist_star_dup` | 在 `basic_ctx` 前提下，复制同一绑定保持上下文解释，两个因子共享 $x$ 的唯一取值。 |

论文图 1–3、定义 4.7–4.8、5.2、第 5.2 节 · [类型语法](../ContextTypeLanguage/theories/Syntax.v) · [支持集扩充](../ContextQualifier/theories/SupportPadding.v) · [公开结果类型](../ContextTyping/theories/LowContextType.v) · [持久绑定的复制](persistent-binding-duplication.md)

## 声明式规则

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 类型良构 · type well-formedness | $\Sigma\vdash_{\mathrm{WF}}\tau$ · `wf_context_ty_at` | 检查作用域、限定词和组合类型的擦除条件。 |
| 上下文良构 · context well-formedness | $\Sigma\vdash_{\mathrm{WF}}\Gamma$ · `wf_ctx_under` | 检查各绑定及上下文组合所允许的依赖。 |
| 声明式类型判断 · declarative typing | $\Gamma\vdash e:\tau$，$\Gamma\vdash_{\mathrm{CT}}e:\tau$ · `has_context_type Φ Σ Γ e τ` | 表示存在按类型规则得到的推导。$\Phi$ 给出原语类型上下文。 |
| 类型的指称语义 · type denotation | $[\![\tau]\!]_\Sigma e$ · `ty_denote` | 把程序项映为描述其类型要求的公式。 |
| 上下文的指称语义 · context denotation | $[\![\Gamma]\!]_\Sigma$ · `ctx_denote_under` | 给出资源须满足的公式。单项绑定满足 $[\![x:\tau]\!]_\Sigma=[\![\tau]\!]_\Sigma x$。 |
| 类型解释的共同前提 · guard | $P_{\mathrm{guard}}$ · `ty_guard_formula` | 类型良构，环境符合基本类型约束，项具有擦除后的类型且必然终止。 |
| 结果公式 · result formula | $[\![e\hookrightarrow^{\ast}\nu]\!]_\Sigma$ · `expr_result_formula_at` | 固定输入环境后，新鲜结果列 $\nu$ 准确记录该输入下全部可能的返回值。 |
| 语义子类型 · semantic subtyping | $\Gamma\vdash\tau_1<:\tau_2$ · `sub_type_under` | 在满足 $\Gamma$ 的资源上，由前一类型的解释推出后一类型的解释。Rocq 还要求擦除相同及相应的良构条件。 |
| 上下文子类型 · context subtyping | $\Gamma_1\le_X\Gamma_2$ · `ctx_sub_under` | 论文要求每个满足 $\Gamma_1$ 的资源都有一个满足 $\Gamma_2$ 且在 $X$ 上投影相同的资源。 |
| 原语类型函数 · operator typing function | $\mathrm{Ty}(\mathsf{op})$ | 给定原语，返回它的类型。 |
| 原语应用 · primitive application | T-AppOp · `CT_AppOp` | 按原语类型检查实参并实例化返回类型。 |
| 普通函数引入 · abstraction | T-Lam · `CT_Lam` | 在 $\Gamma,x:\tau_x$ 中推导函数体。 |
| 独立函数引入 · independent abstraction | T-LamI · `CT_LamD` | 在 $\Gamma\ast(x:\tau_x)$ 中推导函数体。 |
| 普通函数应用 · application | T-AppFun · `CT_AppFun` | 在同一上下文中检查函数和实参，将实参代入返回类型。 |
| 独立函数应用 · independent application | T-AppFunI · `CT_AppFunD` | 分别检查函数和实参，用分离上下文组成结论。两种 Rocq 应用规则都使用变量实参。 |
| 普通局部绑定 · let binding | T-Let · `CT_Let` | 在原上下文中推导绑定表达式，加入绑定后推导主体。 |
| 独立局部绑定 · independent let binding | T-LetI · `CT_LetD` | 在 $\Gamma_1$ 下推导绑定表达式，在 $\Gamma_2\ast(x:\tau_1)$ 下推导主体。 |
| 类型包含规则 · subsumption | T-Sub · `CT_Sub` | 按语义子类型关系改变结论的类型。 |
| 上下文包含规则 · context subsumption | T-CtxSub · `CT_CtxSub` | 按上下文子类型关系改变上下文，取 $X=\mathrm{FV}(e)\cup\mathrm{FV}(\tau)$。 |
| 良基递归 · well-founded recursion | T-Fix · `CT_Fix` | 递归实参须按良基关系严格小于当前参数，即 $\nu\prec x$。 |
| 模式匹配 · pattern matching | T-Match | 证明可行分支的输入条件和结果类型，排除不可行分支，再用 $\oplus$ 组合。 |
| 持久类型引入 · persistence introduction | T-PersI · `CT_PersistIntro` | 若 $\Gamma\vdash v:\tau$ 且 $[\![\Gamma]\!]\models\Box[\![\Gamma]\!]$，得到 $\Gamma\vdash v:\Box\tau$。 |
| 持久类型消去 · persistence elimination | T-PersE | 从 $\Gamma\vdash e:\Box\tau$ 得到 $\Gamma\vdash e:\tau$。 |
| 基本定理 · Fundamental Theorem | 论文定理 4.10 · `Fundamental` | 在原语类型满足论文定义 4.9 时，$\Gamma\vdash e:\tau$ 推出 $[\![\Gamma]\!]_{\varnothing}\models[\![\tau]\!]_{\lfloor\Gamma\rfloor}e$。 |

论文图 3–5、第 4.4、5.1 节 · [良构条件](../ContextTypeLanguage/theories/WF.v) · [类型解释](../Denotation/theories/TypeDenote.v) · [上下文解释](../Denotation/theories/Context.v) · [结果公式](../ContextBasicDenotation/theories/TermOpen.v) · [声明式规则](../ContextTyping/theories/Typing.v) · [基本定理](../ContextTyping/theories/Soundness.v)

## 观察与可达性

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 完成执行 · completed execution | $\pi$，$\pi_k=(l_k,h_k,o_k)$ | 从初态运行到返回结果的一次执行。三元组依次记录公开输入、初始秘密和公开输出。 |
| 公开输入 · public input | $l$，$L_{\rm in}(\pi)$，HHL 中的 $I$ | 初态中允许公开的部分。 |
| 初始秘密 · secret input | $h$，$H_{\rm in}(\pi)$，HHL 中的 $H$ | 执行开始时的秘密输入。HHL 用逻辑变量 $H$ 保存快照。 |
| 公开输出、公开观察 · public output, observation | $o$，$L_{\rm out}(\pi)$，HHL 中的 $O$ | 规格选择的返回值、公开终态投影或完整事件序列。 |
| 公开输入关系、低等价关系 · public input relation, low equivalence | $L(i,j)$，`low i j`。H8 中 $s\sim s'\iff p(s)=p(s')$ | 初态 $i,j$ 的公开投影相同。H8 用 $p$ 表示状态的公开投影。 |
| 观察程序 · observation program | $p:I\to\mathsf{computation}(A)$ | 将初态映为可能包含选择、回调或发散的计算。此处 $I$ 是输入类型，$A$ 是观察类型。 |
| 可达观察、结果可达性 · reachable observation, image membership | $P_i(a)$，$M(i,a)$，$J(p(i),a)$，$a\in S(i)$<br>`image (p i) a`、`observable (p i) a`、`inferred_image (p i) a`、`inferred_results (p i) a` | 初态 $i$ 存在产生观察 $a$ 的完成执行。对可数观察，四个判断的等价性见 `observable_exact`、`inferred_observable` 和 `inferred_results_exact`。源程序与观察计算的对应另需证明。 |
| 可达结果集合 · reachable output set | $S$，$S(i)$，固定公开输入后的 $S(h)$。闭合数值实例 $R(e)$、$R(u)$、$\mathsf{Outputs}(u)$、`outputs u` | 收集指定输入范围内的所有可达结果，忽略重复次数和概率。数值实例中 $e$ 是由 $u$ 表示的闭合项。 |
| 顺序组合 · bind | $\mathsf{bind}(p,k)$ · `bind` | $a$ 可达当且仅当 $\exists w.\,\mathsf{image}(p,w)\land\mathsf{image}(k(w),a)$。后续计算接收本次执行实际取得的中间值。 |
| 自然数抽样 · draw | $\mathsf{draw}(k)$ · `draw` | 观察 $a$ 可达当且仅当存在自然数 $n$ 使 $\mathsf{image}(k(n),a)$ 成立。 |
| 观察编码 · observation encoding | $\ulcorner a\urcorner=\mathsf{cnat}(\mathsf{encode\_nat}(a))$ · `literal a` | 将可数类型的观察单射地编码为自然数常量。 |
| 输出资源、输出能力 · output world, output capability | $W_o(P)$ · `output_world`。固定秘密 $a$ 和公开值 $b$ 时，文稿写作 $r^\nu_{a,b}$ | 非空的单列资源。编码形式为 $\lbrace[o\mapsto\ulcorner v\urcorner]\mid P(v)\rbrace$。文稿用 $\nu$ 绑定未编码的返回值。 |
| 输出能力的集合 · family of output capabilities | $\mathcal C_b=\lbrace r^\nu_{a,b}\mid a\in H\rbrace$ | 固定公开值 $b$，收集各秘密的输出资源。集合只有一个元素时，该元素仍可包含多个结果。 |
| 输入与输出的结果资源 · result relation | $W_{h,o}(R)$ · `result_relation` | 对非空关系 $R(i,a)$，用不同的新鲜列 $h,o$ 保存完整初态 $i$ 和观察 $a$ 的编码。这里 $h$ 是列名，两个值均须可数。 |

[CoreLang 推导第 3、4 节](ni-gni-core-derivations.tex) · [观察计算](../ContextTyping/theories/ObservationTyping.v) · [合成结果](../ContextTyping/theories/SynthesisObservations.v) · [输出能力的单例语义](gni-singleton-output-capabilities.tex)

## NI 与 GNI

下表按完成执行解释安全性质。初态 $i=(l,h)$ 由公开输入和初始秘密共同确定。$L$ 自反且对称，观察可数，使用双列结果资源时初态也可数。令 $D$ 遍历公开输入两两相同的初态集合，$P_D(a)\iff\exists i\in D.\,P_i(a)$，$R_D(i,a)\iff i\in D\land P_i(a)$。只对有完成记录的 $D$ 构造结果资源。整数验证条件中的 `keys` 指定公开列。

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 无干扰、函数依赖 · Noninterference, functional dependence | **NI** · $=(l,o)$，$o\perp_l o$，$l\triangleright\mathsf{Low}(o)$<br>逻辑及观察判断 · `FNoninterference l o`、`NI`、`inferred_NI`、`ni_context`<br>一致性验证条件 · `agreement keys p` | 公开输入相同的执行具有相同的公开输出。<br>执行 · $\forall\pi_1,\pi_2.\ l_1=l_2\Rightarrow o_1=o_2$<br>观察 · $\forall i,j,x,y.\ L(i,j)\land P_i(x)\land P_j(y)\Rightarrow x=y$<br>上下文 · $W_o(P_D)\models[\![o:\Box B]\!]$ |
| 广义无干扰、条件独立 · Generalized Noninterference, conditional independence | **GNI** · $h\perp_l o$，公开输入固定时的 $\mathrm{Mix}(H,O)$<br>观察判断 · `GNI`、`inferred_GNI`、`gni_context`、`separated_GNI`、`mix_spec`<br>重组验证条件 · `mix keys p` | 公开输入相同且都有完成执行时，$S(i)=S(j)$。全定义时每个 $\mathcal C_b$ 都是单例。<br>执行 · $\forall\pi_1,\pi_2.\ l_1=l_2\Rightarrow\exists\pi_3.\ (l_3,h_3,o_3)=(l_2,h_1,o_2)$<br>观察 · $\forall i,j,x,y.\ L(i,j)\land P_i(x)\land P_j(y)\Rightarrow P_i(y)$<br>上下文 · $W_{h,o}(R_D)\models[\![(h:B)\ast(o:B)]\!]$ |
| 匹配执行、重组见证 · matching execution, witness | $\pi_3$，HHL 中的记录 $c$ | 匹配执行可重新选择非确定分支。HHL 中要求 $c(H)=a(H)$ 且 $O(c)=O(b)$。若只记录部分秘密，匹配只保证指定投影一致。 |
| 超霍尔三元组 · Hyper Hoare Logic（HHL）triple | $\lbrace P\rbrace\ C\ \lbrace Q\rbrace$ | 对每个初态集合 $S$，要求 $P(S)\Rightarrow Q(\mathrm{Post}(C,S))$。$\mathrm{Post}$ 收集全部完成记录。 |
| 记录全称量词 · universal record quantifier | $\forall\langle a\rangle$ | 对当前集合的每条记录 $a$ 进行量化。 |
| 记录存在量词 · existential record quantifier | $\exists\langle a\rangle$ | 在当前集合中寻找一条满足条件的记录 $a$。 |
| 逐记录断言 · HHL universal assertion | $\mathrm{Box}(p)$ | 当前集合中的每条记录都满足谓词 $p$。 |

[HHL 基准](ni-gni-hhl-benchmarks.typ) · [逻辑层 NI](context-logic-noninterference.tex) · [`output_persistent_iff`、`separated_result_iff`、`ni_context_iff`、`gni_context_iff`、`separated_GNI_iff` 与 `gni_context_mix`](../ContextTyping/theories/ObservationContexts.v)

## 结果类型

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 带索引的类型 · indexed type | `CTIndexed op X T` | 索引 $X$ 在当前绑定深度良构。两种操作均保留内部类型 $\tau$ 的擦除，外部支持为 $X\cup\mathrm{FV}(\tau)$。 |
| 纤维类型、类型层 dot · dot type, fiber type | $X.\lbrace\tau\rbrace$ · `CTDot X T`，`CTIndexed FiberDot X T` | 在每个 $X$ 纤维内检查代入固定赋值后的整个内部类型。文稿写作 $[\![X.\lbrace\tau\rbrace]\!]_\Sigma e=X\triangleright([\![\tau]\!]_\Sigma e)$。 |
| 完整结果资源、结果像 · result resource, result image | $R_e(r)$，确定性函数的 $\mathrm{Img}_f(r)$ | $\lbrace\sigma[\nu\mapsto v]\mid\sigma\in r,\ \sigma\vdash e\Downarrow v\rbrace$。保留每份完整输入及其所有可达结果，$\nu$ 新鲜。全定义时该集合非空。 |
| 结果分离类型 · result separation type | $\ast_X\lbrace\tau\rbrace$ · `CTResultSep X T`，`CTIndexed ResultSep X T` | 在当前资源上检查 $\tau$。在全定义、作用域及闭合前提下，另要求 $R_e(r)\vert_{X\cup\lbrace\nu\rbrace}=r\vert_X\times R_e(r)\vert_{\lbrace\nu\rbrace}$。其他列仍可与结果相关。 |
| 资源类型 · resource type | $\rho$ · [资源类型文稿](context-separation-rules-and-examples.tex)中的提案 | $\rho=\lbrace\lbrace l,\nu\rbrace.\lbrace\top\rbrace\rbrace\ast\lbrace\lbrace h\rbrace.\lbrace\top\rbrace\rbrace$ 在完整关系中分离 $(l,\nu)$ 和 $h$。若秘密域随 $l$ 变化，条件规格在各公开纤维内分别取乘积。 |

### 函数规格

沿用文稿的参数顺序 $f=\lambda h.\lambda l.e$。$H,L,B$ 分别表示秘密输入、公开输入和结果的类型。假设函数闭合、纯且全定义，输入域为非空乘积。Rocq 返回类型中的 `L`、`X` 分别代表公开列集合和秘密列集合，`T` 代表 $O_B$。

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| NI 类型 · dot type | 返回 $\mathsf{NI}_B(l)=\lbrace l\rbrace.\lbrace\Box O_B\rbrace$<br>函数 $T_{\mathrm{NI}}=h:O_H\to l:O_L\to\lbrace l\rbrace.\lbrace\Box O_B\rbrace$<br>`CTDot L (CTPersist T)` | 固定 $l$ 后要求输出一致。[N1 · secure](../ContextTyping/examples/HypraInteger.v) 的两条可行路径分别返回 $2l$ 和 $l+l$。 |
| GNI 类型 · dot type + result separation | 返回 $\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_B\rbrace\rbrace$<br>函数 $\tau_{\mathrm{GNI}}=h:O_H\to l:O_L\mathbin{-\!\ast}(\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_B\rbrace\rbrace)$<br>`CTDot L (CTResultSep X T)` | 外层 dot 固定 $l$，内层分离要求每个 $h$ 具有相同的结果集合。[G3 · 公开下界](../ContextTyping/examples/PublicMinimum.v) 中给定 $z\ge l$，两支分别取 $t=z-l$ 和 $x=z$，使 $l+t$ 和 $\max(l,x)$ 均返回 $z$。 |
| 一致性保持类型 · Low-to-Low type | $T_{\mathrm{pres}}=h:O_H\to l:\mathsf{Low}_L\to\mathsf{Low}_B$ | 公开输入在当前资源上一致时，返回值也一致。 |
| 依赖公开输入的精化 · dependent refinement | $h:O_H\to l:O_L\to\lbrace\nu:B\mid\nu=g(l)\rbrace$ | 给定限定词可表达的 $g$，直接指定公开输出函数。这是 NI 的充分条件。 |

[在 Context Types 中表达 NI 与 GNI](ni-gni-context-types.tex) · [NI 类型与结果像契约](noninterference-type-review.tex) · [结果分离类型与 GNI](result-separation-gni.tex) · [`dot_denote_iff` 与 `result_sep_denote_iff`](../Denotation/theories/IndexedTypeLaws.v) · [`native_separation_iff_product`](../Denotation/theories/ProjectedResultProduct.v) · [`CheckedCompletedLow` 与 `CheckedCompletedFiber`](../ContextTyping/theories/CompletedChecking.v)

## 双向推导与检查

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 类型合成 · type synthesis | $\Gamma\vdash e\Rightarrow A$，$\mathsf{Synth}(\Gamma,e)$ · `ProgramInference.infer_context_type` | 输入上下文和项，计算类型 $A$。例如应用时先合成函数类型。 |
| 类型检查 · type checking | $\Gamma\vdash e\Leftarrow A$，$\mathsf{Check}(\Gamma,e,A)$ · `ProgramInference.check_context_type` | 给定上下文、项及预期类型，检查能否构造推导。例如用形参类型检查实参。 |
| 可转换性 · convertibility | $A\equiv B$ | Rocq 内核通过计算判定两个表达式相等。 |
| 闭合数值计算 · closed numeric computation | $u$ · `numeric` | 支持的闭合自然数计算的语法表示，`term u` 给出对应的 CoreLang 项。 |
| 上界检查 · upper-bound check | $\mathsf{Upper}(u,Q)$ · `check_upper u Q` | 要求 $T(u)\land R(u)\subseteq Q$。 |
| 精确范围检查 · exact range check | `check_exact u Q` | 在上界检查之外还要求 $Q\subseteq R(u)$。 |
| 选择序列 · tape | $t$，$\theta$ | 固定有限次自然数抽样的值，布尔选择仍可变化。 |
| 残余项 · residual term | $e_{i,t}$ · `residual (p i) t emit_value` | 给定初态和选择序列后产生的 CoreLang 项。恢复所有观察时对序列作存在量化。 |
| 完整残余项的类型合成 · whole-term synthesis | `whole_type (p i) t` | 为整个 $e_{i,t}$ 合成类型，要求全部路径终止。 |
| 完成部分 · completing part | `completing_term e` | 在数值片段内提取能返回的部分。成功时保留原项的全部可达结果。 |
| 有界可达性条件 · bounded reachability | $\mathsf{VC}_n(e,v)$ · `CoreObservationVC.infer n e v` | 在深度 $n$ 内返回 $v$ 的条件。$\exists n.\,\mathsf{VC}_n(e,v)\iff e\Downarrow v$。固定深度只能排除该深度内的见证。 |

### 分离条件与检查模式

有公开条件时，$r$ 取一个公开纤维。$X$ 是需要与结果分离的输入列集合。

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 输入投影、键 · input key | $a\in r\vert_X$ · `input_key` | 输入在 $X$ 上实际出现的联合赋值。 |
| 投影后的结果关系 · projected result relation | $F(a,v)$ · `tm_fiber_result_on` | $\exists\sigma\in r.\ \sigma\vert_X=a\land\sigma\vdash e\Downarrow v$。 |
| 有完成执行的键 · completed key | $C(a)$ · `completed_key` | $\exists v.\,F(a,v)$。 |
| 结果投影 · observed result | $O(v)$ · `observed_result` | $\exists a.\,F(a,v)$。 |
| 全正确性 · total correctness | `TotalCorrectness` | 采用原生类型判断，要求每个允许输入上的所有路径终止。分离条件为 $F(a,v)\iff a\in r\vert_X\land O(v)$。 |
| 完成执行模式 · completed executions | `CompletedExecutions` | 分离条件为 $F(a,v)\iff C(a)\land O(v)$，等价于 $F(a,u)\land F(b,v)\Rightarrow F(a,v)$。空关系也满足此条件，但无法提供可达性见证。 |
| 执行公式 · execution formula | `runs` | 对支持的整数项，用符号公式描述指定输入行与结果的可达关系。 |
| 逐输入精确覆盖 · pointwise exact coverage | $Q_\sigma(v)$ · `ChoiceRanges.checks` | 对每个固定输入 $\sigma$，证明所有结果满足 $Q_\sigma$，并为每个满足它的结果给出执行见证。 |
| 公开输入上的稳定性 · stability | `ChoiceRanges.stable_on` | 公开投影相同的输入具有相同的结果范围。结合逐输入精确覆盖可推出条件分离。 |
| 检查报告 · checking report | `SecurityChecker.inspect` | 接收模式、上下文、程序项和目标类型，列出合成的中间类型及证据、验证条件和最终判断。 |
| 验证通过 · verified | `Verified` | 已构造指定模式和目标的推导。 |
| 反例成立 · refuted | `Refuted` | 已验证反例。GNI 反例还须证明指定输入投影下缺少所需的匹配结果。 |
| 尚未判定 · unknown | `Unknown` | 搜索未得到推导或经验证的反例。 |

[双向规则](../ContextTyping/theories/ProgramInference.v) · [数值范围](../ContextTyping/theories/ContextSynthesis.v) · [可达性条件](../ContextTyping/theories/CoreObservationVC.v) · [投影与重组](../ContextAlgebra/theories/ResultSeparation.v) · [分离模式](../Denotation/theories/ResultSeparation.v) · [验证条件](../ContextTyping/theories/QuantifiedVC.v) · [G1 与 G3 的推导](compositional-integer-choices.md) · [检查器入口](../ContextTyping/theories/SecurityChecker.v)

## 高阶契约

| 术语 | 符号与实现 | 含义 |
| --- | --- | --- |
| 公开自然数契约 · public natural numbers | `PublicNat` | 两侧的自然数必须相等。 |
| 秘密自然数契约 · secret natural numbers | `SecretNat` | 允许任意自然数对。 |
| 数据关系契约 · relational data contract | `EffectData T k` | 由模型中编号 $k$ 的关系解释两侧的值，擦除类型为 $T$。 |
| 回调契约 · callback contract | `EffectArrow A B` | 对满足关系 $A$ 的两侧实参，任取两次完成的调用，结果须满足 $B$。 |
| 显式状态传递 · state passing | $s\mapsto(w,t)$ | 调用接收初态 $s$，返回值 $w$ 及终态 $t$。H8 将第一次回调返回的状态传给第二次调用，契约保持两侧公开投影一致。 |

[关系契约](../ContextTyping/theories/EffectInference.v) · [H8](../ContextTyping/examples/ServiceEffects.v) · [检查器说明](security-checker.md)

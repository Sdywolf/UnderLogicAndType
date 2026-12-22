# Context Types 与 NI/GNI 术语表

**Context Types 论文**　[程序与类型](#程序与类型) · [资源与上下文](#资源与上下文) · [Context Logic](#context-logic) · [类型解释与声明式规则](#类型解释与声明式规则)

**NI/GNI 文稿**　[执行规格](#执行规格) · [支持集与结果类型](#支持集与结果类型) · [结果上下文](#结果上下文) · [双向类型推导](#双向类型推导) · [安全检查与高阶契约](#安全检查与高阶契约)

## 程序与类型

论文采用 Zhe Zhou、Benjamin Delaware、Suresh Jagannathan 的 *Context Types: Bunched Modalities for Unifying Safety and Reachability*（arXiv:2611.13471v1）。程序和类型语法见图 1、图 2，非确定性扩展见第 5 节。

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\lambda C$，$\lambda C^{+}$ | 核心语言 · core language | 前者采用按值调用和单子范式（MNF）。后者增加非确定性生成器，$e_1\oplus e_2$ 表示选择一个分支执行。 |
| $e,v,x,d,\mathsf{op}$ | 表达式与值 · expression / value | $e$ 是程序项，$v$ 是值，$x$ 是变量，$d$ 是数据构造器，$\mathsf{op}$ 是原语操作。 |
| $\mathrm{FV}(e)$ | 自由变量 · free variables | 在 $e$ 中自由出现的变量集合。闭合项没有自由变量。 |
| $e[x\mapsto v]$，$e[v/x]$ | 替换 · substitution | 用 $v$ 替换 $e$ 中自由出现的 $x$，避免变量捕获。 |
| $\lambda x:s.e$，$\mathsf{fix}\ f.\lambda x.e$ | 函数抽象与递归 · abstraction / recursion | $x$ 绑定形参，递归函数体中的 $f$ 指代函数自身。 |
| $b$ | 基础类型 · base type | 如 $\mathsf{unit},\mathsf{bool},\mathsf{nat}$。 |
| $s$，$\Sigma$ | 基本类型与基本类型上下文 · basic type / basic type context | $s$ 包括基础类型和函数类型。$\Sigma$ 为变量指定基本类型。 |
| $\tau$ | 上下文类型 · context type | 描述程序在给定上下文中的行为。图 2 也使用 refinement type。Rocq 对应 `context_ty`。 |
| $\Gamma$，$x:\tau$，$\varnothing$ | 类型上下文 · type context | $\Gamma$ 记录变量的类型及绑定之间的组合方式。$x:\tau$ 是一项绑定，$\varnothing$ 是空上下文。Rocq 对应 `ctx`。 |
| $\phi$，$\nu$ | 限定词与结果变量 · qualifier / result variable | 两种基础精化都在谓词 $\phi$ 中绑定 $\nu$。例如 $\nu=l+1$ 引用外层变量 $l$，约束返回值。 |
| $\lfloor\tau\rfloor$，$\lfloor\Gamma\rfloor$ | 擦除 · erasure | 去除精化和模态，保留基本类型。上下文擦除保留变量及其基本类型。 |

### 安全性与可达性

固定限定词引用的外部变量后，用 $S$ 表示该组输入的可达结果集合，用 $Q$ 表示满足限定词的值集。表中给出结果约束，完整类型解释还包含[共同前提](#类型解释与声明式规则)。

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\lbrace\nu:b\mid\phi\rbrace$ | 恶魔式上下文类型 · demonic context type | 安全性（safety）要求 $S\subseteq Q$。所有可达结果都满足 $\phi$。对应 `CTOver`。 |
| $[\nu:b\mid\phi]$ | 天使式上下文类型 · angelic context type | 可达性（reachability）要求 $Q\subseteq S$。每个要求的值都需要一次执行作为见证。对应 `CTUnder`。 |
| $\tau_1\sqcap\tau_2$ | 交类型 · intersection type | 同一项在同一资源上同时满足两个类型。推导文稿也写作 $\tau_1\cap\tau_2$。对应 `CTInter`。 |
| $\lbrace\nu:b\mid\phi\rbrace\sqcap[\nu:b\mid\phi]$ | 精确范围 · exact range | 两侧使用相同限定词时得到 $S=Q$。$\nu=1$ 指定单例范围，$\nu=0\lor\nu=1$ 指定两个结果均可达且只能返回这两个值。 |

论文第 2 节、定义 4.7 · [Rocq 类型语法](../ContextTypeLanguage/theories/Syntax.v) · [类型解释](../Denotation/theories/TypeDenote.v)

## 资源与上下文

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\sigma:\mathrm{Var}\rightharpoonup\mathrm{Value}$ | 环境 · environment | 从变量到值的部分映射。$\sigma(x)$ 读取变量，$\sigma[x\mapsto v]$ 将 $x$ 绑定到 $v$。实现中一份赋值称为 store。 |
| $r\in\mathcal R$，$\mathrm{dom}(r)$ | 上下文能力 · contextual capability | 文稿也称资源。$r$ 是非空环境集合，各环境共享变量域 $\mathrm{dom}(r)$。$\mathcal R$ 包含所有此类资源。 |
| $r\vert_X$ | 投影 · projection | $\lbrace\sigma\vert_X\mid\sigma\in r\rbrace$。每个环境只保留 $X$ 中已绑定的变量。$r(x)$ 收集值，$r\vert_{\lbrace x\rbrace}$ 收集只绑定 $x$ 的环境。 |
| $\mathrm{Fib}(r,X,\eta)$ | 纤维 · fiber | 对 $\eta\in r\vert_X$，取 $\lbrace\sigma\in r\mid\sigma\vert_X=\eta\rbrace$，保留匹配环境的全部变量。论文的单变量形式为 $\mathrm{Fib}(r,[x\mapsto v])$。 |
| $r_1\uparrow r_2$ | 相容性 · compatibility | 从两侧各取任意一份环境，两者在公共变量上取值一致。变量域不相交时自动相容。 |
| $r_1\times r_2$，$\mathbf 1$ | 资源乘积与单位元 · product / unit | 相容时取所有 $\sigma_1\cup\sigma_2$，其中 $\sigma_i\in r_i$。单位资源 $\mathbf 1=\lbrace\varnothing\rbrace$ 只含空环境。 |
| $r_1+r_2$ | 资源和 · sum | 两侧变量域相同时取集合并 $r_1\cup r_2$。允许两侧含有共同的环境。 |
| $r_1\sqsubseteq r_2$ | 资源扩展关系 · refinement order | $r_1=r_2\vert_{\mathrm{dom}(r_1)}$。增加变量后，原有变量的全部取值组合保持不变。 |

### 上下文组合与函数类型

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\Gamma_1,\Gamma_2$ | 依赖合取 · entangled conjunction | 右侧可以引用左侧绑定。两侧在同一资源上成立，允许变量之间存在相关性。对应 `CtxComma`。 |
| $\Gamma_1\ast\Gamma_2$ | 独立合取 · independent conjunction | 两侧分别良构，互不引用对方的绑定。满足两侧的相容资源须能组成当前资源的一个投影。对应 `CtxStar`。 |
| $\Gamma_1\oplus\Gamma_2$ | 上下文之和 · context sum | 由两组同域非空环境分别满足两个上下文，再用资源和组合。对应 `CtxSum`。 |
| $\mathsf{let}\ f=\lambda x.e\ \mathsf{in}\ e'$ | 闭包与捕获环境 · closure / captured environment | 闭包保存函数体引用的外层绑定。若绑定来自一次非确定选择，后续对同一闭包的调用共享该选择的结果。 |
| $x:\tau_x\to\tau$ | 依赖函数类型 · entangled function type | 函数体使用 $\Gamma,x:\tau_x$。实参可以与闭包捕获的变量相关。对应 `CTArrow`。 |
| $x:\tau_x\mathbin{-\!\ast}\tau$ | 独立函数类型 · independent function type | 函数体使用 $\Gamma\ast(x:\tau_x)$。实参资源与闭包资源独立组合。两种箭头都允许返回类型 $\tau$ 引用 $x$。对应 `CTWand`。 |

论文图 3、定义 4.1–4.2、4.7–4.8、第 5.1 节 · [资源代数](../ContextAlgebra/theories/ResourceAlgebra.v) · [良构条件](../ContextTypeLanguage/theories/WF.v) · [上下文解释](../Denotation/theories/Context.v)

## Context Logic

| 符号 | 术语 | 在资源 $r$ 上的含义 |
| --- | --- | --- |
| $r\models P$，$P\models Q$ | 满足关系与语义蕴含 · forcing / entailment | 前者表示 $r$ 满足 $P$。后者表示对任意 $r$，若 $r\models P$，则 $r\models Q$。 |
| $r\sqsubseteq r'$ | Kripke 单调性 · Kripke monotonicity | 若 $r\models P$，则每个这样的扩展 $r'$ 都满足 $P$。 |
| $\mathrm{Atom}(\phi)$ | 原子公式 · atomic formula | $r$ 在 $\mathrm{FV}(\phi)$ 上的投影恰好等于满足 $\phi$ 的所有赋值组成的集合。 |
| $\mathsf{o}\,P$，$\mathsf{D}\,P$ | 恶魔式模态 · demonic modality | 存在同域资源 $r'\supseteq r$ 满足 $P$。对应 `FOver`。 |
| $\mathsf{u}\,P$ | 天使式模态 · angelic modality | 存在非空资源 $r'\subseteq r$ 满足 $P$。对应 `FUnder`。 |
| $\top,\bot,\land,\lor,\Rightarrow$ | 加法连接词 · additive connectives | 真、假、合取、析取在当前资源上解释。$P\Rightarrow Q$ 要求每个扩展 $r'\sqsupseteq r$ 满足 $P$ 时也满足 $Q$。 |
| $\forall x.P$，$\exists x.P$ | 变量量化 · quantification | 论文对新鲜变量 $x$ 量化绑定了 $x$ 的资源扩展。全称要求全部扩展满足 $P$，存在量词要求其中至少一个满足 $P$。 |
| $P\ast Q$ | 分离合取 · separating conjunction | 存在相容的 $r_1\models P$ 和 $r_2\models Q$，使得 $r_1\times r_2\sqsubseteq r$。 |
| $P\mathbin{-\!\ast}Q$ | 分离蕴含 · separating implication | 对每个与 $r$ 相容且满足 $P$ 的资源 $r'$，都有 $r'\times r\models Q$。 |
| $P\oplus Q$ | 公式之和 · sum of formulas | 存在同域资源 $r_1\models P$、$r_2\models Q$，且 $r_1+r_2\sqsubseteq r$。两个分支各自需要非空见证。 |
| $x\triangleright P$，$X\triangleright P$ | 绑定引用算子 · binding reference operator | 对每个 $\eta\in r\vert_X$，要求 $\mathrm{Fib}(r,X,\eta)\models P[\eta]$。$P[\eta]$ 将固定的赋值代入公式。有限集合形式由单变量算子迭代得到。 |
| $\Box P$ | 持久模态 · persistent modality | 论文要求存在 $\lbrace\sigma\rbrace\sqsubseteq r$ 满足 $P$。Rocq 的 `FPersist` 在 $P$ 的自由变量投影上检查单例资源及公式。其他变量仍可变化。 |
| $\Gamma=(x:\Box\tau)$ | 持久绑定的复制 · resource duplication | 在 `basic_ctx` 前提下，$\Gamma$ 与 $\Gamma\ast\Gamma$ 的上下文解释等价。两个因子共享 $x$ 的唯一取值。 |

论文定义 4.3、定理 4.4、定义 5.1 · [公式语法](../ContextLogic/theories/FormulaSyntaxCore.v) · [满足关系](../ContextLogic/theories/FormulaSemantics.v) · [持久绑定的复制](persistent-binding-duplication.md)

## 类型解释与声明式规则

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\Sigma\vdash_{\mathrm{WF}}\tau$，$\Sigma\vdash_{\mathrm{WF}}\Gamma$ | 良构性 · well-formedness | 检查变量作用域、绑定的新鲜性、限定词的类型及组合两侧的擦除类型等条件。 |
| $\Gamma\vdash e:\tau$，$\Gamma\vdash_{\mathrm{CT}}e:\tau$ | 声明式类型判断 · declarative typing | 存在按类型规则得到的推导。Rocq 的 `has_context_type` 还显式接收原语上下文 $\Phi$ 和 $\Sigma$。 |
| $\mathrm{Ty}(\mathsf{op})$ | 原语类型函数 · operator typing function | 返回原语的类型。T-AppOp 按此类型检查实参，再将实参代入结果类型。 |
| $[\![\tau]\!]_\Sigma e$，$[\![\Gamma]\!]_\Sigma$ | 指称语义 · denotational semantics | 类型解释将程序项映为公式，上下文解释直接给出公式。$[\![x:\tau]\!]_\Sigma=[\![\tau]\!]_\Sigma x$。 |
| $P_{\mathrm{guard}}$，$\mathrm{Total}(e)$ | 共同前提 · guard | 类型良构，环境满足基本类型约束，项具有擦除后的类型且必然终止。对应 `ty_guard_formula`。 |
| $[\![e\hookrightarrow^{\ast}\nu]\!]_\Sigma$ | 结果公式 · result formula | 固定输入环境后，新鲜结果列 $\nu$ 准确记录该输入下全部可能的返回值。 |
| $\Box\tau$ | 持久类型 · persistent type | 引入新鲜变量记录程序的全部求值结果，再对这个变量的类型解释施加持久模态。对应 `CTPersist`。 |
| $\tau_1\oplus\tau_2$ | 和类型 · sum type | 论文第 5.2 节将非确定性求值结果放入新鲜变量，再按公式之和组织结果。对应 `CTSum`。 |
| $\tau_1\sqcup\tau_2$ | 并类型 · union type | Rocq 的 `CTUnion` 以逻辑析取解释，当前资源满足任一侧即可。 |
| $\Gamma\vdash\tau_1<:\tau_2$ | 语义子类型 · semantic subtyping | 在满足 $\Gamma$ 的资源上，由前一类型的解释推出后一类型的解释。Rocq 的 `sub_type_under` 还要求擦除相同及相应的良构条件。 |
| $\Gamma_1\le_X\Gamma_2$ | 上下文子类型 · context subtyping | 论文要求对每个满足 $\Gamma_1$ 的资源，存在满足 $\Gamma_2$ 且在 $X$ 上投影相同的资源。T-CtxSub 取 $X=\mathrm{FV}(e)\cup\mathrm{FV}(\tau)$。 |

### 常用规则

| 论文记号 | 术语 | 推导时的作用 |
| --- | --- | --- |
| T-Lam、T-LamI | 函数引入 · abstraction | 在 $\Gamma,x:\tau_x$ 或 $\Gamma\ast(x:\tau_x)$ 中推导函数体。Rocq 对应 `CT_Lam`、`CT_LamD`。 |
| T-AppFun、T-AppFunI | 函数应用 · application | 检查实参并实例化返回类型 $\tau[x\mapsto v]$。独立形式需要分离上下文。Rocq 的 `CT_AppFun`、`CT_AppFunD` 使用变量实参。 |
| T-Let、T-LetI | 局部绑定 · let binding | 普通形式将绑定加入原上下文。独立形式在 $\Gamma_1$ 下推导绑定表达式，在 $\Gamma_2\ast(x:\tau_1)$ 下推导主体。对应 `CT_Let`、`CT_LetD`。 |
| T-Sub、T-CtxSub | 包含规则 · subsumption | 分别使用类型和上下文的子类型关系改变判断。 |
| T-Fix，$\nu\prec x$ | 良基递归 · well-founded recursion | 递归调用的实参须按良基关系 $\prec$ 严格小于当前参数。 |
| T-Match | 模式匹配 · pattern matching | 证明可行分支的输入条件和结果类型，排除不可行分支，再用 $\oplus$ 组合。 |
| T-PersI、T-PersE | 持久类型的引入与消去 · introduction / elimination | 若 $\Gamma\vdash v:\tau$ 且 $[\![\Gamma]\!]\models\Box[\![\Gamma]\!]$，可引入 $\Gamma\vdash v:\Box\tau$。消去时从 $\Gamma\vdash e:\Box\tau$ 得到 $\Gamma\vdash e:\tau$。 |
| 定理 4.10 | 基本定理 · Fundamental Theorem | 在原语类型满足论文定义 4.9 时，$\Gamma\vdash e:\tau$ 推出 $[\![\Gamma]\!]_{\varnothing}\models[\![\tau]\!]_{\lfloor\Gamma\rfloor}e$。 |

论文图 3–5、定义 4.7–4.9、定理 4.10、定义 5.2 · [声明式规则](../ContextTyping/theories/Typing.v) · [类型解释](../Denotation/theories/TypeDenote.v) · [基本定理](../ContextTyping/theories/Soundness.v)

## 执行规格

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\pi$，$L_{\rm in}(\pi),H_{\rm in}(\pi),L_{\rm out}(\pi)$ | 完成执行 · completed execution | 将一次完成执行投影到公开输入 $l$、初始秘密 $h$ 和公开输出 $o$。公开观察可以包含返回值、公开终态或整个事件序列。 |
| $L(i,j)$ | 公开输入关系 · public input relation | 初态 $i,j$ 的公开投影相同。若 $i=(l,h)$、$j=(l',h')$，则 $L(i,j)\iff l=l'$。 |
| $P_i(a)$，$S(i)$ | 可达观察 · reachable observation | $P_i(a)$ 表示初态 $i$ 存在一次完成执行产生观察 $a$。$S(i)=\lbrace a\mid P_i(a)\rbrace$ 忽略重复次数和概率。 |
| $\mathrm{NI}$，$=(l,o)$ | 无干扰 · Noninterference | 公开输入相同的任意两次完成执行，公开输出都相同。即函数依赖（functional dependence）$=(l,o)$。 |
| $\mathrm{GNI}$，$h\perp_l o$ | 广义无干扰 · Generalized Noninterference | 固定 $l$ 后，出现过的每个 $h$ 都能与出现过的每个 $o$ 共同出现。即条件独立（conditional independence）$h\perp_l o$。 |
| $\pi_3$ | 匹配执行 · matching execution | 保留第一次执行的初始秘密和第二次的公开输入、公开输出。匹配时可以重新选择非确定分支。 |

### 执行量词

**NI**

$$
\forall\pi_1,\pi_2.\quad L_{\rm in}(\pi_1)=L_{\rm in}(\pi_2)
\Longrightarrow L_{\rm out}(\pi_1)=L_{\rm out}(\pi_2).
$$

**GNI**

$$
\begin{aligned}
\forall\pi_1,\pi_2.\quad &L_{\rm in}(\pi_1)=L_{\rm in}(\pi_2)\Longrightarrow\exists\pi_3.\\
& H_{\rm in}(\pi_3)=H_{\rm in}(\pi_1)\\
& {}\land L_{\rm in}(\pi_3)=L_{\rm in}(\pi_2)\\
& {}\land L_{\rm out}(\pi_3)=L_{\rm out}(\pi_2).
\end{aligned}
$$

当公开输入和初始秘密共同确定完整初态时，$\pi_3$ 从第一次的初态出发。只记录部分秘密时，匹配只保证指定投影一致。

### Hyper Hoare Logic（HHL）

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\lbrace P\rbrace\ C\ \lbrace Q\rbrace$ | 超霍尔三元组 · hyper Hoare triple | 对每个初态集合 $S$，要求 $P(S)\Rightarrow Q(\mathrm{Post}(C,S))$。$\mathrm{Post}$ 收集全部完成记录。 |
| $\forall\langle a\rangle$，$\exists\langle a\rangle$ | 记录量词 · record quantifiers | 在当前记录集合中全称或存在量化。 |
| $\mathrm{Low}(I)$，$\mathrm{Box}(p)$ | 一致性与逐记录断言 · agreement / universal assertion | 前者要求所有记录的 $I$ 投影一致，后者要求每条记录都满足 $p$。 |
| $\mathrm{Mix}(H,O)$ | 执行重组 · mixing | 任取记录 $a,b$，存在记录 $c$，使 $c(H)=a(H)$ 且 $O(c)=O(b)$。$H$ 保存初始秘密快照，$O$ 是公开输出投影。 |

[HHL 基准的程序与观察](ni-gni-hhl-benchmarks.typ) · [CoreLang 推导第 3 节](ni-gni-core-derivations.tex) · [`mix_spec` 与 `gni_context_mix`](../ContextTyping/theories/ObservationContexts.v)

## 支持集与结果类型

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $\mathrm{FV}(\phi)$，`qual_vars` | 声明支持集 · declared support set | 限定词声明观察的变量集合，可以包含不影响谓词真值的变量。精化类型绑定 $\nu$，外部支持为 $\mathrm{FV}(\phi)\setminus\lbrace\nu\rbrace$。 |
| $X.\lbrace\phi\rbrace$ | 限定词的 dot · qualifier padding | `qual_pad` 将支持扩大为 $X\cup\mathrm{FV}(\phi)$，仍在原支持的投影上判定 $\phi$。例如 $\lbrace l\rbrace.\lbrace\top\rbrace$ 保留 $l$ 的绑定，允许任意取值。 |
| $X.\lbrace\tau\rbrace$ | 纤维类型 · dot type / fiber type | 对每个 $\eta\in r\vert_X$，在 $\mathrm{Fib}(r,X,\eta)$ 中检查代入 $\eta$ 后的整个内部类型解释。对应 `CTDot X T`。 |
| $R_e(r)$ | 完整结果资源 · result resource | 每行保留完整输入 $\sigma\in r$ 和一个可达结果，结果变量 $\nu$ 取新鲜变量。全定义性保证该资源非空。 |
| $\ast_X\lbrace\tau\rbrace$ | 结果分离类型 · result separation type | 在整个当前资源上检查 $\tau$，并要求每个 $X$ 赋值能与每个可达结果共同出现。对应 `CTResultSep X T`。 |
| `CTIndexed op X T` | 带索引的类型 · indexed type | Rocq 用 `FiberDot` 与 `ResultSep` 区分两种操作。$X$ 在当前绑定深度良构。两者都保留 $\lfloor\tau\rfloor$，外部支持均为 $X\cup\mathrm{FV}(\tau)$。 |
| $O_b$，$\tau_{\top,b}$ | 无额外结果限制的 Over 类型 | 都表示 $\lbrace\nu:b\mid\top\rbrace$。该类型保留基础类型约束。 |
| $\mathsf{Low}_b$ | 公开结果类型 · low result type | $\Box O_b$。当前资源上的全部返回值一致，具体取值可以随资源改变。 |
| $\lbrace l\rbrace.\lbrace\Box O_b\rbrace$ | NI 结果类型 · dot type | 固定公开输入 $l$，在每个纤维内要求所有返回值一致。文稿也记作 $\mathsf{NI}_b(l)$。 |
| $\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_b\rbrace\rbrace$ | GNI 结果类型 · dot type + result separation | 外层 dot 固定公开输入 $l$，内层结果分离要求该纤维内每个秘密输入 $h$ 都能产生相同的返回值集合。 |

**类型层 dot 的解释**沿用论文的绑定引用算子，$X\subseteq\mathrm{dom}(\Sigma)$。

$$
[\![X.\lbrace\tau\rbrace]\!]_\Sigma e
 = X\triangleright([\![\tau]\!]_\Sigma e).
$$

**结果分离的乘积条件**在全定义、作用域及闭合前提下使用。等式只约束 $X$ 与结果列，其他列可以与结果相关。

$$
\begin{aligned}
R_e(r)&=\lbrace\sigma[\nu\mapsto v]\mid\sigma\in r,\ \sigma(e)\hookrightarrow^{\ast}v\rbrace,\\
R_e(r)\vert_{X\cup\lbrace\nu\rbrace}&=r\vert_X\times R_e(r)\vert_{\lbrace\nu\rbrace}.
\end{aligned}
$$

[支持集扩充](../ContextQualifier/theories/SupportPadding.v) · [`dot_denote_iff` 与 `result_sep_denote_iff`](../Denotation/theories/IndexedTypeLaws.v) · [`native_separation_iff_product`](../Denotation/theories/ProjectedResultProduct.v)

### NI 与 GNI 的完整函数类型

以下沿用文稿的参数顺序 $f=\lambda h.\lambda l.e$。$H,L,B$ 分别表示秘密输入、公开输入和结果的类型。假设函数闭合、纯且全定义，输入域为非空乘积。NI 文稿讨论确定性函数，GNI 允许函数体作非确定性选择。

| 记号 | 展开 | 约束 |
| --- | --- | --- |
| $T_{\mathrm{NI}}$ | $h:O_H\to l:O_L\to\lbrace l\rbrace.\lbrace\Box O_B\rbrace$ | 固定 $l$，任意两次完成执行的返回值都相同。 |
| $\tau_{\mathrm{GNI}}$ | $h:O_H\to l:O_L\mathbin{-\!\ast}(\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_B\rbrace\rbrace)$ | 固定 $l$，若 $(h_1,v_1)$ 与 $(h_2,v_2)$ 可达，则 $(h_1,v_2)$ 也可达。 |

对公开列集合 `L`、秘密列集合 `X` 和基础结果类型 `T`，上述返回类型在 Rocq 中分别写作 `CTDot L (CTPersist T)` 和 `CTDot L (CTResultSep X T)`。自然数实例见 [`CheckedCompletedLow` 与 `CheckedCompletedFiber`](../ContextTyping/theories/CompletedChecking.v)。

### 文稿中的相关规格

| 记号 | 展开 | 约束 |
| --- | --- | --- |
| $T_{\mathrm{pres}}$ | $h:O_H\to l:\mathsf{Low}_L\to\mathsf{Low}_B$ | 公开输入在当前资源上一致时，返回值也一致。 |
| 依赖公开输入的精化 | $h:O_H\to l:O_L\to\lbrace\nu:B\mid\nu=g(l)\rbrace$ | 给定限定词可表达的 $g$，直接指定公开输出函数。这是 NI 的充分条件。 |

若要指定每个公开输入的完整结果集合 $Q(l)$，还可用限定词 $\lbrace h,l\rbrace.\lbrace\nu\in Q(l)\rbrace$ 同时给出 Over 和 Under，在每个固定输入上证明精确覆盖。

[在 Context Types 中表达 NI 与 GNI](ni-gni-context-types.tex) · [NI 类型与结果像契约](noninterference-type-review.tex) · [结果分离类型与 GNI](result-separation-gni.tex)

## 结果上下文

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $B_x$，$\mathsf{Low}(x)=B_x\ast B_x$ | 绑定与取值一致性 · binding / agreement | $B_x$ 要求资源绑定 $x$。两个因子都绑定 $x$ 时，相容性迫使取值一致。对应 `FBound` 和 `FLow`。 |
| $l\triangleright\mathsf{Low}(o)$ | 逻辑层的无干扰 · noninterference formula | 对不同且已绑定的 $l,o$，公开输入相同的环境在输出列 $o$ 上一致。对应 `FNoninterference`。 |
| $\ulcorner a\urcorner$ | 观察编码 · observation encoding | $\mathsf{cnat}(\mathsf{encode\_nat}(a))$，将可数类型的观察单射地编码为自然数常量。以下记 $B=O_{\mathsf{nat}}$。 |
| $W_o(P)$ | 输出资源 · output world | 由所有满足 $P(a)$ 的 $[o\mapsto\ulcorner a\urcorner]$ 组成，要求 $\exists a.\,P(a)$。满足 $o:\Box B$ 当且仅当所有观察相等。 |
| $W_{h,o}(R)$ | 输入与输出的结果资源 · result relation | 对非空关系 $R(i,a)$，用不同的新鲜列 $h,o$ 保存完整初态 $i$ 和观察 $a$ 的编码。两者均须可数。 |
| $(h:B)\ast(o:B)$ | 分离上下文 · separating context | 对任意两行 $(i,x),(j,y)$，要求存在行 $(i,y)$。此处 $h$ 保存完整初态。 |
| $r^\nu_{a,b}$，$\mathcal C_b$ | 输出能力及其集合 · output capability / family | $r^\nu_{a,b}$ 收集秘密 $a$、公开值 $b$ 下的所有返回值绑定。全定义时，GNI 要求 $\mathcal C_b=\lbrace r^\nu_{a,b}\mid a\in H\rbrace$ 只有一个元素，该元素可以包含多个结果。 |
| $\rho$ | 资源类型 · resource type | [资源类型文稿](context-separation-rules-and-examples.tex)中的提案。$\rho=\lbrace\lbrace l,\nu\rbrace.\lbrace\top\rbrace\rbrace\ast\lbrace\lbrace h\rbrace.\lbrace\top\rbrace\rbrace$ 在完整关系中分离 $(l,\nu)$ 和 $h$。若秘密域随 $l$ 变化，条件规格在各公开纤维内分别取乘积。 |

### 从结果上下文读出验证条件

取任意输入集合 $D$，其中任意两个初态均满足 $L$。令 $P_D(a)\iff\exists i\in D.\,P_i(a)$，$R_D(i,a)\iff i\in D\land P_i(a)$。有完成记录时，NI 检查 $W_o(P_D)$ 的持久绑定，GNI 检查 $W_{h,o}(R_D)$ 的分离上下文。

当 $L$ 自反且对称时，观察程序 $p$ 的两个判断分别对应以下公式。

$$
\begin{aligned}
\mathsf{ni\_context}(L,p)
 &\iff \forall i,j,x,y.\ L(i,j)\land P_i(x)\land P_j(y)\Longrightarrow x=y,\\
\mathsf{separated\_GNI}(L,p)
 &\iff \forall i,j,x,y.\ L(i,j)\land P_i(x)\land P_j(y)\Longrightarrow P_i(y).
\end{aligned}
$$

第二式中，$x$ 见证初态 $i$ 有完成执行，$y$ 是要在 $i$ 上重现的观察。交换 $i,j$ 即得两个方向的包含，因而两侧都有完成执行时要求 $S(i)=S(j)$。判断 `gni_context` 直接比较这两个非空输出资源。

[逻辑层 NI](../ContextLogic/theories/FormulaNoninterference.v) · [输出能力的单例语义](gni-singleton-output-capabilities.tex) · [CoreLang 推导第 3 节](ni-gni-core-derivations.tex) · [`output_persistent_iff`、`separated_result_iff`、`ni_context_iff` 与 `separated_GNI_iff`](../ContextTyping/theories/ObservationContexts.v)

## 双向类型推导

| 符号 | 术语 | 含义 |
| --- | --- | --- |
| $e\longrightarrow e'$，$e\longrightarrow^{\ast}\mathsf{ret}\,v$ | 小步求值 · small-step evaluation | 前者表示一步归约，后者表示经过零步或多步返回 $v$，也写作 $e\Downarrow v$。 |
| $\sigma\vdash e\Downarrow v$ | 环境中的求值 · evaluation in a store | 用 $\sigma$ 实例化开放项后可以返回 $v$。对应 `tm_eval_in_store`。 |
| $\Gamma\vdash e\Rightarrow A$ | 类型合成 · type synthesis | 输入 $\Gamma,e$，计算类型 $A$。例如合成应用的类型时，先从函数取得形参类型和返回类型。 |
| $\Gamma\vdash e\Leftarrow A$ | 类型检查 · type checking | 给定 $\Gamma,e,A$，检查能否构造推导。例如用形参类型检查实参。两个方向成功时都得到相应的声明式判断。 |
| $b[x]$，$A\equiv B$ | 打开绑定体与可转换性 · opening / convertibility | 在伪代码中，$b[x]$ 用新鲜自由变量 $x$ 打开绑定体 $b$。$\equiv$ 表示 Rocq 内核的可转换性。 |
| $u$，$R(u)$，$T(u)$ | 数值计算 · numeric computation | $u$ 描述支持的闭合自然数计算。$R(u)=\mathsf{Outputs}(u)$ 收集可达自然数，$T(u)$ 表示所有路径终止。 |
| $\mathsf{Upper}(u,Q)$，$\mathsf{Exact}(Q)$ | 上界与精确范围 · upper bound / exact range | 上界检查要求 $T(u)$ 及 $R(u)\subseteq Q$。检查精确目标还要求 $Q\subseteq R(u)$。对应 `check_upper`、`range_type` 和 `check_exact`。 |
| $p:I\to\mathsf{computation}(A)$ | 观察计算 · computation | $I$ 是输入类型，$A$ 是观察类型。$p$ 将每个初态映为一个可能包含非确定选择、回调或发散的计算。 |
| $\mathsf{image}(p(i),a)$ | 结果像 · image | 等价于 $P_i(a)$。$\mathsf{choose}$ 取两侧结果的并，$\mathsf{draw}(k)$ 对自然数选择 $n$ 作存在量化。 |
| $\mathsf{bind}(p,k)$ | 顺序组合 · bind | 结果 $a$ 可达当且仅当 $\exists w.\,\mathsf{image}(p,w)\land\mathsf{image}(k(w),a)$。后续计算使用本次执行实际取得的中间值。 |
| $e_{i,t}$，$t$ | 残余项与选择序列 · residual term / tape | `residual` 固定输入 $i$ 和有限自然数选择序列 $t$，布尔选择仍保留在项中。恢复全部观察时对 $t$ 作存在量化。 |
| `whole_type`，`completing_term` | 完整项与完成部分 · whole term / completing part | 前者对整个残余项合成类型。后者在数值片段内提取能返回的部分，成功时保留原项全部可达结果。 |
| `inferred_results p a` | 合成类型接受的观察 · inferred results | 存在选择序列，使完成部分合成的类型接受 $a$ 的编码。`inferred_results_exact` 证明它等价于 $\mathsf{image}(p,a)$。源程序与 $p$ 的对应需要单独证明。 |
| $\mathsf{VC}_n(e,v)$ | 有界可达性条件 · bounded reachability | 在深度 $n$ 内返回 $v$ 的验证条件。$\exists n.\,\mathsf{VC}_n(e,v)\iff e\Downarrow v$。单个深度的搜索只能排除该深度以内的见证。 |

[CoreLang 推导第 1、2、4 节](ni-gni-core-derivations.tex) · [双向规则](../ContextTyping/theories/ProgramInference.v) · [数值范围](../ContextTyping/theories/ContextSynthesis.v) · [观察计算](../ContextTyping/theories/ObservationTyping.v) · [合成结果](../ContextTyping/theories/SynthesisObservations.v) · [可达性条件](../ContextTyping/theories/CoreObservationVC.v)

## 安全检查与高阶契约

| 符号或标识符 | 术语 | 含义 |
| --- | --- | --- |
| $F(a,v)$ | 投影后的结果关系 · projected result relation | $\exists\sigma\in r.\ \sigma\vert_X=a\land\sigma\vdash e\Downarrow v$。有公开条件时，$r$ 取一个公开纤维。$a$ 是输入在 $X$ 上的联合赋值（key）。 |
| $C(a)$，$O(v)$ | 完成输入与结果投影 · completed key / output projection | $C(a)\iff\exists v.\,F(a,v)$，$O(v)\iff\exists a.\,F(a,v)$。 |
| `TotalCorrectness` | 全正确性 · total correctness | 采用原生类型判断，要求每个允许输入上的所有路径终止。分离条件为 $F(a,v)\iff a\in r\vert_X\land O(v)$。 |
| `CompletedExecutions` | 完成执行模式 · completed executions | 分离要求 $F(a,v)\iff C(a)\land O(v)$，等价于 $F(a,u)\land F(b,v)\Rightarrow F(a,v)$。空关系也满足此条件，但不能提供可达性见证。 |
| `runs`、`agreement`、`mix` | 验证条件 · verification condition（VC） | 依次描述可达关系、公开输出一致性和执行重组。NI 检查允许两次执行独立选择分支。GNI 的匹配可以使用新的选择。 |
| $Q_\sigma(v)$，`stable_on` | 逐输入覆盖与稳定性 · coverage / stability | 在每个输入上证明可达结果恰为 $Q_\sigma$，再证明公开投影相同的输入具有相同结果范围。这是条件分离的充分条件。 |
| `PublicNat`、`SecretNat`、`EffectData` | 关系契约 · relational contract | 分别要求两侧自然数相同、允许任意自然数对、按指定模型解释数据之间的关系。 |
| `EffectArrow A B` | 回调契约 · callback contract | 对满足关系 $A$ 的两侧实参，任取两次完成的调用，结果须满足 $B$。 |
| $s\sim s'\iff p(s)=p(s')$ | 显式状态传递 · state passing | H8 中 $s,s'$ 是两次执行的初态，$p$ 是公开投影。将第一次回调返回的状态传给第二次调用，契约保持两侧公开状态投影一致。 |
| `SecurityChecker.inspect` | 检查报告 · checking report | 接收模式、上下文、程序项和目标类型，列出合成的中间类型及证据、生成的验证条件和最终判断。 |
| `Verified`、`Refuted`、`Unknown` | 判断结果 · verdict | 分别对应已有推导、已有经验证的反例、搜索未能判定。GNI 反例还须证明目标观察在指定输入投影下不可达。 |

### 验证条件示例

- [N1 · secure](../ContextTyping/examples/HypraInteger.v) 的 NI 目标为 $\lbrace l\rbrace.\lbrace\Box O_{\mathsf{nat}}\rbrace$。两条可行路径分别返回 $2l$ 和 $l+l$。公开输入相等时，两次完成执行的输出相等。
- [G3 · 公开下界](../ContextTyping/examples/PublicMinimum.v) 的 GNI 目标为 $\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_{\mathsf{nat}}\rbrace\rbrace$。固定公开自然数 $l$ 后，每个秘密输入都能产生全部 $z\ge l$。在返回 $l+t$ 的分支取 $t=z-l$，在返回 $\max(l,x)$ 的分支取 $x=z$。

[检查器说明](security-checker.md) · [G1 与 G3 的推导](compositional-integer-choices.md) · [分离的两种模式](../Denotation/theories/ResultSeparation.v) · [完成执行判断](../ContextTyping/theories/CompletedChecking.v) · [关系契约](../ContextTyping/theories/EffectInference.v) · [H8](../ContextTyping/examples/ServiceEffects.v) · [检查器入口](../ContextTyping/theories/SecurityChecker.v)

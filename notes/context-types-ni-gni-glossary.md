# Context Types 与 NI/GNI 术语表

Zhe Zhou、Benjamin Delaware、Suresh Jagannathan，*Context Types: Bunched Modalities for Unifying Safety and Reachability*（arXiv:2611.13471v1）。

[程序与求值](#程序与求值) · [环境与资源](#环境与资源) · [Context Logic](#context-logic) · [类型与上下文](#类型与上下文) · [类型判断与解释](#类型判断与解释) · [类型规则](#类型规则) · [NI/GNI 文稿与实现](#nigni-文稿与实现)

## 程序与求值

图 1、图 4、附录 B 图 9、推论 4.11 和第 5 节。横线表示论文没有为该项单独命名或指定符号。

| 论文术语 | 论文符号 | 含义 |
| --- | --- | --- |
| core language | $\lambda C$ | 采用按值调用，表达式使用单子范式。给定环境后，每个表达式至多产生一个值。 |
| — | $\lambda C^{+}$ | 第 5 节引入非确定性生成器，同一表达式在不同执行中可以产生不同的值。 |
| expression, term | $e$ | 可以求值的程序表达式。 |
| value | $v$ | 包括变量、构造器构造的值和函数值。 |
| variable | $x,y,z,\nu$ | 指代绑定的值。 |
| data constructor | $d$ | 用于构造数据值，例如 $\mathrm{Cons}$ 和 $\mathrm{Nil}$。 |
| operation, primitive operator | $\mathrm{op}$ | 包括数据构造器和内置运算。 |
| function abstraction | $\lambda x:s.e$ | 在函数体 $e$ 中绑定基本类型为 $s$ 的形参 $x$。 |
| recursive function | $\mathrm{fix}\ f:s.\lambda x:s.e$ | 函数体内的 $f$ 指代函数自身。 |
| closure | — | 函数值保留其自由变量的绑定。多次调用同一函数值时共享这些绑定。 |
| nondeterministic choice operator | $e_1\oplus e_2$ | 通过布尔生成器选择执行其中一个分支。 |
| free variables | $\mathrm{FV}(e)$ | 在 $e$ 中自由出现的变量集合。 |
| — | $e[y\mapsto v]$ | 用 $v$ 替换 $e$ 中自由出现的 $y$，避免变量捕获。 |
| small-step operational semantics | $e\hookrightarrow e'$ | 表达式执行一步后得到 $e'$。 |
| reduction | $e\hookrightarrow^{\ast}v$ | 存在经过零步或多步到达值 $v$ 的执行。 |
| totality | $\mathrm{Total}(e)$ | 要求每条执行路径都终止。第 4.4 节将此条件写入类型解释。 |

## 环境与资源

定义 4.1、4.2，附录 D 定义 D.1–D.5。

| 论文术语 | 论文符号 | 含义 |
| --- | --- | --- |
| environment | $\sigma:\mathrm{Var}\rightharpoonup\mathrm{Value}$ | 从变量到值的部分映射。 |
| contextual capability, capability | $r\in\mathcal R$ | 由若干定义域相同的环境构成的非空集合。$\mathcal R$ 包含所有这样的集合。 |
| domain | $\mathrm{dom}(r)$ | $r$ 中每个环境共同绑定的变量集合。 |
| projection | $r\vert_X$ | 取 $\lbrace\sigma\vert_X\mid\sigma\in r\rbrace$，每个环境只保留 $X$ 中已绑定的变量。 |
| fiber | $\mathrm{Fib}(r,[x\mapsto v])$ | 对 $[x\mapsto v]\in r\vert_{\lbrace x\rbrace}$，取 $\lbrace\sigma\in r\mid\sigma(x)=v\rbrace$。每个环境保留全部绑定。 |
| compatibility | $r_1\uparrow r_2$ | 从两侧各取任意一个环境，它们在公共变量上的取值都相同。 |
| product | $r_1\times r_2$ | 两侧相容时，取所有 $\sigma_1\cup\sigma_2$，其中 $\sigma_1\in r_1$ 且 $\sigma_2\in r_2$。 |
| unit | $1=\lbrace\varnothing\rbrace$ | 只包含空环境的集合，是乘积的单位元。 |
| sum | $r_1+r_2$ | 两侧定义域相同时取 $r_1\cup r_2$。 |
| refinement relation, Kripke accessibility relation | $r_1\sqsubseteq r_2$ | $r_1=r_2\vert_{\mathrm{dom}(r_1)}$。扩展可以增加变量，并保留原有变量的全部取值组合。 |

## Context Logic

定义 4.3、脚注 8、定理 4.4 和定义 5.1。$P,Q$ 表示公式。

| 论文术语 | 论文符号 | 含义 |
| --- | --- | --- |
| forcing semantics | $r\models P$ | 公式 $P$ 在 $r$ 上成立。 |
| — | $P\models Q$ | 对每个 $r\in\mathcal R$，若 $r\models P$，则 $r\models Q$。 |
| Kripke Monotonicity | $r\sqsubseteq r'\land r\models P\Longrightarrow r'\models P$ | 公式在扩展下保持成立。 |
| atomic proposition | $\mathrm{Atom}(\phi)$ | $r$ 在 $\mathrm{FV}(\phi)$ 上的投影恰好包含该定义域上满足 $\phi$ 的所有环境。 |
| demonic modality | $\boxed{\scriptstyle\mathrm{o}}\,P$ | 存在 $r'\in\mathcal R$，使 $r\subseteq r'$ 且 $r'\models P$。 |
| angelic modality | $\boxed{\scriptstyle\mathrm{u}}\,P$ | 存在 $r'\in\mathcal R$，使 $r'\subseteq r$ 且 $r'\models P$。 |
| — | $\top$ | 在所有 $r$ 上成立。 |
| — | $\bot$ | 在所有 $r$ 上均不成立。 |
| additive conjunction | $P\land Q$ | 同一个 $r$ 同时满足两个公式。 |
| — | $P\lor Q$ | 当前的 $r$ 至少满足其中一个公式。 |
| additive implication | $P\Rightarrow Q$ | 对每个满足 $r\sqsubseteq r'$ 的 $r'$，若 $r'\models P$，则 $r'\models Q$。 |
| first-order quantifiers | $\forall x.P$ | $x$ 在 $r$ 中新鲜，且每个绑定了 $x$ 的扩展都满足 $P$。 |
| first-order quantifiers | $\exists x.P$ | $x$ 在 $r$ 中新鲜，且至少一个绑定了 $x$ 的扩展满足 $P$。 |
| multiplicative conjunction | $P\ast Q$ | 存在相容的 $r_1\models P$ 和 $r_2\models Q$，使 $r_1\times r_2\sqsubseteq r$。 |
| multiplicative implication | $P\mathbin{-\!\ast}Q$ | 每个与 $r$ 相容且满足 $P$ 的 $r'$ 都使 $r'\times r\models Q$。 |
| sum operator | $P\oplus Q$ | 存在同域的 $r_1\models P$ 和 $r_2\models Q$，使 $r_1+r_2\sqsubseteq r$。 |
| binding reference operator | $x\triangleright P$，$X\triangleright P$ | 对每个 $[x\mapsto v]\in r\vert_{\lbrace x\rbrace}$，要求 $\mathrm{Fib}(r,[x\mapsto v])\models P[x\mapsto v]$。集合形式依次绑定 $X$ 中的变量。 |
| persistent modality | $\Box P$ | 存在环境 $\sigma$，使 $\lbrace\sigma\rbrace\sqsubseteq r$ 且 $\lbrace\sigma\rbrace\models P$。 |

**逻辑公式的支持集（support set）**　用 $x.\lbrace P\rbrace$ 将 $x$ 加入公式 $P$ 的支持集，即 $\mathrm{FV}(x.\lbrace P\rbrace)=\lbrace x\rbrace\cup\mathrm{FV}(P)$。$r\models x.\lbrace P\rbrace$ 当且仅当 $x\in\mathrm{dom}(r)$ 且 $r\models P$。取 $P=\mathrm{True}$（即 $\top$）时，$x.\lbrace\mathrm{True}\rbrace$ 只要求 $r$ 绑定 $x$。

## 类型与上下文

图 1–3、图 10，第 2、3、5 节，定义 4.7–4.9 和定义 5.2。

| 论文术语 | 论文符号 | 含义 |
| --- | --- | --- |
| base type | $b$ | 包括 $\mathrm{unit}$、$\mathrm{bool}$、$\mathrm{nat}$ 和列表类型。 |
| basic type | $s$ | 基础类型或由基本类型构成的函数类型。 |
| basic type context | $\Sigma$ | 为变量指定基本类型。 |
| context type, refinement type | $\tau$ | 描述程序在给定上下文中的行为。 |
| qualifier | $\phi$ | 约束取值的谓词，可以引用外层绑定。 |
| fresh variable | $\nu$ | 在基础精化中绑定求值结果，供 $\phi$ 引用。 |
| type erasure | $\lfloor\tau\rfloor$ | 去除精化和模态，得到基本类型。 |
| type context | $\Gamma$ | 记录变量的类型及绑定之间的组合方式。 |
| empty context | $\varnothing$ | 不含变量绑定的上下文。 |
| variable binding | $x:\tau$ | 在上下文中为 $x$ 指定类型 $\tau$。 |
| typing context erasure | $\lfloor\Gamma\rfloor$ | 保留各变量及其擦除后的基本类型。 |
| entangled conjunction, dependent conjunction | $\Gamma_1,\Gamma_2$ | 两侧在同一个 $r$ 上成立，右侧可以引用左侧的绑定。 |
| independent conjunction | $\Gamma_1\ast\Gamma_2$ | 两侧分别良构，互不引用对方的绑定。上下文解释使用乘法合取。 |
| — | $\Gamma_1\oplus\Gamma_2$ | 用公式之和组合两组分别满足相应上下文的环境。 |
| entangled function type | $x:\tau_x\to\tau$ | 实参可以与闭包捕获的变量相关，返回类型可以引用 $x$。 |
| independent function type | $x:\tau_x\mathbin{-\!\ast}\tau$ | 实参与闭包通过乘积独立组合，返回类型可以引用 $x$。 |
| demonic context type | $\lbrace\nu:b\mid\phi\rbrace$ | 固定限定词引用的外部变量后，所有可达结果都满足 $\phi$。 |
| angelic context type | $[\nu:b\mid\phi]$ | 固定限定词引用的外部变量后，每个满足 $\phi$ 的值都需要一次执行作为见证。 |
| — | $\lbrace\nu:b\mid\top\rbrace$ | 允许基础类型 $b$ 的任意返回值。 |
| intersection type | $\tau_1\sqcap\tau_2$ | 同一表达式在同一个 $r$ 上同时满足两个类型。 |
| precise type | $\lbrace\nu:b\mid\phi\rbrace\sqcap[\nu:b\mid\phi]$ | 使用同一限定词约束上下界。第 3 节的原语在给定实参后由限定词唯一确定返回值。 |
| context sum type | $\tau_1\oplus\tau_2$ | 第 4.4 节用公式之和组合两侧的解释。第 5.2 节先用新鲜变量记录非确定性结果，再对该变量应用两侧的解释。 |
| persistent type | $\Box\tau$ | 用新鲜变量记录表达式的所有求值结果，再对该变量的类型解释施加持久模态。 |
| resource duplication | $x:\Box\tau\le_{\lbrace x\rbrace}x:\Box\tau\ast x:\Box\tau$ | 第 5.1 节通过上下文子类型关系复制持久绑定，使两侧共享同一个取值。 |

## 类型判断与解释

图 3–5、图 13、第 4.4 节、定义 4.7–4.9 和定理 4.10。

| 论文术语 | 论文符号 | 含义 |
| --- | --- | --- |
| well-formedness relations | $\Sigma\vdash_{\mathrm{WF}}\tau$ | 检查类型的作用域、限定词和擦除条件。 |
| well-formedness relations | $\Sigma\vdash_{\mathrm{WF}}\Gamma$ | 检查各绑定及上下文组合允许的依赖。 |
| typing judgement | $\Gamma\vdash e:\tau$ | 在上下文 $\Gamma$ 中可以推导出表达式 $e$ 具有类型 $\tau$。 |
| Type Denotation | $[\![\tau]\!]_\Sigma e$ | 把表达式映为描述其类型要求的公式。 |
| Type Context Denotation | $[\![\Gamma]\!]_\Sigma$ | 给出上下文要求满足的公式。单项绑定满足 $[\![x:\tau]\!]_\Sigma=[\![\tau]\!]_\Sigma x$。 |
| guard formula | $P_{\mathrm{guard}}$ | 固定 $\Sigma$ 中的变量后，要求表达式终止、具有擦除后的基本类型，且精化类型良构。 |
| — | $[\![e\hookrightarrow^{\ast}x]\!]_\Sigma$ | $\mathrm{dom}(\Sigma)\triangleright\mathrm{Atom}(e\hookrightarrow^{\ast}x)$。每个输入环境下，$x$ 记录全部可达结果。 |
| type subtyping | $\Gamma\vdash\tau_1<:\tau_2$ | 对任意表达式，在满足 $\Gamma$ 的条件下，前一类型的解释蕴含后一类型的解释。 |
| context subtyping | $\Gamma_1\le_X\Gamma_2$ | 每个满足 $\Gamma_1$ 的 $r$ 都对应一个满足 $\Gamma_2$ 的 $r'$，且 $r\vert_X=r'\vert_X$。 |
| operator typing function | $\mathrm{Ty}(\mathrm{op})$ | 给定原语，返回它的类型。 |
| Fundamental Theorem | $\Gamma\vdash e:\tau\Longrightarrow[\![\Gamma]\!]_{\varnothing}\models[\![\tau]\!]_{\lfloor\Gamma\rfloor}e$ | 在原语类型函数满足定义 4.9 时，类型推导保证相应的语义蕴含成立。 |

## 类型规则

图 4 和第 5.1 节。第二列列出规则中的判断或条件。

| 论文规则 | 论文符号 | 含义 |
| --- | --- | --- |
| T-AppOp | $\mathrm{Ty}(\mathrm{op})$，$\tau[x_i\mapsto v_i]$ | 按原语类型检查实参，再实例化返回类型。 |
| T-Lam | $\Gamma,x:\tau_x\vdash e:\tau$ | 将形参与原上下文组合，推导函数体的类型。 |
| T-LamI | $\Gamma\ast x:\tau_x\vdash e:\tau$ | 将形参与原上下文独立组合，推导函数体的类型。 |
| T-AppFun | $\Gamma\vdash v_1\,v_2:\tau[x\mapsto v_2]$ | 在同一上下文中检查函数和实参，将实参代入返回类型。 |
| T-AppFunI | $\Gamma_1\ast\Gamma_2\vdash v_1\,v_2:\tau[x\mapsto v_2]$ | 分别检查函数和实参，将两个上下文独立组合。 |
| T-Let | $\Gamma,x:\tau_1\vdash e_2:\tau_2$ | 在原上下文中推导绑定表达式的类型，加入绑定后推导主体的类型。 |
| T-LetI | $\Gamma_2\ast x:\tau_1\vdash e_2:\tau_2$ | 在 $\Gamma_1$ 下推导绑定表达式的类型，使用独立组合的上下文推导主体的类型。 |
| T-Sub | $\Gamma\vdash e:\tau_2$ | 使用类型子类型关系，将表达式的类型从 $\tau_1$ 扩大到 $\tau_2$。 |
| T-CtxSub | $\Gamma_1\le_{\mathrm{FV}(e)\cup\mathrm{FV}(\tau)}\Gamma_2$ | 将 $\Gamma_2$ 中的推导用于 $\Gamma_1$，保留表达式和类型所引用变量的联合投影。 |
| T-Fix | $\nu\prec x$ | 递归调用的实参须按良基关系严格小于当前参数。 |
| T-Match | $\bigoplus_{i\in I}\Gamma_i$，$\bigoplus_{i\in I}\tau_i$ | 证明可行分支的输入条件和结果类型，排除不可行分支，再组合各可行分支。 |
| T-PersI | $\Gamma\vdash v:\Box\tau$ | 要求 $\Gamma\vdash v:\tau$ 且 $[\![\Gamma]\!]\models\Box[\![\Gamma]\!]$。 |
| T-PersE | $\Gamma\vdash e:\Box\tau$ | 消去持久模态，得到 $\Gamma\vdash e:\tau$。 |

## NI/GNI 文稿与实现

[基础记号](#基础记号) · [观察与可达性](#观察与可达性) · [NI 与 GNI](#ni-与-gni) · [结果类型与函数规格](#结果类型与函数规格) · [双向推导与检查](#双向推导与检查) · [分离条件与检查模式](#分离条件与检查模式) · [高阶契约](#高阶契约)

数学判断沿用推导文稿的记号。等宽字体表示 Rocq 中的构造器、函数或检查结果。

### 基础记号

| 术语 | 记号 | 含义 |
| --- | --- | --- |
| 打开绑定体 · opening | $b[x]$ | 在推导伪代码中，用新鲜自由变量 $x$ 打开绑定体 $b$。 |
| 环境中的求值 · evaluation in a store | $\sigma\vdash e\Downarrow v$ | 用环境 $\sigma$ 实例化表达式 $e$ 后，存在返回值为 $v$ 的完成执行。 |
| 变量取值集合 · value projection | $\pi_x(r)$ | 对 $x\in\mathrm{dom}(r)$，取 $\lbrace\sigma(x)\mid\sigma\in r\rbrace$。其中每个元素是一个值，$r\vert_{\lbrace x\rbrace}$ 中的每个元素则是只绑定 $x$ 的环境。 |
| 多变量的 fiber | $\mathrm{Fib}(r,X,\eta)$ | 对 $\eta\in r\vert_X$，取 $\lbrace\sigma\in r\mid\sigma\vert_X=\eta\rbrace$。固定一个变量时使用论文定义 4.2 的记号。 |
| 绑定断言 · binding assertion | $x.\lbrace\mathrm{True}\rbrace$ | 只要求 $x\in\mathrm{dom}(r)$，不限制 $x$ 的取值。对应 Rocq 的 `FBound x`。 |
| 取值一致性 · agreement | $\mathsf{Low}(x)$ | 定义为 $x.\lbrace\mathrm{True}\rbrace\ast x.\lbrace\mathrm{True}\rbrace$。两个因子都绑定 $x$，相容性保证 $\pi_x(r)$ 只包含一个值。 |
| 声明支持集 · declared support set | $\mathrm{FV}(\phi)$ | 限定词声明观察的变量集合，可以包含不影响真值的变量。 |
| 支持集扩充 · support padding | $X.\lbrace\phi\rbrace$ | 将限定词的支持集扩大为 $X\cup\mathrm{FV}(\phi)$，仍在原支持集的投影上判定 $\phi$。 |
| 并类型 · union type | $\tau_1\sqcup\tau_2$ | 使用逻辑析取解释，当前资源满足任一侧即可。 |
| 公开结果类型 · low result type | $\mathsf{Low}_b$ | 文稿将其定义为 $\Box\lbrace\nu:b\mid\top\rbrace$。当前资源内的全部返回值一致，具体取值可以随资源改变。 |

[CoreLang 推导第 1 节](ni-gni-core-derivations.tex) · [环境求值](../ContextBasicDenotation/theories/TermEval.v) · [持久绑定与取值集合](persistent-binding-duplication.md) · [资源操作](../ContextAlgebra/theories/ResourceInterfaceCore.v) · [一致性公式](../ContextLogic/theories/FormulaNoninterference.v) · [支持集扩充](../ContextQualifier/theories/SupportPadding.v) · [类型语法](../ContextTypeLanguage/theories/Syntax.v) · [公开结果类型](../ContextTyping/theories/LowContextType.v)

### 观察与可达性

| 术语 | 记号 | 含义 |
| --- | --- | --- |
| 完成的执行 · completed execution | $\pi$ | 从初态运行到返回结果的一次执行。用 $(l_k,h_k,o_k)$ 记录执行 $\pi_k$ 的公开输入、秘密输入和公开输出。 |
| 公开输入 · public input | $l$ | 初态中允许公开的部分。 |
| 秘密输入 · secret input | $h$ | 执行开始时的秘密值。 |
| 公开输出 · public output | $o$ | 规格选定的可观察结果，可以是返回值、终态的公开投影或完整事件序列。 |
| 公开输入关系 · public input relation | $L(i,j)$ | 初态 $i,j$ 的公开投影相同。 |
| 观察程序 · observation program | $p:I\to\mathsf{computation}(A)$ | 将初态映为可能包含选择、回调或发散的计算。$I$ 表示初态类型，$A$ 表示观察类型。 |
| 可达结果集合 · reachable output set | $S(i)$ | 收集初态 $i$ 下所有完成执行的公开输出，忽略重复次数和概率。 |
| 可达观察 · reachable observation | $a\in S(i)$ | 从初态 $i$ 出发，存在产生观察 $a$ 的完成执行。 |
| 顺序组合 · bind | $\mathsf{bind}(p,k)$ | 计算 $p$ 产生中间值 $w$ 后执行 $k(w)$。观察 $a$ 可达当且仅当存在 $p$ 可以返回的 $w$ 使 $k(w)$ 可以返回 $a$。 |
| 自然数抽样 · draw | $\mathsf{draw}(k)$ | 观察 $a$ 可达当且仅当存在自然数 $n$ 使 $k(n)$ 能返回 $a$。 |
| 观察编码 · observation encoding | $\ulcorner a\urcorner$ | 将可数类型的观察单射地编码为自然数常量。 |
| 输出能力 · output capability | $r^\nu_{a,b}$ | 固定秘密输入 $a$ 和公开输入 $b$。当 $S((b,a))$ 非空时，取 $\lbrace[\nu\mapsto v]\mid v\in S((b,a))\rbrace$，其中 $\nu$ 为新鲜变量。 |
| 输出能力的集合 · family of output capabilities | $\mathcal C_b$ | $\mathcal C_b=\lbrace r^\nu_{a,b}\mid a\in H\rbrace$，其中 $H$ 为秘密输入域，假设每个输入都有完成执行。集合只有一个元素时，该元素仍可包含多个结果。 |
| 输入与输出的结果资源 · result relation | $W_{h,o}(R)$ | 对非空关系 $R(i,a)$，收集所有满足关系的 $[h\mapsto\ulcorner i\urcorner,o\mapsto\ulcorner a\urcorner]$。这里 $h,o$ 是不同的新鲜列，分别保存完整初态和观察的编码。 |

[CoreLang 推导第 3、4 节](ni-gni-core-derivations.tex) · [观察计算](../ContextTyping/theories/ObservationTyping.v) · [合成结果](../ContextTyping/theories/SynthesisObservations.v) · [输出能力的单例语义](gni-singleton-output-capabilities.tex)

### NI 与 GNI

以下性质只量化完成的执行。初态 $i=(l,h)$ 由公开输入和秘密输入共同确定。

| 术语 | 记号 | 含义 |
| --- | --- | --- |
| 无干扰 · Noninterference | $\mathrm{NI}$ | 公开输入相同的执行具有相同的公开输出。<br>$\forall\pi_1,\pi_2.\ l_1=l_2\Rightarrow o_1=o_2$<br>在记录初始公开输入 $l$ 和输出 $o$ 的非空资源上，用 $l\triangleright\mathsf{Low}(o)$ 表达这一条件。 |
| 广义无干扰 · Generalized Noninterference | $\mathrm{GNI}$ | 对公开输入相同的两次执行，可以将第一次的秘密输入与第二次的公开输出组合为一次完成的执行。<br>$\forall\pi_1,\pi_2.\ l_1=l_2\Rightarrow\exists\pi_3.\ (l_3,h_3,o_3)=(l_2,h_1,o_2)$<br>等价地，若 $L(i,j)$ 且 $S(i),S(j)$ 均非空，则 $S(i)=S(j)$。 |
| 匹配执行 · matching execution | $\pi_3$ | 见证 GNI 中的存在量词。匹配执行可以重新选择非确定分支。 |
| 超霍尔三元组 · Hyper Hoare Logic (HHL) triple | $\lbrace P\rbrace\ C\ \lbrace Q\rbrace$ | 对每个初态集合 $S$，要求 $P(S)\Rightarrow Q(\mathrm{Post}(C,S))$。$\mathrm{Post}$ 收集全部完成记录。 |
| 记录全称量词 · universal record quantifier | $\forall\langle a\rangle$ | 对当前集合中的每条记录 $a$ 进行量化。 |
| 记录存在量词 · existential record quantifier | $\exists\langle a\rangle$ | 在当前集合中寻找一条满足条件的记录 $a$。 |
| 逐记录断言 · HHL universal assertion | $\mathrm{Box}(p)$ | 定义为 $\forall\langle a\rangle.\,p(a)$，要求每条记录都满足谓词 $p$。 |

[HHL 基准](ni-gni-hhl-benchmarks.typ) · [逻辑层 NI](context-logic-noninterference.tex) · [观察判断与上下文解释](../ContextTyping/theories/ObservationContexts.v)

### 结果类型与函数规格

函数规格沿用 $f=\lambda h.\lambda l.e$，假设函数闭合、纯且全定义，输入域为非空乘积。$H,L,B$ 分别表示秘密输入、公开输入和结果的基础类型。为缩短函数类型，文稿用 $O_b$ 表示 $\lbrace\nu:b\mid\top\rbrace$。

| 术语 | 记号 | 含义 |
| --- | --- | --- |
| 带索引的类型 · indexed type | `CTIndexed op X T` | Rocq 用同一构造器表示下列两种类型操作。索引 $X$ 在当前绑定深度良构，两种操作都保留内部类型 $\tau$ 的擦除，外部支持集为 $X\cup\mathrm{FV}(\tau)$。 |
| 类型层 dot · dot type | $X.\lbrace\tau\rbrace$ | 在每个 $X$ 纤维内检查代入固定赋值后的整个内部类型。$[\![X.\lbrace\tau\rbrace]\!]_\Sigma e=X\triangleright([\![\tau]\!]_\Sigma e)$。 |
| 完整结果资源 · result resource | $R_e(r)$ | 对新鲜的 $\nu$，取 $\lbrace\sigma[\nu\mapsto v]\mid\sigma\in r,\ \sigma\vdash e\Downarrow v\rbrace$，保留每份完整输入及其所有可达结果。 |
| 结果分离类型 · result separation type | $\ast_X\lbrace\tau\rbrace$ | 检查 $\tau$。在全定义、作用域及闭合前提下，另要求 $R_e(r)\vert_{X\cup\lbrace\nu\rbrace}=r\vert_X\times R_e(r)\vert_{\lbrace\nu\rbrace}$。其他列仍可与结果相关。 |
| 资源类型 · resource type | $\rho$ | [资源类型文稿](context-separation-rules-and-examples.tex)中的提案。例如 $\rho=\lbrace\lbrace l,\nu\rbrace.\lbrace\top\rbrace\rbrace\ast\lbrace\lbrace h\rbrace.\lbrace\top\rbrace\rbrace$ 在完整关系中分离 $(l,\nu)$ 和 $h$。 |
| NI 函数类型 | $h:O_H\to l:O_L\to\lbrace l\rbrace.\lbrace\Box O_B\rbrace$ | dot type 固定公开输入 $l$，持久类型要求该纤维内的返回值一致。[N1](../ContextTyping/examples/HypraInteger.v) 的两条可行路径分别返回 $2l$ 和 $l+l$。 |
| GNI 函数类型 | $h:O_H\to l:O_L\mathbin{-\!\ast}(\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_B\rbrace\rbrace)$ | dot type 固定 $l$，result separation 要求每个 $h$ 具有相同的结果集合。[G3](../ContextTyping/examples/PublicMinimum.v) 在 $l\ge 0$ 时，两支都能产生每个 $z\ge l$。 |
| 一致性保持类型 · Low-to-Low type | $h:O_H\to l:\mathsf{Low}_L\to\mathsf{Low}_B$ | 公开输入在当前资源上一致时，返回值也一致。 |
| 依赖公开输入的精化 · dependent refinement | $h:O_H\to l:O_L\to\lbrace\nu:B\mid\nu=g(l)\rbrace$ | 给定限定词可表达的 $g$，直接指定公开输出函数。这是 NI 的充分条件。 |

[在 Context Types 中表达 NI 与 GNI](ni-gni-context-types.tex) · [NI 类型与结果像契约](noninterference-type-review.tex) · [结果分离类型与 GNI](result-separation-gni.tex) · [索引类型解释](../Denotation/theories/IndexedTypeLaws.v) · [结果投影的乘积](../Denotation/theories/ProjectedResultProduct.v) · [完成执行的检查规则](../ContextTyping/theories/CompletedChecking.v)

### 双向推导与检查

| 术语 | 记号或实现 | 含义 |
| --- | --- | --- |
| 类型合成 · synthesis | $\Gamma\vdash e\Rightarrow\tau$ | 给定上下文 $\Gamma$ 和表达式 $e$，合成类型 $\tau$。 |
| 类型检查 · checking | $\Gamma\vdash e\Leftarrow\tau$ | 给定 $\Gamma$、$e$ 和目标类型 $\tau$，检查能否构造相应的推导。 |
| 可转换性 · convertibility | $A\equiv B$ | Rocq 内核通过计算判定两个表达式相等。 |
| 闭合数值计算 · closed numeric computation | $u$ | 闭合自然数计算的语法表示。`term u` 给出对应的 CoreLang 项，$R(u)$ 表示它的可达结果集合。 |
| 上界检查 · upper-bound check | `check_upper u Q` | 在支持的数值片段内，检查每条路径都终止且 $R(u)\subseteq Q$。 |
| 精确范围检查 · exact range check | `check_exact u Q` | 在上界检查之外还要求 $Q\subseteq R(u)$。 |
| 自然数选择序列 · tape | $\theta$ | 依次给出有限次自然数抽样的结果。布尔选择仍可变化。 |
| 残余项 · residual term | $e_{i,\theta}$ | 固定初态 $i$ 和选择序列 $\theta$ 后生成的 CoreLang 项。恢复全部可达观察时，对 $\theta$ 作存在量化。 |
| 完整残余项的类型合成 · whole-term synthesis | `whole_type` | 为整个 $e_{i,\theta}$ 合成类型，要求全部路径终止。 |
| 完成部分 · completing part | `completing_term e` | 在数值片段内提取能返回的部分。成功时保留原项的全部可达结果。 |
| 有界可达性条件 · bounded reachability | $\mathsf{VC}_n(e,v)$ | 在深度 $n$ 内返回 $v$ 的条件。$\exists n.\,\mathsf{VC}_n(e,v)\iff e\hookrightarrow^{\ast}v$。固定深度只能排除该深度内的见证。 |

[双向规则](../ContextTyping/theories/ProgramInference.v) · [数值范围](../ContextTyping/theories/ContextSynthesis.v) · [残余项与合成](../ContextTyping/theories/SynthesisObservations.v) · [可达性条件](../ContextTyping/theories/CoreObservationVC.v)

### 分离条件与检查模式

有公开条件时，$r$ 取固定公开输入后的一个纤维。$X$ 是需要与结果分离的输入列集合。

| 术语 | 记号或实现 | 含义 |
| --- | --- | --- |
| 输入投影 · input key | $a\in r\vert_X$ | 输入在 $X$ 上实际出现的联合赋值。 |
| 投影后的结果关系 · projected result relation | $F(a,v)$ | $\exists\sigma\in r.\ \sigma\vert_X=a\land\sigma\vdash e\Downarrow v$。 |
| 有完成执行的输入投影 · completed key | $C(a)$ | $\exists v.\,F(a,v)$。 |
| 结果投影 · observed result | $O(v)$ | $\exists a.\,F(a,v)$。 |
| 全正确性 · Total correctness | `TotalCorrectness` | 采用原生类型判断，要求每个允许输入上的所有路径终止。分离条件为 $F(a,v)\iff a\in r\vert_X\land O(v)$。 |
| 完成执行模式 · Completed executions | `CompletedExecutions` | 分离条件为 $F(a,v)\iff C(a)\land O(v)$，等价于 $F(a,u)\land F(b,v)\Rightarrow F(a,v)$。空关系也满足此条件。 |
| 执行公式 · execution formula | `runs` | 对支持的整数项，用符号公式描述指定输入与结果的可达关系。 |
| 逐输入精确覆盖 · pointwise exact coverage | `ChoiceRanges.checks` | 对每个固定输入 $\sigma$，证明所有结果满足 $Q_\sigma$，并为每个满足它的结果给出执行见证。 |
| 公开输入上的稳定性 · stability | `ChoiceRanges.stable_on` | 公开投影相同的输入具有相同的结果范围。结合逐输入精确覆盖可推出条件分离。 |
| 检查报告 · checking report | `SecurityChecker.inspect` | 接收模式、上下文、程序项和目标类型，列出合成的中间类型及证据、验证条件和最终判断。 |
| 验证通过 | `Verified` | 已构造指定模式和目标的推导。 |
| 反例成立 | `Refuted` | 已验证反例。GNI 反例还须证明指定输入投影下缺少所需的匹配结果。 |
| 尚未判定 | `Unknown` | 搜索未得到推导或经验证的反例。 |

[投影与重组](../ContextAlgebra/theories/ResultSeparation.v) · [分离模式](../Denotation/theories/ResultSeparation.v) · [验证条件](../ContextTyping/theories/QuantifiedVC.v) · [范围与稳定性](../ContextTyping/theories/IntegerChoices.v) · [检查模式与结论](../ContextTyping/theories/CompletedChecking.v) · [检查器入口](../ContextTyping/theories/SecurityChecker.v)

### 高阶契约

| 术语 | 记号或实现 | 含义 |
| --- | --- | --- |
| 公开自然数契约 | `PublicNat` | 两侧的自然数必须相等。 |
| 秘密自然数契约 | `SecretNat` | 允许任意自然数对。 |
| 数据关系契约 · relational data contract | `EffectData T k` | 由模型中编号 $k$ 的关系解释两侧的值，擦除类型为 $T$。 |
| 回调契约 · callback contract | `EffectArrow A B` | 对满足关系 $A$ 的两侧实参，任取两次完成的调用，结果须满足 $B$。 |
| 显式状态传递 · state passing | $s\mapsto(w,t)$ | 调用接收初态 $s$，返回值 $w$ 及终态 $t$。H8 将第一次回调返回的状态传给第二次调用，契约保持两侧公开投影一致。 |

[关系契约](../ContextTyping/theories/EffectInference.v) · [H8](../ContextTyping/examples/ServiceEffects.v) · [检查器说明](security-checker.md)

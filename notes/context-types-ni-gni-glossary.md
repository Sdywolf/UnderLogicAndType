# Context Types 与 NI/GNI 术语表

Zhe Zhou、Benjamin Delaware、Suresh Jagannathan，*Context Types: Bunched Modalities for Unifying Safety and Reachability*（arXiv:2611.13471v1）。

[程序与求值](#程序与求值) · [环境与资源](#环境与资源) · [Context Logic](#context-logic) · [类型与上下文](#类型与上下文) · [类型判断与解释](#类型判断与解释) · [类型规则](#类型规则) · [待选择的条目](#待选择的条目)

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

## 待选择的条目

以下术语和符号来自 NI/GNI 文稿或 Rocq 实现。每行对应一个含义，字母标记可选写法。只有一项时可选择保留或删除。术语和符号可以分别选择，例如 `08 术语 A，符号 B`。未选择的条目保持待定。

[基础记号](#基础记号) · [观察与可达性](#观察与可达性) · [NI 与 GNI](#ni-与-gni) · [结果类型与函数规格](#结果类型与函数规格) · [双向推导与检查](#双向推导与检查) · [分离条件与检查模式](#分离条件与检查模式) · [高阶契约](#高阶契约)

### 基础记号

| 编号与术语候选 | 符号候选 | 含义 |
| --- | --- | --- |
| 01 打开绑定体 · opening | A $b[x]$ · B `open_tm` | 用新鲜自由变量 $x$ 打开绑定体 $b$。 |
| 02 环境中的求值 · evaluation in a store | A $\sigma\vdash e\Downarrow v$ · B $\sigma(e)\hookrightarrow^{\ast}v$ · C `tm_eval_in_store σ e v` | 用环境 $\sigma$ 实例化开放项后可以返回 $v$。 |
| 03 变量取值集合 · value projection | A $r(x)$ · B $\pi_x(r)$ | 收集 $\lbrace\sigma(x)\mid\sigma\in r\rbrace$，元素是值。 |
| 04 多变量的 fiber | A $\mathrm{Fib}(r,X,\eta)$ · B $\mathrm{Fiber}(r,X,\eta)$ · C `res_fiber_from_projection` | 对 $\eta\in r\vert_X$，取 $\lbrace\sigma\in r\mid\sigma\vert_X=\eta\rbrace$。 |
| 05 变量已绑定 · binding assertion | A $B_x$ · B `FBound x` | $x\in\mathrm{dom}(r)$，具体取值任意。 |
| 06 A 取值一致性 · agreement<br>B 投影一致性 · constancy | A $\mathsf{Low}(x)$ · B $B_x\ast B_x$ · C `FLow x` · D $\mathrm{Low}(I)$（HHL） | 所有环境中 $x$ 的取值相同。HHL 比较记录的投影 $I$，允许记录集合为空。 |
| 07 声明支持集 · declared support set | A $\mathrm{FV}(\phi)$ · B `qual_vars` | 限定词声明观察的变量集合，可以包含不影响真值的变量。 |
| 08 A 限定词的 dot · qualifier dot<br>B 支持集扩充 · support padding | A $X.\lbrace\phi\rbrace$ · B `qual_pad X q` | 将支持集扩大为 $X\cup\mathrm{FV}(\phi)$，仍在原支持集的投影上判定 $\phi$。 |
| 09 并类型 · union type | A $\tau_1\sqcup\tau_2$ · B `CTUnion` | 用逻辑析取解释，当前资源满足任一侧即可。 |
| 10 公开结果类型 · low result type | A $\mathsf{Low}_b$ · B $\Box O_b$ · C `low_context_ty b` | 当前资源内所有返回值一致，具体取值可以随资源改变。 |

[程序求值](../ContextBasicDenotation/theories/TermEval.v) · [资源操作](../ContextAlgebra/theories/ResourceInterfaceCore.v) · [一致性公式](../ContextLogic/theories/FormulaNoninterference.v) · [支持集扩充](../ContextQualifier/theories/SupportPadding.v) · [类型语法](../ContextTypeLanguage/theories/Syntax.v) · [公开结果类型](../ContextTyping/theories/LowContextType.v)

### 观察与可达性

| 编号与术语候选 | 符号候选 | 含义 |
| --- | --- | --- |
| 11 完成执行 · completed execution | A $\pi$ · B $\pi_k=(l_k,h_k,o_k)$ | 从初态运行到返回结果的一次执行。三元组记录公开输入、初始秘密和公开输出。 |
| 12 公开输入 · public input | A $l$ · B $L_{\rm in}(\pi)$ · C $I$（HHL） | 初态中允许公开的部分。 |
| 13 初始秘密 · secret input | A $h$ · B $H_{\rm in}(\pi)$ · C $H$（HHL） | 执行开始时的秘密输入。HHL 用逻辑变量保存快照。 |
| 14 A 公开输出 · public output<br>B 公开观察 · observation | A $o$ · B $L_{\rm out}(\pi)$ · C $O$（HHL） | 规格选择的返回值、公开终态投影或完整事件序列。 |
| 15 A 公开输入关系 · public input relation<br>B 低等价关系 · low equivalence | A $L(i,j)$ · B `low i j` · C $s\sim s'$（H8） | 两个初态的公开投影相同。H8 使用 $p(s)=p(s')$。 |
| 16 观察程序 · observation program | A $p:I\to\mathsf{computation}(A)$ | 将初态映为可能包含选择、回调或发散的计算。$I$ 为输入类型，$A$ 为观察类型。 |
| 17 A 可达观察 · reachable observation<br>B 结果可达性 · image membership | A $P_i(a)$ · B $M(i,a)$ · C $J(p(i),a)$ · D $a\in S(i)$<br>E `image (p i) a` · F `observable (p i) a` · G `inferred_image (p i) a` · H `inferred_results (p i) a` | 初态 $i$ 存在产生观察 $a$ 的完成执行。对可数观察，四个实现判断的等价性见 `observable_exact`、`inferred_observable` 和 `inferred_results_exact`。 |
| 18 可达结果集合 · reachable output set | A $S$ · B $S(i)$ · C $S(h)$（固定公开输入）<br>D $R(e)$ · E $R(u)$ · F $\mathsf{Outputs}(u)$ · G `outputs u`（闭合数值计算） | 收集指定输入范围内所有可达结果，忽略重复次数和概率。数值实例中 $e$ 是由 $u$ 表示的闭合项。 |
| 19 顺序组合 · bind | A $\mathsf{bind}(p,k)$ · B `bind` | $a$ 可达当且仅当 $\exists w.\,\mathsf{image}(p,w)\land\mathsf{image}(k(w),a)$。后续计算接收本次执行取得的中间值。 |
| 20 自然数抽样 · draw | A $\mathsf{draw}(k)$ · B `draw` | $a$ 可达当且仅当存在自然数 $n$ 使 $\mathsf{image}(k(n),a)$ 成立。 |
| 21 观察编码 · observation encoding | A $\ulcorner a\urcorner$ · B $\mathsf{cnat}(\mathsf{encode\_nat}(a))$ · C `literal a` | 将可数类型的观察单射地编码为自然数常量。 |
| 22 A 输出资源 · output world<br>B 输出能力 · output capability | A $W_o(P)$ · B $r^\nu_{a,b}$ · C `output_world` | 非空的单列资源。编码形式为 $\lbrace[o\mapsto\ulcorner v\urcorner]\mid P(v)\rbrace$。文稿固定秘密 $a$ 和公开值 $b$，用 $\nu$ 绑定未编码的返回值。 |
| 23 输出能力的集合 · family of output capabilities | A $\mathcal C_b=\lbrace r^\nu_{a,b}\mid a\in H\rbrace$ | 固定公开值 $b$，收集各秘密的输出资源。即使集合只有一个元素，该元素仍可包含多个结果。 |
| 24 输入与输出的结果资源 · result relation | A $W_{h,o}(R)$ · B `result_relation` | 对非空关系 $R(i,a)$，用不同的新鲜列 $h,o$ 保存完整初态 $i$ 和观察 $a$ 的编码。两种值均须可数。 |

[CoreLang 推导第 3、4 节](ni-gni-core-derivations.tex) · [观察计算](../ContextTyping/theories/ObservationTyping.v) · [合成结果](../ContextTyping/theories/SynthesisObservations.v) · [输出能力的单例语义](gni-singleton-output-capabilities.tex)

### NI 与 GNI

按完成执行解释性质。初态 $i=(l,h)$，$L$ 自反且对称。令 $D$ 遍历公开输入两两相同的初态集合，$P_D(a)\iff\exists i\in D.\,P_i(a)$，$R_D(i,a)\iff i\in D\land P_i(a)$。只对有完成记录的 $D$ 构造结果资源。观察须可数，使用双列结果资源时初态也须可数。下表中 $B$ 代表 $\lbrace\nu:\mathrm{nat}\mid\top\rbrace$，`keys` 指定公开列。

| 编号与术语候选 | 符号候选 | 含义 |
| --- | --- | --- |
| 25 A 无干扰 · Noninterference<br>B 函数依赖 · functional dependence | A $\mathrm{NI}$ · B $=(l,o)$ · C $o\perp_l o$ · D $l\triangleright\mathsf{Low}(o)$<br>E `FNoninterference l o` · F `NI` · G `inferred_NI` · H `ni_context` · I `agreement keys p` | 公开输入相同的执行具有相同的公开输出。<br>$\forall\pi_1,\pi_2.\ l_1=l_2\Rightarrow o_1=o_2$<br>$\forall i,j,x,y.\ L(i,j)\land P_i(x)\land P_j(y)\Rightarrow x=y$<br>$W_o(P_D)\models[\![o:\Box B]\!]$ |
| 26 A 广义无干扰 · Generalized Noninterference<br>B 条件独立 · conditional independence | A $\mathrm{GNI}$ · B $h\perp_l o$ · C $\mathrm{Mix}(H,O)$（固定公开输入）<br>D `GNI` · E `inferred_GNI` · F `gni_context` · G `separated_GNI` · H `mix_spec` · I `mix keys p` | 公开输入相同且都有完成执行时，$S(i)=S(j)$。<br>$\forall\pi_1,\pi_2.\ l_1=l_2\Rightarrow\exists\pi_3.\ (l_3,h_3,o_3)=(l_2,h_1,o_2)$<br>$\forall i,j,x,y.\ L(i,j)\land P_i(x)\land P_j(y)\Rightarrow P_i(y)$<br>$W_{h,o}(R_D)\models[\![(h:B)\ast(o:B)]\!]$ |
| 27 A 匹配执行 · matching execution<br>B 重组见证 · witness | A $\pi_3$ · B $c$（HHL） | 匹配执行可以重新选择非确定分支。HHL 要求 $c(H)=a(H)$ 且 $O(c)=O(b)$。 |
| 28 超霍尔三元组 · Hyper Hoare Logic（HHL）triple | A $\lbrace P\rbrace\ C\ \lbrace Q\rbrace$ | 对每个初态集合 $S$，要求 $P(S)\Rightarrow Q(\mathrm{Post}(C,S))$。$\mathrm{Post}$ 收集全部完成记录。 |
| 29 记录全称量词 · universal record quantifier | A $\forall\langle a\rangle$ | 对当前集合的每条记录 $a$ 进行量化。 |
| 30 记录存在量词 · existential record quantifier | A $\exists\langle a\rangle$ | 在当前集合中寻找一条满足条件的记录 $a$。 |
| 31 逐记录断言 · HHL universal assertion | A $\mathrm{Box}(p)$ | 当前集合中的每条记录都满足谓词 $p$。 |

[HHL 基准](ni-gni-hhl-benchmarks.typ) · [逻辑层 NI](context-logic-noninterference.tex) · [观察判断与上下文解释](../ContextTyping/theories/ObservationContexts.v)

### 结果类型与函数规格

函数规格沿用 $f=\lambda h.\lambda l.e$，假设函数闭合、纯且全定义，输入域为非空乘积。$H,L,B$ 分别表示秘密输入、公开输入和结果的基础类型。文稿的 $O_b$ 展开为 $\lbrace\nu:b\mid\top\rbrace$。Rocq 返回类型中的 `L`、`X` 分别代表公开列集合和秘密列集合，`T` 代表 $O_B$。

| 编号与术语候选 | 符号候选 | 含义 |
| --- | --- | --- |
| 32 带索引的类型 · indexed type | A `CTIndexed op X T` | 索引 $X$ 在当前绑定深度良构。两种操作均保留内部类型的擦除，外部支持集为 $X\cup\mathrm{FV}(\tau)$。 |
| 33 A 类型层 dot · dot type<br>B 纤维类型 · fiber type | A $X.\lbrace\tau\rbrace$ · B `CTDot X T` · C `CTIndexed FiberDot X T` | 在每个 $X$ 纤维内检查代入固定赋值后的整个内部类型。$[\![X.\lbrace\tau\rbrace]\!]_\Sigma e=X\triangleright([\![\tau]\!]_\Sigma e)$。 |
| 34 A 完整结果资源 · result resource<br>B 结果像 · result image | A $R_e(r)$ · B $\mathrm{Img}_f(r)$（确定性函数） | $\lbrace\sigma[\nu\mapsto v]\mid\sigma\in r,\ \sigma\vdash e\Downarrow v\rbrace$。保留每份完整输入及其所有可达结果，$\nu$ 新鲜。 |
| 35 结果分离类型 · result separation type | A $\ast_X\lbrace\tau\rbrace$ · B `CTResultSep X T` · C `CTIndexed ResultSep X T` | 检查 $\tau$。在全定义、作用域及闭合前提下，另要求 $R_e(r)\vert_{X\cup\lbrace\nu\rbrace}=r\vert_X\times R_e(r)\vert_{\lbrace\nu\rbrace}$。其他列仍可与结果相关。 |
| 36 资源类型 · resource type | A $\rho$ | [资源类型文稿](context-separation-rules-and-examples.tex)提出 $\rho=\lbrace\lbrace l,\nu\rbrace.\lbrace\top\rbrace\rbrace\ast\lbrace\lbrace h\rbrace.\lbrace\top\rbrace\rbrace$，在完整关系中分离 $(l,\nu)$ 和 $h$。 |
| 37 NI 类型 · dot type | A $\mathsf{NI}_B(l)=\lbrace l\rbrace.\lbrace\Box O_B\rbrace$<br>B $T_{\mathrm{NI}}=h:O_H\to l:O_L\to\lbrace l\rbrace.\lbrace\Box O_B\rbrace$<br>C `CTDot L (CTPersist T)` | 固定 $l$ 后要求输出一致。A 和 C 表示返回类型，B 表示完整函数类型。[N1](../ContextTyping/examples/HypraInteger.v) 的两条可行路径分别返回 $2l$ 和 $l+l$。 |
| 38 GNI 类型 · dot type + result separation | A $\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_B\rbrace\rbrace$<br>B $\tau_{\mathrm{GNI}}=h:O_H\to l:O_L\mathbin{-\!\ast}(\lbrace l\rbrace.\lbrace\ast_{\lbrace h\rbrace}\lbrace O_B\rbrace\rbrace)$<br>C `CTDot L (CTResultSep X T)` | 外层 dot 固定 $l$，内层结果分离要求每个 $h$ 具有相同的结果集合。A 和 C 表示返回类型，B 表示完整函数类型。[G3](../ContextTyping/examples/PublicMinimum.v) 中给定 $z\ge l$，分别取 $t=z-l$ 和 $x=z$，使 $l+t$ 和 $\max(l,x)$ 均返回 $z$。 |
| 39 一致性保持类型 · Low-to-Low type | A $T_{\mathrm{pres}}=h:O_H\to l:\mathsf{Low}_L\to\mathsf{Low}_B$ | 公开输入在当前资源上一致时，返回值也一致。 |
| 40 依赖公开输入的精化 · dependent refinement | A $h:O_H\to l:O_L\to\lbrace\nu:B\mid\nu=g(l)\rbrace$ | 给定限定词可表达的 $g$，直接指定公开输出函数。这是 NI 的充分条件。 |

[在 Context Types 中表达 NI 与 GNI](ni-gni-context-types.tex) · [NI 类型与结果像契约](noninterference-type-review.tex) · [结果分离类型与 GNI](result-separation-gni.tex) · [索引类型解释](../Denotation/theories/IndexedTypeLaws.v) · [结果投影的乘积](../Denotation/theories/ProjectedResultProduct.v) · [完成执行的检查规则](../ContextTyping/theories/CompletedChecking.v)

### 双向推导与检查

| 编号与术语候选 | 符号候选 | 含义 |
| --- | --- | --- |
| 41 类型合成 · type synthesis | A $\Gamma\vdash e\Rightarrow A$ · B $\mathsf{Synth}(\Gamma,e)$ · C `ProgramInference.infer_context_type` | 输入上下文和项，计算类型 $A$。 |
| 42 类型检查 · type checking | A $\Gamma\vdash e\Leftarrow A$ · B $\mathsf{Check}(\Gamma,e,A)$ · C `ProgramInference.check_context_type` | 给定上下文、项和预期类型，检查能否构造推导。 |
| 43 可转换性 · convertibility | A $A\equiv B$ | Rocq 内核通过计算判定两个表达式相等。 |
| 44 闭合数值计算 · closed numeric computation | A $u$ · B `numeric` | 支持的闭合自然数计算的语法表示，`term u` 给出对应的 CoreLang 项。 |
| 45 上界检查 · upper-bound check | A $\mathsf{Upper}(u,Q)$ · B `check_upper u Q` | 要求计算终止且 $R(u)\subseteq Q$。 |
| 46 精确范围检查 · exact range check | A `check_exact u Q` | 在上界检查之外还要求 $Q\subseteq R(u)$。 |
| 47 选择序列 · tape | A $t$ · B $\theta$ | 固定有限次自然数抽样的值，布尔选择仍可变化。 |
| 48 残余项 · residual term | A $e_{i,t}$ · B `residual (p i) t emit_value` | 给定初态和选择序列后产生的 CoreLang 项。恢复所有观察时对序列作存在量化。 |
| 49 完整残余项的类型合成 · whole-term synthesis | A `whole_type (p i) t` | 为整个 $e_{i,t}$ 合成类型，要求全部路径终止。 |
| 50 完成部分 · completing part | A `completing_term e` | 在数值片段内提取能返回的部分。成功时保留原项的全部可达结果。 |
| 51 有界可达性条件 · bounded reachability | A $\mathsf{VC}_n(e,v)$ · B `CoreObservationVC.infer n e v` | 在深度 $n$ 内返回 $v$ 的条件。$\exists n.\,\mathsf{VC}_n(e,v)\iff e\hookrightarrow^{\ast}v$。固定深度只能排除该深度内的见证。 |

[双向规则](../ContextTyping/theories/ProgramInference.v) · [数值范围](../ContextTyping/theories/ContextSynthesis.v) · [可达性条件](../ContextTyping/theories/CoreObservationVC.v)

### 分离条件与检查模式

有公开条件时，$r$ 取一个公开纤维。$X$ 是需要与结果分离的输入列集合。

| 编号与术语候选 | 符号候选 | 含义 |
| --- | --- | --- |
| 52 A 输入投影<br>B 键 · input key | A $a\in r\vert_X$ · B `input_key` | 输入在 $X$ 上实际出现的联合赋值。 |
| 53 投影后的结果关系 · projected result relation | A $F(a,v)$ · B `tm_fiber_result_on` | $\exists\sigma\in r.\ \sigma\vert_X=a\land\sigma\vdash e\Downarrow v$。 |
| 54 有完成执行的键 · completed key | A $C(a)$ · B `completed_key` | $\exists v.\,F(a,v)$。 |
| 55 结果投影 · observed result | A $O(v)$ · B `observed_result` | $\exists a.\,F(a,v)$。 |
| 56 全正确性 · total correctness | A `TotalCorrectness` | 采用原生类型判断，要求每个允许输入上的所有路径终止。分离条件为 $F(a,v)\iff a\in r\vert_X\land O(v)$。 |
| 57 完成执行模式 · completed executions | A `CompletedExecutions` | 分离条件为 $F(a,v)\iff C(a)\land O(v)$，等价于 $F(a,u)\land F(b,v)\Rightarrow F(a,v)$。空关系也满足此条件。 |
| 58 执行公式 · execution formula | A `runs` | 对支持的整数项，用符号公式描述指定输入行与结果的可达关系。 |
| 59 逐输入精确覆盖 · pointwise exact coverage | A $Q_\sigma(v)$ · B `ChoiceRanges.checks` | 对每个固定输入 $\sigma$，证明所有结果满足 $Q_\sigma$，并为每个满足它的结果给出执行见证。 |
| 60 公开输入上的稳定性 · stability | A `ChoiceRanges.stable_on` | 公开投影相同的输入具有相同的结果范围。结合逐输入精确覆盖可推出条件分离。 |
| 61 检查报告 · checking report | A `SecurityChecker.inspect` | 接收模式、上下文、程序项和目标类型，列出合成的中间类型及证据、验证条件和最终判断。 |
| 62 验证通过 · verified | A `Verified` | 已构造指定模式和目标的推导。 |
| 63 反例成立 · refuted | A `Refuted` | 已验证反例。GNI 反例还须证明指定输入投影下缺少所需的匹配结果。 |
| 64 尚未判定 · unknown | A `Unknown` | 搜索未得到推导或经验证的反例。 |

[投影与重组](../ContextAlgebra/theories/ResultSeparation.v) · [分离模式](../Denotation/theories/ResultSeparation.v) · [验证条件](../ContextTyping/theories/QuantifiedVC.v) · [G1 与 G3 的推导](compositional-integer-choices.md) · [检查器入口](../ContextTyping/theories/SecurityChecker.v)

### 高阶契约

| 编号与术语候选 | 符号候选 | 含义 |
| --- | --- | --- |
| 65 公开自然数契约 · public natural numbers | A `PublicNat` | 两侧的自然数必须相等。 |
| 66 秘密自然数契约 · secret natural numbers | A `SecretNat` | 允许任意自然数对。 |
| 67 数据关系契约 · relational data contract | A `EffectData T k` | 由模型中编号 $k$ 的关系解释两侧的值，擦除类型为 $T$。 |
| 68 回调契约 · callback contract | A `EffectArrow A B` | 对满足关系 $A$ 的两侧实参，任取两次完成的调用，结果须满足 $B$。 |
| 69 显式状态传递 · state passing | A $s\mapsto(w,t)$ | 调用接收初态 $s$，返回值 $w$ 及终态 $t$。H8 将第一次回调返回的状态传给第二次调用，契约保持两侧公开投影一致。 |

[关系契约](../ContextTyping/theories/EffectInference.v) · [H8](../ContextTyping/examples/ServiceEffects.v) · [检查器说明](security-checker.md)


#import "doc_template.typ": *
#show: conf
#let rule(a,b) = math.frac(math.display(a), math.display(b))
#set document(title: "Bidirectional Typing for Higher-Order GNI")
#set text(lang: "zh", size: 11.2pt)
#set par(leading:.92em,first-line-indent:0pt,spacing:.84em)
#show heading.where(level:1): set block(below:19pt)
#show heading.where(level:2): set block(below:11pt,above:17pt)
#set enum(indent:2pt)
#let repo = "https://github.com/Sdywolf/UnderLogicAndType"
#let rev = "4fd0600497a6a5a2feeefdea896b56e5d17584d9"
#set page(paper: "a4", margin: (x: 22mm,y: 22mm),
 header: text(9pt,rgb("#656565"))[Bidirectional Typing for Higher-Order GNI #h(1fr) Context Types · CoreLang],
 footer: text(9pt,rgb("#656565"))[#link(repo+"/tree/"+rev)[noninterference · 4fd0600] #h(1fr) #context counter(page).display("1 / 1",both: true)])
#let src(path,n,label) = link(repo+"/blob/"+rev+"/"+path+"#L"+str(n),text(defemphcolor,label))
#let refs(it) = {v(1fr); line(length: 100%,stroke: 0.4pt+silver); set par(first-line-indent: 0pt,leading: .54em); text(8.6pt,rgb("#485060"),it)}





#let num = $O_"nat"$
#let boo = $O_"bool"$
#let wand = math.class("relation", $-#h(-.18em)∗$)
#let sep = $attach(∗,br:\{h\}) \{num\}$
#align(center,text(font:hei-fonts,size:18pt,weight:"bold")[Bidirectional Typing for Higher-Order GNI])
= Bidirectional Typing
一个程序返回自然数，观察者能否据此推断 secret input？simple type $"nat"$ 只限定返回值的种类。要检查 Generalized Noninterference (GNI)，还要指定 secret input，并比较改变它前后的 reachable result sets。仓库用 Context Types 表达这一要求。

== Type synthesis and type checking
设 $Γ$ 为 typing context，$e$ 为 CoreLang term，$T$ 为 context type。按 judgment 的 *input/output modes* 区分两个方向 [1]。$Γ,e$ 始终是输入，$T$ 在 synthesis 中是输出，在 checking 中是输入。
#def(supplement:[Typing judgments])[
  *Type synthesis*　$Γ ⊢ e ⇒ T$。给定 $Γ,e$，求 $T$。

  *Type checking*　$Γ ⊢ e ⇐ T$。给定 $Γ,e,T$，验证 $e$ 具有类型 $T$。
]
在 application $f med x$ 中，类型信息从一个 premise 传到另一个 premise [1]。先合成 $f$ 的类型 $A → B$，再用 $A$ 检查 $x$。若检查通过，$f med x$ 的类型为 $B$。

检查 λ-abstraction $λ x.e$ 时，target 决定 context extension。对 $x:A → B$，在 $Γ,x:A$ 下检查 body 是否具有类型 $B$。对 $x:A wand B$，使用 $Γ ∗ (x:A)$。comma context 允许资源相关，separating context 要求资源能独立组合。

== The GNI target
本文检查第 3 章的higher-order function $"run"$。它依次接收 callback $p$、secret input $h$ 和 public input $l$。令 $O_b$ 表示 base type $b$ 上不限制取值的 Over type，$A$ 表示 callback 的类型。
$ O_b := \{ν:b | ⊤\}, quad A := num → num → boo. $
本例的 *GNI target* 是下列完整的 function type，箭头向右结合。
$ T_"GNI" := (p:A) → (h:num) → (l:num) wand (sep). $
在 completed executions 模式下，要证明的 *checking judgment* 为
$ ∅ ⊢ "run" ⇐ T_"GNI" . $
令 $e$ 为 $"run"$ 的 body。对三个 binder 依次做 opening 后，separating arrow 将 $l$ 与已有 context 分开，得到
$ (p:A\, h:num) ∗ (l:num) ⊢ e ⇐ sep . $
最内层的 $sep$ 要求结果属于 $num$，并与 secret $h$ 满足 Result Separation。第 2 章定义它的 denotation 和 checking rule，第 4–6 章按执行顺序检查 $"run"$，第 7 章证明该规则的 soundness。

== Checking modes
*Total correctness* 还要求每个 admissible input 上的 must-termination。*Completed executions* 只比较已完成的执行，允许某些输入没有结果。

下文用 *direction* 区分 synthesis 与 checking，用 *checking mode* 区分上述两种语义。
#refs[Sources　#src("notes/ni-gni-core-derivations.tex", 34, "ni-gni-core-derivations.tex")　·　#src("notes/security-checker.md", 19, "security-checker.md")　·　#src("ContextTypeLanguage/theories/Syntax.v", 31, "Syntax.v")　·　#src("ContextTyping/theories/CompletedChecking.v", 171, "CompletedChecking.v")]
#pagebreak()
= Type Elaboration as Inference Rules
以下展示 total correctness 的 non-dependent fragment。设 $Γ$ 为 well-formed context，variable lookup 沿 comma context 进行。要求 $A,B$ 在 empty context 下良构。用 named variables 表示 opening，省略值外层的 $"ret"$。
== Synthesis
记 $"FV"(f)$ 为 $f$ 的 free variables 的集合。
$ rule(Γ(x)=A,Γ ⊢ x ⇒ A) quad "Var" $
$ rule(Γ ⊢ f ⇒ A → B quad Γ ⊢ x ⇐ A quad x ∉ "FV"(f),Γ ⊢ f med x ⇒ B) quad "App" $
App 先合成 $f$ 的 arrow type，再用 domain $A$ 检查 $x$。$x ∉ "FV"(f)$ 是此规则的 side condition。对 dependent function type $(y:A) → B$，还需用 capture-avoiding substitution 得到 $B[x\/y]$。
== Checking
$A ≡ B$ 表示 Rocq 的 definitional equality（up~to~α-equivalence）。例如对 $num$ 做 *δ-reduction*，展开定义得 $\{ν:"nat" | ⊤\}$ [2]。本文用 Conv 表示算法的 *mode-switch rule* [1]，以 *convertibility* [2] 为条件，从 synthesis 转入 checking。
$ rule(Γ ⊢ x ⇒ A quad A ≡ B, Γ ⊢ x ⇐ B) quad "Conv" $
$ rule(Γ\, x:A ⊢ e ⇐ B quad ⌊ A ⌋ = S, Γ ⊢ λ (x:S).e ⇐ A → B) quad "Abs" $
$ rule(Γ ⊢ e_1 ⇒ A quad Γ\, x:A ⊢ e_2 ⇐ B, Γ ⊢ "let" x=e_1 "in" e_2 ⇐ B) quad "Let" $
Abs 要求 type erasure $⌊ A ⌋$ 与 parameter 的 simple type annotation $S$ 一致。Abs 和 Let 均要求 fresh variable $x$，特别是 $x ∉ "dom"(Γ)$。Let 先合成 $e_1$ 的类型 $A$，再在 $Γ,x:A$ 下检查 $e_2$。
== Elaboration
设 $Γ=p:A,l:num$，$A=num → (num → boo)$。App 给出 expected type $num$。将第 2.2 节 Conv 中的 $x$ 取为 $l$，两处类型都取 $num$，得到下列算法推导。
$ rule(rule(Γ(p)=A,Γ ⊢ p ⇒ A) med "Var" quad rule(rule(Γ(l)=num,Γ ⊢ l ⇒ num) med "Var" quad num ≡ num,Γ ⊢ l ⇐ num) med "Conv" quad l ∉ "FV"(p), Γ ⊢ p med l ⇒ num → boo) med "App" $
*算法层。* Var 合成 $num$。因 $num ≡ num$，Conv 表示复用同一证明完成 checking。App 的 side condition 由 $l ≠ p$ 得到。

*证明层。* 仓库中的 CT-Var 只适用于 singleton context。先在 $l:num$ 下用 CT-Var，再用 CT-CtxSub 得到整个 $Γ$ 下的变量类型。CT-AppFun 直接使用此证明，无需额外的 Conv 节点。
#refs[Sources　#src("ContextTyping/theories/ProgramInference.v",255,"Checking")　·　#src("ContextTyping/theories/ProgramInference.v",270,"Application")　·　#src("ContextTyping/theories/ContextLookup.v",23,"Variable lookup")　·　#src("ContextTyping/theories/Typing.v",175,"CT-AppFun")]
#pagebreak()
#set par(leading:.78em,spacing:.70em)
== Result Separation · Denotation
固定 completed executions 模式。设 $m$ 是满足 $Γ$ 的非空 well-formed world，其中各 store 的 domain 相同。用 big-step notation [7] $σ ⊢ e ⇓ v$ 表示存在一条求值路径返回 $v$。这体现了 *may-convergence* [3]，并保留具体结果。仓库用 multi-step reduction 定义此关系。引入 fresh result variable $ν$，令
$ R_e(m) := \{ σ[ν ↦ v] ∣ σ ∈ m, quad σ ⊢ e ⇓ v \}. $
记 $r bar.v_X$ 为 relation $r$ 在列集 $X$ 上的 projection。设 $h ∈ "dom"(Γ)$，$e$ 的 simple type 为 $"nat"$。在这些前提下，本例目标的 denotation 为
$ m ⊨ ⟦ sep ⟧(e) quad ⇔ quad & (∀ σ ∈ m. ∀ v. σ ⊢ e ⇓ v ⇒ v ∈ ℕ) \
 & ∧ R_e(m) bar.v_(\{h,ν\}) = R_e(m) bar.v_(\{h\}) × R_e(m) bar.v_(\{ν\}). $
第一行约束返回值。第二行要求 secret 与结果可以任意配对。两侧都从 $R_e(m)$ 取 projection，没有 completed execution 的 key 不参与比较。

*GNI as a hyperproperty.* 单次执行无法决定能否匹配，必须考察整个执行集合 [4]。对每个满足 $Γ$ 的 $m$，将第二行展开，可见与文献 [5, 式 (7)] 相同的 *quantifier alternation*。
$ &∀ σ_1,σ_2 ∈ m. ∀ u,v. quad (σ_1 ⊢ e ⇓ u ∧ σ_2 ⊢ e ⇓ v) \
&quad ⇒ ∃ σ_3 ∈ m. quad σ_3 bar.v_(\{h\}) = σ_1 bar.v_(\{h\}) ∧ σ_3 ⊢ e ⇓ v. $
文献比较 traces。这里匹配第一条执行的 secret 和第二条的返回值，$σ_3$ 可以依赖前两条执行。
== Result Separation · Checking rule
$"covers"(e,R)$ 是由下列规则导出的 auxiliary judgment。对任意固定的 store $σ$，它保证只要 $e$ 有一次执行返回了值，*在同一个 $σ$ 下*，所有可能的返回值就恰好构成 $R ⊆ ℕ$。
$ "covers"(e,R) ⇒ ∀ σ. quad (∃ u. σ ⊢ e ⇓ u) ⇒ \{v ∣ σ ⊢ e ⇓ v\} = R. $
例如 $R=\{0,1\}$。若一次执行返回 $0$，则同一输入下也有执行能返回 $1$，且没有执行能返回 $2$。若该输入下没有任何执行返回，前提不成立。故 coverage 不保证终止。

以下省略 derivation 的高度。Coin 中 $u,v$ 为自然数常量。
$ rule(quad, "covers"("coin" med ("ret" med u) med ("ret" med v), \{u,v\})) quad "Coin" $
$ rule("covers"(e_1,R) quad "covers"(e_2,R), "covers"("if" b "then" e_1 "else" e_2,R)) quad "Match" $
$ rule("covers"(e_2,R), "covers"("let" x=e_1 "in" e_2,R)) quad "Let" $
Coin 是 closed numeric term 的特例。Match 比较的是集合，顺序无关。Let 检查仍在 binder 下的 body，要求同一 $R$ 对任何绑定值都适用。
#def(supplement:[Sep · Completed executions])[
  假定 $Γ$ 和 target 满足 well-formedness 条件，使用以下 derived checking rule。
  $ rule("covers"(e,R) quad ⌊ Γ ⌋ ⊢ e : "nat", Γ ⊢ e ⇐ sep) quad "Sep" $
]
先求 $R$，再核对 erasure。第 7 章证明 *soundness*。由此不能推出 *completeness* [1]，缺少共同的 $R$ 时仍需另找反例。
#refs[Sources　#src("ContextBasicDenotation/theories/TermEval.v",13,"Evaluation")　·　#src("Denotation/theories/ResultSeparation.v",19,"Completed separation")　·　#src("ContextTyping/theories/BranchCoverage.v",10,"Coverage")　·　#src("ContextTyping/theories/BranchCoverage.v",69,"Lemma")　·　#src("ContextTyping/theories/CompletedChecking.v",87,"Checking rule")]
#pagebreak()
#set par(leading:.78em,spacing:.70em)
= A Higher-Order Function
*即使 callback 能读取 secret input，为什么程序仍然满足 GNI？*

$"run"$ 依次接收 callback $p$、secret $h$ 和 public input $l$。采用 *possibilistic security* [6] 的观察方式，只比较可能返回的自然数集合，不观察 branch、耗时或概率。
$ "run" = & λ p. λ h. λ l. \
 & "let" b = ("let" k = p med l "in" k med h) "in" \
 & "if" b "then" "coin" med ("ret" med 0) med ("ret" med 1) \
 & quad "else" "coin" med ("ret" med 1) med ("ret" med 0) $
$"coin"$ 通过 $"boolGen"$ 作 nondeterministic choice。$k med h$ 的结果决定 branch，因此可能出现 *implicit flow* [6]。若不同 branch 的可观察结果集合相同，观察者就无法据此区分 secret。上式省略函数值外的 $"ret"$ 和参数类型。

== Matching executions
#eg[
固定 $p med l med h=(l ≥ h)$ 和 $l=2$。两个输入的 public 部分相同 [6]。要匹配结果 $0$，第一行选左，第二行选右。
#align(center,table(columns:5,align:center,stroke:none,column-gutter:8pt,
 table.hline(stroke:.6pt),
 [Secret $h$],[$p med 2 med h$],[Left],[Right],[Reachable results],
 table.hline(stroke:.3pt),
 [$1$],[$"true"$],[*0*],[1],[$\{0,1\}$],
 [$3$],[$"false"$],[1],[*0*],[$\{0,1\}$],
 table.hline(stroke:.6pt)))
]
== Target type
固定 $p,l$，只改变 $h$。只要两侧都有 completed execution，每个可达结果就要在另一侧有匹配执行。两侧的 choice 可以不同。
$ O_b &:= \{ν:b | ⊤\}, quad A := num → num → boo, \
"run" &: p:A → h:num → l:num wand (sep). $
$O_b$ 是 base type $b$ 上 qualifier 恒为真的 Over type。callback type $A$ 没有要求 $p$ 对不同的 $h$ 返回相同的 Boolean value。

$wand$ 是 separating arrow，将 public argument $l$ 的资源与已有 context 分离。最内层的 $sep$ 要求 Result Separation。第 4 章将对任意满足 $A$ 的 $p$ 检查整个函数。
== Subterms used in the derivation
把外层 let-binding 的 bound expression 记为 $q$，两条 branch 记为 $e_0,e_1$。
$ q &= "let" k = p med l "in" k med h, \
 e_0 &= "coin" med ("ret" med 0) med ("ret" med 1), quad e_1 = "coin" med ("ret" med 1) med ("ret" med 0), \
 e &= "let" b=q "in" ("if" b "then" e_0 "else" e_1). $
#refs[Sources　#src("ContextTyping/examples/FlipBit.v", 9, "FlipBit.v")　·　#src("notes/result-separation-gni.tex", 54, "result-separation-gni.tex")　·　#src("ContextTyping/theories/ObservationTyping.v", 80, "ObservationTyping.v")]
#pagebreak()
#set par(leading:.92em,spacing:.84em)
= Checking a Function against a Target Type
第 3 章的三个 λ-abstractions 没有指定 Result Separation 的 key，因此从给定的 GNI target 开始。
== Step 1 · Check the application certificates
以下固定 completed executions 模式。对 λ-abstraction 的 body 和 target 的 codomain 同时做 opening，用同一个 fresh variable $x$ 代替相应的 bound variable，得到 $e$ 和 $B$。两条 introduction rules 共有的 side conditions 见式后。
$ rule(Γ\, x:A ⊢ e ⇐ B,Γ ⊢ λ x.e ⇐ (x:A → B)) quad (→"I") quad quad rule(Γ ∗ (x:A) ⊢ e ⇐ B,Γ ⊢ λ x.e ⇐ (x:A wand B)) quad (wand "I") $

ordinary arrow 使用 comma context。separating arrow 使用 separating context，要求 argument 的资源能与已有资源独立组合。两种 arrow 的 erasure 相同，checker 必须从 target type 读取这一区别。

两条规则都要求 context 和 target type 良构，函数的 simple type 等于目标的 erasure。对扩展后的 context 允许的任意 world $m$、$σ∈m$ 和结果 $v$，还需要下列 application equivalence，其中 $y$ 是原 binder，$e=e_0[x\/y]$。
$ σ ⊢ (λ y.e_0) med x ⇓ v quad ⇔ quad σ ⊢ e_0[x\/y] ⇓ v. $
== Step 2 · Open the binders in order
从第 3 章的目标开始向后推导。每一层先检查 application certificate，再把 opening 后的 body 和 codomain 传给下一层。下列 $e$ 从 $"let" b$ 开始。
$ ∅ &⊢ λ p.λ h.λ l.e ⇐ p:A → h:num → l:num wand (sep) \
 p:A &⊢ λ h.λ l.e ⇐ h:num → l:num wand (sep) \
 p:A,h:num &⊢ λ l.e ⇐ l:num wand (sep) \
 (p:A,h:num)∗(l:num) &⊢ e ⇐ sep $
前两次使用 $→"I"$，按 comma context 依次引入 $p:A$ 和 $h:num$。第三次用 $wand "I"$，通过 separating context 引入 $l:num$。三次核对的 parameter types 依次为 $⌊A⌋="nat" → "nat" → "bool"$、$"nat"$ 和 $"nat"$。每层的 application equivalence 由 β-reduction 给出。
== Step 3 · Check well-formedness
仓库采用 locally nameless representation [7]，free variables 用名字表示，bound variables 用 de Bruijn indices 表示。在最内层，$l,h,p$ 的 index 分别为 $0,1,2$。因此 key 中的 $h$ 对应 $1$。对 $h$ 做 opening 后，key 引用 free variable $h$，对 $l$ 做 opening 时保持不变。

令 $Γ=(p:A,h:num)∗(l:num)$。$p,h,l$ 互异，两个子 context 的 domain 不相交，$A$ 和 $num$ 都是 closed types。因 $h∈"dom"(Γ)$，$sep$ 也良构。现在进入 Sep 的第一个 premise。
#refs[Sources　#src("ContextTyping/theories/CompletedChecking.v", 333, "CompletedChecking.v")　·　#src("ContextTyping/theories/CompletedChecking.v", 186, "CheckedCompletedFunction")　·　#src("notes/ni-gni-core-derivations.tex", 34, "ni-gni-core-derivations.tex")　·　#src("ContextTyping/theories/CompletedApplication.v", 8, "CompletedApplication.v")　·　#src("ContextTypeLanguage/theories/Syntax.v", 201, "Syntax.v")]
#pagebreak()
= Inferring Branch Coverage
当前目标是 $Γ ⊢ e ⇐ sep$。Sep 的第一个 premise 要求找到一个 $R$ 使 $"covers"(e,R)$ 成立。此处 $R$ 未知，target 只给出了 key 和内部类型。
== Step 4 · Descend through Let and Match
checker 先尝试识别 closed numeric term。由于 $e$ 含有 free variables，coverage inference 转而按 Let 检查 body，再按 Match 检查两条 branch。下式中 $R$ 是待推断的结果集合。从下往上读 derivation tree，即可看到各个 subgoal。
$ rule(rule("covers"(e_0,R) quad "covers"(e_1,R), "covers"("if" b "then" e_0 "else" e_1,R)), "covers"(e,R)) $


Let 的 coverage premise 只涉及 body，所以此处无需分析 $q$ 的返回值。第 6 章的 simple type inference 仍会检查 $q$。

== Step 5 · Compute and compare the two sets
两条 branch 都是 closed numeric expressions。对每条 branch，Coin 收集两种选择可返回的常量。
$ "covers"(e_0,\{0,1\}) quad quad "covers"(e_1,\{1,0\}). $
令 $R_0=\{0,1\}$，$R_1=\{1,0\}$。checker 通过两次 inclusion test 检查集合相等。
$ R_0 = R_1 quad ⇔ quad (R_0 ⊆ R_1) ∧ (R_1 ⊆ R_0). $
两次均成立，取 $R=R_0$。按第 5.1 节的 derivation tree 从上往下读，Match 和 Let 依次返回同一个集合。

至此已得到 $"covers"(e,\{0,1\})$。还需验证 $⌊Γ⌋ ⊢ e : "nat"$，才能使用 Sep。

== What if the ranges differ?
若将 $e_1$ 换成 $"ret" med 1$，则 $R_1=\{1\}$。由于 $0 ∉ R_1$，第一次 inclusion test 就失败。此时 Sep 无法给出 Verified。若也找不到 counterexample，结果为 Unknown。第 7 章用 denotation 检验这一改动。
#refs[Sources　#src("ContextTyping/theories/BranchCoverage.v",84,"Coverage inference")　·　#src("ContextTyping/theories/ContextSynthesis.v",45,"Numeric terms")　·　#src("ContextTyping/theories/CompletedChecking.v",289,"Verification status")]
#pagebreak()
= Checking Erasure and Returning the Verdict
== Step 6 · Infer the type of the let binding
Sep 的第二个 premise 使用 simple types。令 $Δ=⌊Γ⌋$，按第 1 章的 $A$ 展开得到
$ Δ = p:("nat" → "nat" → "bool"), quad h:"nat", quad l:"nat". $
先检查 $q="let" k=p med l "in" k med h$。variable lookup 得到 $p$ 的 arrow type。$l$ 通过 domain 检查后，partial application $p med l$ 的结果仍为函数。令 $Δ'=Δ,k:("nat" → "bool")$。
$ rule(Δ ⊢ p:"nat" → "nat" → "bool" quad Δ ⊢ l:"nat",Δ ⊢ p med l:"nat" → "bool") quad
rule(Δ' ⊢ k:"nat" → "bool" quad Δ' ⊢ h:"nat",Δ' ⊢ k med h:"bool") $
由 simple typing 的 Let 得到 $Δ ⊢ q:"bool"$。因此外层 Let 的 body 在 $Δ_b=Δ,b:"bool"$ 下检查。

== Step 7 · Check the guard and both branches
由 variable lookup 得到 $Δ_b ⊢ b:"bool"$，满足 conditional 对 guard 的要求。每个 $"coin"$ 用 $"boolGen"$ 在两个自然数常量之间选择，因此两条 branch 的 result type 都是 $"nat"$。
$ rule(Δ_b ⊢ b:"bool" quad Δ_b ⊢ e_0:"nat" quad Δ_b ⊢ e_1:"nat",Δ_b ⊢ "if" b "then" e_0 "else" e_1:"nat") $
再用外层 Let 将 $Δ ⊢ q:"bool"$ 和上述结论合并，得到 $Δ ⊢ e:"nat"$。

== Step 8 · Return Verified
将第 5 章的 $R=\{0,1\}$ 与本章的 simple typing 代入 Sep。然后依次返回到 $l,h,p$ 的 binder，使用第 4 章已检查的 application certificates。
#v(9pt)
#align(center)[
#set text(size:10.6pt)
#let treeA = $rule("covers"(e,R) quad ⌊ Γ ⌋ ⊢ e : "nat",Γ ⊢ e ⇐ sep)$
#let treeB = $rule(treeA, p : A\, h:num ⊢ λ l.e ⇐ (l:num wand (sep)))$
#let treeC = $rule(treeB, p : A ⊢ λ h.λ l.e ⇐ (h:num → l:num wand (sep)))$
$rule(treeC, ∅ ⊢ λ p.λ h.λ l.e ⇐ (p:A → h:num → l:num wand (sep)))$
]
最终得到 $∅ ⊢ "run" ⇐ T_"GNI"$。在 completed executions 模式下，整个函数的结论为 *Verified*。
#refs[Sources　#src("CoreLang/theories/ErasedInference.v",8,"Simple type inference")　·　#src("ContextTyping/theories/CompletedChecking.v",333,"Function checking")]
#pagebreak()
#set text(size:10.5pt)
#set par(leading:.78em,spacing:.72em)
= Soundness of Result Separation
#prop(supplement:[Soundness of Sep])[
设 $Γ$ 和 $sep$ 良构。若 $"covers"(e,R)$ 且 $⌊Γ⌋ ⊢ e:"nat"$，则对每个满足 $Γ$ 的 well-formed world $m$，都有 $m ⊨ ⟦sep⟧(e)$。这里采用 completed executions 语义。
]
== Coverage lemma
对任意 store $σ$，若 $"covers"(e,R)$，则
$ σ ⊢ e ⇓ u ⇒ ∀ v. (σ ⊢ e ⇓ v ⇔ v ∈ R). quad "(1)" $
对 $"covers"(e,R)$ 作 *induction on the derivation* [7]。Coin 的选择恰好给出列出的常量。Match 对选中的 branch 用 induction hypothesis，两条 branch 共享 $R$。

Let 情形先对 evaluation derivation 作 *inversion* [7]。由 $σ ⊢ "let" x=q "in" t ⇓ u$ 得到
$ ∃ w. quad σ ⊢ q ⇓ w ∧ σ ⊢ t[w\/x] ⇓ u. $
由仓库的 opening 引理，$"covers"(t,R)$ 在代入 $w$ 后仍成立。固定上述 $w$，归纳假设保证每个 $v ∈ R$ 都能由 body 返回。反之，对任意完成的执行作同样的分解，归纳假设保证结果属于 $R$。

== From coverage to the Cartesian product
固定 $m$。由式 (1) 和 $R ⊆ ℕ$，所有返回值都是自然数。为证明第 2 章的第二个条件，记
$ F(a,v) ⇔ ∃ σ ∈ m. quad σ bar.v_(\{h\}) = a ∧ σ ⊢ e ⇓ v . $
在 *Completed executions* 下，Result Separation 要求 $F$ 等于其两个 projections 的 Cartesian product。
$ ∀ a,v. quad F(a,v) ⇔ (∃ u. F(a,u)) ∧ (∃ b. F(b,v)). $
左侧到右侧由 projection 的定义立刻得到。反向包含等价于以下 exchange property。
$ ∀ a,b,u,v. quad F(a,u) ∧ F(b,v) ⇒ F(a,v). $
设 $σ_1,σ_2$ 分别见证 $F(a,u),F(b,v)$。由式 (1) 先对 $σ_2$ 得 $v ∈ R$，再对 $σ_1$ 得 $σ_1 ⊢ e ⇓ v$。故第 2.4 节中可取 $σ_3=σ_1$。store 相同，执行路径可以不同。
== Scope of the proof
Sep 给出 body 的 judgment。依次使用三层 application certificate 即得 $"run"$ 的 completed judgment。式 (1) 以存在一次返回为前提，不能推出 must-termination。

== A counterexample
若把 $e_1$ 改为 $"ret" med 1$，固定 $p med l med h=(l ≥ h)$ 与 $l=2$。令 $σ_i$ 表示 $h=i$ 时的 store，$e'$ 为改动后的 body。由两条 branch 的结果集合可得
$ \{v ∣ σ_1 ⊢ e' ⇓ v\} = \{0,1\}, quad \{v ∣ σ_3 ⊢ e' ⇓ v\} = \{1\}. $
只取上述两份 store 组成 world。用 $i$ 简写 $σ_i$ 在 $\{h\}$ 上的 projection，则
$ F(3,1) ∧ F(1,0) quad "but" quad ¬ F(3,0). $
在 $h=3$ 时无法匹配 $0$，故 exchange property 失败。这两份 store 和已求出的结果集合构成反例。
#refs[Sources　#src("ContextTyping/theories/BranchCoverage.v",18,"Opening")　·　#src("ContextTyping/theories/CompletedChecking.v",17,"Result Separation")　·　#src("ContextTyping/theories/CompletedChecking.v",186,"Function introduction")　·　#src("ContextTyping/theories/BranchCoverage.v",69,"Coverage soundness")]
#pagebreak()
#set text(size:11pt)
#set par(leading:.83em,spacing:.76em)
#let fiber = $\{l\}.\{sep\}$
= G3 · PublicMinimum
固定 public input $l$ 后，secret $h$ 可以改变计算路径。要验证 GNI，checker 必须说明另一条路径怎样返回同一个值。这里先看一个结果集合随 $l$ 改变的例子。
== Step 1 · Read the target
在 source semantics 中，$l ∈ ℕ$，$h ∈ ℤ$。以下用 $"natGen" med ()$ 表示任取自然数。令 $e_"G3"$ 为下式对应的 CoreLang term。
$ &"if" l < h "then" ("let" t = "natGen" med () "in" "ret" med (l+t)) \
 &"else" ("let" x = "natGen" med () "in" "ret" med max(l,x)). $
仓库用自然数编码整数。下面两个例子的 typing judgments 使用编码后的 $num$，算术和结果集合则按 source values 书写。令 $Γ_3 = l:num, h:num$。
$ Γ_3 ⊢ e_"G3" ⇐ fiber . $
外层 fiber type 固定 $l$，内层 Result Separation 比较 $h$。checker 检查 context 和 target 的 well-formedness、erasure 及变量作用域，再生成以下 verification condition。
== Step 2 · Match an execution in the same fiber
用 $σ_i$ 表示输入 $(l_i,h_i)$。在 completed executions 模式下，以下是本例所用的充分条件。对任意 $σ_1,σ_2,v$，要求
$ l_1=l_2 ∧ (σ_1 ⊢ e_"G3" ⇓ v) quad ⇒ quad (σ_2 ⊢ e_"G3" ⇓ v) . $
令 $l=l_1=l_2$。由第一次执行可知 $v ≥ l$，因为 $l+t ≥ l$ 且 $max(l,x) ≥ l$。接着按第二次执行的 guard 构造 witness。
#align(center,table(columns:3,align:center,stroke:none,column-gutter:14pt,
table.hline(stroke:.6pt),[Guard],[Matching draw],[Result],table.hline(stroke:.3pt),
[$l<h_2$],[$t=v-l ∈ ℕ$],[$l+(v-l)=v$],
[$h_2 ≤ l$],[$x=v ∈ ℕ$],[$max(l,v)=v$],table.hline(stroke:.6pt)))
例如 $l=3$，$h_1=2$ 时选 $x=8$ 返回 $8$。换成 $h_2=7$ 后进入另一条 branch，选 $t=5$ 即可匹配。
== Step 3 · Discharge the target
记 $r^ν_(h,l)$ 为固定 $(h,l)$ 后所有返回值组成的 output capability。返回值的下界与 witness 合起来给出
$ ∀ l ∈ ℕ. ∀ h ∈ ℤ. quad r^ν_(h,l) = \{ [ν ↦ v] ∣ v ∈ ℕ ∧ v ≥ l \}. $
每个 $l$ 对应一个共同的 output capability。$l=3$ 时可返回 $3$，$l=5$ 时却不能，所以第 2.5 节的全局 $R$ 不存在。在第 8.1 节的静态前提下，checker 用下面的规则得到 *Verified*。
$ rule(∀ σ_1 \, σ_2 \, v. quad l_1=l_2 ∧ (σ_1 ⊢ e_"G3" ⇓ v) ⇒ (σ_2 ⊢ e_"G3" ⇓ v),Γ_3 ⊢ e_"G3" ⇐ fiber) $
#refs[Sources　#src("ContextTyping/examples/PublicMinimum.v",12,"G3 target and verdict")　·　#src("ContextTyping/examples/FirstOrderNI.v",38,"G3 exact range")　·　#src("ContextTyping/theories/IntegerChoices.v",339,"Fiber coverage")　·　#src("ContextTyping/theories/IntegerChoices.v",393,"Checking")]
#pagebreak()
= G1 · UnboundedInteger
G1 把 secret 直接加到输出上。要判断观察者能否据此排除某个 $h$，可以先指定想观察的结果 $v$，再检查每个 $h$ 下能否构造出这个结果。
== Step 1 · Read the target
设 $h ∈ ℤ$。用 $y$ 表示一次任取整数的结果。对这一选择，正数、零和负数均可达。令 $e_"G1"$ 表示 G1 的 open term。其 source semantics 为
$ [h ↦ a] ⊢ e_"G1" ⇓ v quad ⇔ quad ∃ y ∈ ℤ. quad a+y=v. $
这里只有一个输入。令 $Γ_1=h:num$，检查目标为
$ Γ_1 ⊢ e_"G1" ⇐ sep . $
本例没有需要固定的 public input。通过与 G3 相同的静态检查后，checker 对任意两个 secret 生成 matching obligation，无需附加 $l_1=l_2$。
== Step 2 · Construct a matching draw
记 $σ_i=[h ↦ h_i]$。展开求值关系，得到下面两个等价的表述。
$ &∀ h_1,h_2,v ∈ ℤ. quad (σ_1 ⊢ e_"G1" ⇓ v) ⇒ (σ_2 ⊢ e_"G1" ⇓ v), \
 &∀ h_1,h_2,v ∈ ℤ. quad (∃ y_1 ∈ ℤ. h_1+y_1=v) ⇒ (∃ y_2 ∈ ℤ. h_2+y_2=v). $
令 $y_2=v-h_2$。由于 $y_2 ∈ ℤ$，该选择合法。代回第二次执行得到
$ h_2+y_2=h_2+(v-h_2)=v. $
#eg[固定 $v=10$。若 $h_1=3$，可以选 $y_1=7$。若 $h_2=15$，就要选 $y_2=−5$。若只允许自然数选择，这个 witness 会失效。]
== Step 3 · Discharge the target
对任意 $h$，每个整数都能由一次执行返回，故所有 secret 共享同一个 output capability。
$ ∀ h ∈ ℤ. quad r^ν_h = \{[ν ↦ v] ∣ v ∈ ℤ\}. $
在第 9.1 节的静态前提下，checker 用下面的规则得到 *Verified*。
$ rule(∀ σ_1 \, σ_2 \, v. quad (σ_1 ⊢ e_"G1" ⇓ v) ⇒ (σ_2 ⊢ e_"G1" ⇓ v),Γ_1 ⊢ e_"G1" ⇐ sep) $
这里的 witness 依赖 $h$，可达结果集合却与 $h$ 无关。第 5 章的规则只识别特定语法形态，无法从含自由变量的加法直接推导这个集合。

*与 G3 对照。* G1 可以匹配任意两个输入。G3 只需在同一 public fiber 内匹配。两个例子都通过构造 matching draw 完成检查，无需枚举所有返回值。仓库记录的 *Total correctness* 结果均为 *Unknown*。这只说明该模式未作出判定。
#refs[Sources　#src("ContextTyping/examples/UnboundedInteger.v",12,"G1 target and verdict")　·　#src("ContextTyping/examples/FirstOrderNI.v",19,"G1 exact range")　·　#src("ContextTyping/theories/IntegerChoices.v",159,"Choice coverage")　·　#src("ContextTyping/theories/IntegerChoices.v",205,"Matching draw")]
#pagebreak()
#set text(size:11.2pt)
#set par(leading:.92em,spacing:1em)
#show link: set text(fill:defemphcolor)
#heading(numbering:none)[References and terminology]
文中方括号指向下列论文。点击标题可查看原文，页码按所链接 PDF 的文件页序计。讲义中的 Sep、Coin、Match 和 Let 按仓库的定义整理，具体文件见各页 Sources。

#v(10pt)
[1] Jana Dunfield and Neel Krishnaswami. #link("https://arxiv.org/pdf/1908.05839")[*Bidirectional Typing*]. PDF pp. 1, 12, 26, 32.

第 1 页以输入和输出区分 typing judgments。第 12 页讨论 expected type 的传递，第 26 页使用 mode-switch rule，第 32 页区分 soundness 和 completeness。

#v(10pt)
[2] Matthieu Sozeau. #link("https://arxiv.org/pdf/2107.07670")[*Touring the MetaCoq Project*]. PDF pp. 5, 11.

第 5 页列出常量的 δ-reduction。第 11 页讨论 convertibility 检查。第 2.2 节只用展开定义这一特例。

#v(10pt)
[3] Alejandro Díaz-Caro, Giulio Manzonetto and Michele Pagani. #link("https://arxiv.org/pdf/1312.4507")[*Call-by-Value Non-determinism in a Linear Logic Type Discipline*]. PDF p. 2.

论文区分 may-convergence 和 must-convergence。本文的求值关系还记录每条完成路径所返回的值。

#v(10pt)
[4] Michael R. Clarkson and Fred B. Schneider. #link("https://www.cs.cornell.edu/fbs/publications/Hyperproperties.pdf")[*Hyperproperties*]. PDF p. 7, Eq. (2.5).

GNI 约束一组 traces，要求对任意两条 trace 存在一条匹配的 trace。

#v(10pt)
[5] Michael R. Clarkson et al. #link("https://arxiv.org/pdf/1401.4492")[*Temporal Logics for Hyperproperties*]. PDF pp. 6, 12.

式 (7) 使用 $∀∀∃$。其中第三条 trace 匹配第一条的 high inputs 和第二条的 low observations。第 2.4 节给出仓库中只观察 secret 与返回值的版本。

#v(10pt)
[6] Andrei Sabelfeld and Andrew C. Myers. #link("https://www.cs.cornell.edu/andru/papers/jsac/sm-jsac03.pdf")[*Language-Based Information-Flow Security*]. PDF pp. 2, 4, 7.

分别讨论 implicit flows、输入在 low values 上的一致性，以及用可能的最终值集合表述 possibilistic security。

#v(10pt)
[7] Arthur Charguéraud. #link("https://www.chargueraud.org/research/2009/ln/main.pdf")[*The Locally Nameless Representation*]. PDF pp. 5–7, 18, 24–26.

论文介绍 variable opening、big-step semantics、induction on the typing derivation 和 inversion。第 7 章把这些证明方法分别用于 coverage 和 evaluation。

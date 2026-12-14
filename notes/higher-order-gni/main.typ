#import "doc_template.typ": *
#show: conf
#set document(title: "高阶函数的 GNI 类型检查")
#set text(lang: "zh", size: 11.2pt)
#let repo = "https://github.com/Sdywolf/UnderLogicAndType"
#let rev = "4fd0600497a6a5a2feeefdea896b56e5d17584d9"
#set page(paper: "a4", margin: (x: 22mm,y: 22mm),
 header: text(9pt,rgb("#656565"))[高阶函数的 GNI 类型检查 #h(1fr) Context Types · CoreLang],
 footer: text(9pt,rgb("#656565"))[#link(repo+"/tree/"+rev)[noninterference · 4fd0600] #h(1fr) #context counter(page).display("1 / 1",both: true)])
#let src(path,n,label) = link(repo+"/blob/"+rev+"/"+path+"#L"+str(n),text(defemphcolor,label))
#let refs(it) = {v(1fr); line(length: 100%,stroke: 0.4pt+silver); set par(first-line-indent: 0pt,leading: .54em); text(8.6pt,rgb("#485060"),it)}
#show raw.where(block:true): it => block(width:100%,fill:quoteblockcolor,inset:9pt)[
 #set par(leading:.62em,first-line-indent:0pt)
 #set text(size:10pt)
 #it
]
#let num = $O_"nat"$
#let boo = $O_"bool"$
#let wand = math.class("relation", $-#h(-.18em)∗$)
#let sep = $attach(∗,br:\{h\}) \{num\}$
#align(center,text(font:hei-fonts,size:20pt,weight:"bold")[高阶函数的 GNI 类型检查])
= 双向类型系统
一个程序返回自然数，观察者能否据此推断秘密输入？简单类型 $"nat"$ 只说明结果的种类。要检查广义非干扰（GNI），还要指定秘密输入，并比较改变秘密前后哪些结果仍然可达。仓库用 Context Types 表达这种要求。

== 谁提供类型？
设 $Γ$ 为上下文，记录变量的类型及其组合方式，$e$ 为 CoreLang 程序，$T$ 为上下文类型。固定检查模式后，两种判断的区别在于 $T$ 是输入还是输出。
#def(supplement:[双向判断])[
  合成（synthesis）$Γ ⊢ e ⇒ T$。给定 $Γ,e$，求 $T$。

  检查（checking）$Γ ⊢ e ⇐ T$。给定 $Γ,e,T$，验证 $e$ 具有 $T$。
]
以普通函数应用 $f x$ 为例。先查出 $f$ 的类型 $A →  B$，于是知道要用 $A$ 检查实参 $x$。检查通过后，应用的类型就是 $B$。这里假定余域不依赖形参。一次应用就把合成和检查两个方向连了起来。

反过来，检查 $λ  x. e$ 时，若目标是 $x:A →  B$，就把 $x:A$ 加入上下文，用 $B$ 检查函数体。若目标是 $x:A wand  B$，则用 $Γ  ∗ (x:A)$ 扩展上下文。逗号允许两部分资源相关，$∗$ 要求它们能独立组合。

== GNI 目标多给了什么信息？
用 $num=\{ ν :"nat" |  ⊤ \}$ 表示不额外限制自然数取值的 Over 类型。下列两个类型擦除后都得到 $"nat"$。
$ num quad quad sep $
右边的结果分离类型还要求返回值与秘密 $h$ 分离。程序上的简单类型标注没有指定 $\{h\}$。所以即使无法为整个函数合成这个类型，调用者仍可给出目标，让检查器尝试构造证明。

== 检查范围由模式决定
`TotalCorrectness` 要求原生类型推导，并要求每个允许输入上的所有执行都终止。

`CompletedExecutions` 只比较已完成的执行。对上面的结果分离目标，只要两个秘密取值各自有完成执行，一侧可达的每个结果就必须能在另一侧匹配。后文的 GNI 推导采用后一种模式。

*方向与模式是两个独立的选择。* 合成和检查决定谁提供类型，模式决定要证明什么性质。例如，给定同一个 GNI 目标，完成执行模式下的证明不能直接用作必然终止的证明。
#refs[双向判断及普通应用见 #src("notes/ni-gni-core-derivations.tex", 34, "ni-gni-core-derivations.tex")。两种模式见 #src("notes/security-checker.md", 19, "security-checker.md")。 类型语法见 #src("ContextTypeLanguage/theories/Syntax.v", 31, "Syntax.v")。各模式的证明构造子见 #src("ContextTyping/theories/CompletedChecking.v", 171, "CompletedChecking.v")。]
#pagebreak()
= 类型推导算法与证明构造
这里的 _type elaboration algorithm_ 描述 Rocq 如何根据一个类型查询补全隐式参数、选择规则并构造证明项。输入程序已经是 CoreLang 项。检查成功后，程序 $e$ 保持不变，得到的是它满足目标类型的证明。

== 普通双向推导怎样递归？
下面用仓库的 $"Synth"$ 和 $"Check"$ 写出 `ProgramInference` 的部分规则。假定上下文良构，普通箭头的定义域和余域闭合，变量实参 $x ∉ "FV"(f)$。在绑定处用新鲜名字打开程序体。任一前提失败时，当前规则不适用。
```
Synth(G, ret x) = lookup(G, x)
Synth(G, app f x):
    A -> B = Synth(G, ret f)
    Check(G, ret x, A)
    return B
Check(G, ret (lambda S. body), A -> B):
    require erase_ty(A) = S
    Check((G, x:A), body[x], B)
Check(G, let a in body, B):
    A = Synth(G, a)
    Check((G, x:A), body[x], B)
```
对变量实参，先合成它的类型，再检查与期望类型是否可转换。各步还会保留推导。例如，`infer_application` 把函数的合成证明与实参的检查证明组合为应用的证明。

== 给定 GNI 目标后怎样构造证明？
对原生上下文，调用 `check_context_type` 时，Rocq 通过类型类解析补全 `SecurityAnswer`。在 `CompletedExecutions` 模式下，本例走以下路径。
+ *分解目标。* 对每个 $λ$，`check_function` 根据目标箭头扩展上下文，打开函数体和余域，递归检查。应用证明还要把原函数的应用与打开后的函数体联系起来。
+ *验证结果分离。* 遇到 $sep$ 时，`check_completed_nat` 核对良构性、擦除后的类型和 `infer_coverage` 给出的结果范围。覆盖定理把范围计算转成可达结果的匹配证明。
+ *组合推导。* 用 `CheckedCompletedNat` 证明函数体，再逐层用 `CheckedCompletedFunction` 证明整个函数。此路径无需先为整个函数合成类型。

`VerifiedWith` 携带证明，`RefutedWith` 携带经验证的反例，两者都未取得时返回 `UnknownBecause` 并给出原因。`verdict` 只读取相应的状态。
#refs[普通推导见 #src("ContextTyping/theories/ProgramInference.v", 209, "ProgramInference.v")。模式选择与函数检查见 #src("ContextTyping/theories/CompletedChecking.v", 333, "CompletedChecking.v")。 合成与检查的返回值见 #src("ContextTyping/theories/SecurityChecker.v", 59, "SecurityChecker.v") 的 `infer_context_type`、`check_context_type`。]
#pagebreak()
= 一个接收回调的高阶函数
*如果回调可以读取秘密，为什么返回值仍能满足广义非干扰？*

考虑一个接收函数参数 $p$ 的程序 $"run"$。调用者先传入 $p$，再传入秘密输入 $h$ 和公开输入 $l$。回调 $p$ 决定执行哪个分支。观察者只看最终返回的自然数，看不到分支、执行时间或非确定性选择。
$ "run" = & λ p. λ h. λ l. \
 & "let" b = ("let" k = p l "in" k h) "in" \
 & "if" b "then" "coin" ("ret" 0) ("ret" 1) \
 & quad "else" "coin" ("ret" 1) ("ret" 0) $
$"coin"$ 沿用仓库中的定义。它通过 $"boolGen"$ 非确定地选择左项或右项，两项都可达。这里讨论可能的返回值，不给选择指定概率。第一次应用 $p l$ 返回函数 $k$，第二次应用 $k h$ 返回布尔值。上式省略了返回函数值时的 $"ret"$ 和形参上的简单类型标注。

== 用两次调用理解结果匹配
#eg[
取 $p l h=(l ≥  h)$，固定 $l=2$。表中每一行给出同一输入在两种选择下的返回值。要在两行中都观察到 $0$，需要选不同的一侧。
#align(center,table(columns:5,align:center,stroke:none,column-gutter:8pt,
 table.hline(stroke:.6pt),
 [秘密 $h$],[$p 2 h$],[选左项],[选右项],[可达返回值],
 table.hline(stroke:.3pt),
 [$1$],[$"true"$],[*0*],[1],[$\{0,1\}$],
 [$3$],[$"false"$],[1],[*0*],[$\{0,1\}$],
 table.hline(stroke:.6pt)))
]
== 检查的目标
固定 $p$ 和 $l$ 后，若两个秘密输入各自至少有一次完成执行，广义非干扰（GNI）要求一侧的每个可达结果都能在另一侧匹配。两侧可以作出不同的非确定性选择。
$ O_b &:= \{ν:b | ⊤\}, quad A := num → num → boo, \
"run" &: p:A → h:num → l:num wand (sep). $
$O_b$ 是基类型 $b$ 上限定词恒为真的 Over 类型。$A$ 仅给出回调的类型，没有要求它对不同的 $h$ 返回同一布尔值。

$wand$ 是分离箭头。它将公开参数 $l$ 的资源与已有上下文分离。最内层的 $sep$ 是结果分离类型，要求返回值与 $h$ 分离。下面检查整个函数，表中的比较函数只用于说明匹配。
#refs[例子改编自 #src("ContextTyping/examples/FlipBit.v", 9, "FlipBit.v") 的 G4，将固定的比较改为参数 $p$。符号沿用 #src("notes/result-separation-gni.tex", 54, "result-separation-gni.tex")。 非确定性选择的定义和求值定理见 #src("ContextTyping/theories/ObservationTyping.v", 80, "ObservationTyping.v") 的 `coin` 与 `coin_spec`。]
#pagebreak()
= 从目标类型进入函数体
第 3 页的三个 $λ$ 没有指定分离对象，因此从给定的 GNI 目标开始。
== 箭头决定如何扩展上下文
以下用具名变量写出 `CompletedExecutions` 模式的函数检查。两条规则都用同一新鲜变量 $x$ 打开程序体和余域。共同的前提写在式后。
$ frac(Γ\, x:A ⊢ e ⇐ B,Γ ⊢ λ x.e ⇐ (x:A → B)) quad quad frac(Γ ∗ (x:A) ⊢ e ⇐ B,Γ ⊢ λ x.e ⇐ (x:A wand B)) $
普通箭头使用逗号上下文。分离箭头使用分离上下文，要求参数资源能与已有资源独立组合。两种箭头擦除后都是普通函数类型，因此必须从目标中读取这一区别。

每一层还要检查上下文和类型良构，并验证函数的简单类型与目标擦除后的类型一致。应用证明 `application_certificate` 保证，在扩展上下文允许的每个世界中，原函数作用于新鲜变量与打开后的函数体有相同的可达结果。
== 逐层打开三个绑定
令 $e$ 表示第 3 页从 $"let" b$ 开始的函数体。读下面的判断时，从第一行向下看目标如何变化，从最后一行向上看证明怎样组合。省略上下文最左端的空项。
$ ∅ &⊢ λ p.λ h.λ l.e ⇐ p:A → h:num → l:num wand (sep) \
 p:A &⊢ λ h.λ l.e ⇐ h:num → l:num wand (sep) \
 p:A,h:num &⊢ λ l.e ⇐ l:num wand (sep) \
 (p:A,h:num)∗(l:num) &⊢ e ⇐ sep $
== 为什么结果里写的是 $h$？
Rocq 用绑定索引表示变量。在 `CTResultSep` 的下标处，最近的绑定 $l$ 是索引 $0$，$h$ 是索引 $1$，$p$ 是索引 $2$。所以目标中写的是 `LVBound 1`。打开 $h$ 后，这个索引变成指向新鲜名字 $h$ 的自由变量。随后打开 $l$，结果分离的下标仍然是 $h$。
#refs[函数检查见 #src("ContextTyping/theories/CompletedChecking.v", 333, "CompletedChecking.v") 的 `check_function` 与 #src("ContextTyping/theories/CompletedChecking.v", 186, "CheckedCompletedFunction")。 双向判断的记号见 #src("notes/ni-gni-core-derivations.tex", 34, "ni-gni-core-derivations.tex")。 上下文和应用证明见 #src("ContextTyping/theories/CompletedApplication.v", 8, "CompletedApplication.v")。余域的打开操作见 #src("ContextTypeLanguage/theories/Syntax.v", 201, "Syntax.v") 的 `cty_open`。]
#pagebreak()
= 应用的类型与分支的结果范围
函数体里有两个问题。$p l$ 返回的值能否应用于 $h$？两个分支能否产生相同的结果？前者涉及函数类型，后者需要比“返回自然数”更精确的信息。

== 一次普通应用的双向推导
先单独取出子项 $p l$，在普通逗号上下文 $Γ =p:A,l: num$ 中演示合成。由变量查找得到 $p$ 的箭头类型，取出定义域 $num$ 检查实参 $l$。由于这里的余域不依赖 $l$，可以直接读出返回类型。
$ frac(Γ ⊢ p ⇒ num → (num → boo) quad quad frac(Γ ⊢ l ⇒ num,Γ ⊢ l ⇐ num), Γ ⊢ p l ⇒ num → boo) $
这里 $p ≠  l$，故 $l ∉ "FV"(p)$，定义域和余域也都在空环境中良构，满足 `infer_application` 的前提。随附文件中的 `partial_application` 用 `TotalCorrectness` 模式单独验证这一步合成。

回到原来的 `CompletedExecutions` 检查。此处使用第 4 页的分离上下文，检查器对程序执行擦除后的简单类型推断。$p l$ 得到 $"nat" → "bool"$，$k h$ 得到 $"bool"$，两条分支都返回 $"nat"$。这一步能排除错误的函数应用，尚未证明 GNI。

== 怎样推断分支的可达结果
`infer_coverage` 先识别两条分支里的封闭数值计算。对 $"coin"$，它合并两个备选项的结果。对由 $b$ 控制的条件式，它要求两条分支给出的范围互相包含。
#align(center,grid(columns:(auto,auto,auto),align:center,gutter:6pt,
 [$"coin" ("ret" 0) ("ret" 1)$],[],[$"coin" ("ret" 1) ("ret" 0)$],
 [$↓$],[],[$↓$],
 [`listed [0;1]`],[$←$ 互相包含 $→$],[`listed [1;0]`],
 [$↘$],[],[$↙$],
 grid.cell(colspan:3)[`Some (listed [0;1])`]))
`included` 逐个检查成员，列表顺序可以不同。这里得到的 $\{0,1\}$ 是结果范围，不能把它当作合成出的 GNI 类型。对外层 $"let"$，覆盖检查使用其后续项的范围。这个结论以当前输入已有一次完成执行为前提。

== 为什么无需展开回调？
一旦有一次执行返回了结果，$p l$ 和 $k h$ 就已经产生了某个 $k$ 和 $b$。保留这段执行，只改变随后 $"coin"$ 的选择，就能得到同一分支中的另一个结果。两条分支的范围相同，因此无需知道 $p$ 的具体实现，也无需证明 $b$ 与秘密无关。
#refs[应用合成见 #src("ContextTyping/theories/ProgramInference.v", 265, "ProgramInference.v")。擦除后的推断见 #src("CoreLang/theories/ErasedInference.v", 8, "ErasedInference.v")。 数值计算见 #src("ContextTyping/theories/ContextSynthesis.v", 45, "ContextSynthesis.v") 的 `outputs`、`included`。分支比较见 #src("ContextTyping/theories/BranchCoverage.v", 84, "BranchCoverage.v")。]
#pagebreak()
= 为什么共同的结果范围能证明 GNI
#set text(size:10.6pt)
== 结果分离的交换性质
取任意满足第 4 页函数体上下文的良构世界 $m$。其中至少有一份存储，且所有存储的变量域相同。$σ  ⊢  e ⇓  v$ 表示 $e$ 在 $σ$ 下有一次返回 $v$ 的完成执行。沿用仓库的 `tm_fiber_result_on`，把秘密输入的投影 $a$ 与结果 $v$ 关联起来。
$ F(a,v) ⇔ ∃ σ ∈ m. quad σ bar.v_(\{h\}) = a ∧ σ ⊢ e ⇓ v . $
在完成执行模式下，结果分离要求 $F$ 等于它的两个投影的笛卡尔积，即
$ ∀ a,v. quad F(a,v) ⇔ (∃ u. F(a,u)) ∧ (∃ b. F(b,v)). $
由仓库的 `completed_separation_mix`，这个条件等价于下面的交换性质。
$ ∀ a,b,u,v. quad F(a,u) ∧ F(b,v) ⇒ F(a,v). $
这里的 $a,b$ 都是存储在 $\{h\}$ 上的投影。没有完成执行的投影不满足前提。这个判断不保证每个输入都能完成执行。

== 构造匹配执行
`infer_coverage_sound` 将上页的计算结果转为覆盖证明。`covers_store_results` 给出下式，其中 $0,1$ 表示对应的 CoreLang 自然数值。
$ σ ⊢ e ⇓ u ⇒ ∀ v. (σ ⊢ e ⇓ v ⇔ v ∈ \{0,1\}). quad "(1)" $
#prop(supplement:[匹配执行],proof:[
+ 由 $τ ⊢ e ⇓ v$，对 $τ$ 用式 (1) 从左向右推，得到 $v ∈ \{0,1\}$。
+ 由 $σ ⊢ e ⇓ u$，对 $σ$ 用式 (1) 从右向左推，得到 $σ ⊢ e ⇓ v$。
])[若 $σ ⊢ e ⇓ u$ 且 $τ ⊢ e ⇓ v$，则 $σ ⊢ e ⇓ v$。]
取 $F(a,u)$ 的见证 $σ$ 和 $F(b,v)$ 的见证 $τ$。由上述命题，$σ$ 也可返回 $v$。它在 $\{h\}$ 上的投影仍是 $a$，故 $F(a,v)$ 成立。复用 $σ$ 还保留了原来的 $p$ 和 $l$。随附文件中的 `matching_execution` 证明了上述命题。
== 从函数体的证明得到函数的证明
`checked_coverage_separates` 还证明每个完成结果都是自然数，从而满足内部类型 $num$。检查器用 `CheckedCompletedNat` 得到函数体的判断，再依次对 $l$、$h$、$p$ 应用 `CheckedCompletedFunction`，得到完整函数类型的证明。
#refs[良构世界见 #src("ContextAlgebra/theories/ResourceCore.v", 22, "ResourceCore.v")。关系定义见 #src("Denotation/theories/TypeEquivTermBase.v", 27, "TypeEquivTermBase.v")。交换性质见 #src("Denotation/theories/ResultSeparation.v", 47, "ResultSeparation.v")。 覆盖定理见 #src("ContextTyping/theories/BranchCoverage.v", 69, "BranchCoverage.v")。构造匹配执行的证明见 #src("ContextTyping/theories/CompletedChecking.v", 17, "CompletedChecking.v") 第 17–28 行。]
#pagebreak()
= 用 Rocq 复现检查
#set text(size:11pt)
下列代码节选自随附的 `HigherOrderGNI.v`。在函数体中，`vbvar 2`、`vbvar 1`、`vbvar 0` 分别表示 $p,h,l$。辅助定义 `run` 的参数 `other` 用来替换闭合的假分支，实际程序的三个参数仍然是 $p,h,l$。
```
Module API := SecurityChecker.SecurityChecker.
Definition num := CTOver TNat qual_top.
Definition pred_ty := CTArrow num (CTArrow num (CTOver TBool qual_top)).
Definition target := CTArrow pred_ty (CTArrow num
  (CTWand num (CTResultSep {[LVBound 1]} num))).

Definition yes := coin (tret (vnat 0)) (tret (vnat 1)).
Definition no  := coin (tret (vnat 1)) (tret (vnat 0)).
Definition body (p h l : value) (other : tm) :=
  if_term (tapp_tm (tapp p l) h) yes other.
Definition run (other : tm) :=
  tret (vlam (erase_ty pred_ty) (tret (vlam TNat (tret (vlam TNat
    (body (vbvar 2) (vbvar 1) (vbvar 0) other)))))).
Definition program := run no.

Example checked :
  API.verdict CompletedExecutions CtxEmpty program target = Verified.
Proof. vm_compute. reflexivity. Qed.
```
== 合成失败，检查仍可成功
对整个 `program`，`infer_context_type` 在 `CompletedExecutions` 下给出 `None`。给定 `target` 后，`check_context_type` 可沿三个箭头检查，`verdict` 取得 *Verified*。随附文件中的 `derivation` 通过 `status_agrees` 和 `check_security_type_sound` 提取实际的 `checked_judgment` 证明。

对原程序改用 `TotalCorrectness`，本次检查得到 `Unknown`。式 (1) 的前提是某个输入已有一次完成执行。该证明本身不保证所有路径都终止。
== 只改动一个分支会怎样？
把假分支改为 $"ret"  1$。仍取 $p l h=(l ≥  h)$ 和 $l=2$。当 $h=1$ 时可以返回 $0$，当 $h=3$ 时只能返回 $1$。因此前者的 $0$ 无法匹配。两行的并集仍是 $\{0,1\}$，只看并集会漏掉这次泄露。
#rm[
此时两条分支的范围不再互相包含，`infer_coverage` 返回 `None`。变体没有提供候选反例，自动检查得到 `Unknown`。上面的反例是手工论证。只有取得经过验证的反例，检查器才会报告 `Refuted`。
]
#refs[复现时先按 #src("notes/security-checker.md", 71, "security-checker.md") 构建仓库，再在根目录运行随附文件开头的编译命令。 公开接口见 #src("ContextTyping/theories/SecurityChecker.v", 88, "SecurityChecker.v")。从判定结果提取证明见 #src("ContextTyping/theories/CompletedChecking.v", 376, "CompletedChecking.v")。]

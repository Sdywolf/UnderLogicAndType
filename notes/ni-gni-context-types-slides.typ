#set document(title: "在 Context Types 中表达 NI 与 GNI")
#let ink = rgb("#19333b")
#let green = rgb("#106d60")
#set page(width: 960pt, height: 540pt, margin: (x: 40pt, y: 32pt), fill: rgb("#fcfbf7"))
#set text(font: ("Noto Sans CJK SC", "New Computer Modern"), size: 24pt, fill: ink, lang: "zh")
#set par(leading: .46em)
#show raw: set text(font: "DejaVu Sans Mono", size: 24pt)
#let head(section, title) = [
  #text(fill: green, weight: "bold", section)
  #block(text(size: 34pt, weight: "bold", title))
  #v(5pt)
]
#let formula(body) = block(width: 100%, fill: rgb("#e8f1ed"), inset: 10pt,
  stroke: (left: 3pt + green), body)
#let program(s) = block(width: 100%, fill: rgb("#eef0ef"), inset: 12pt, raw(s, block: true))
#let den(t) = $⟦#t⟧_Σ e$
#let proj(t,x) = $#t bar.v_#x$
#let output(t) = proj(t, $\{ν\}$)
#let low = $upright("Low")$
#let wand = $−∗$
#let mid = $∣$

#head[NI 一 · 定义][用 dot 按公开输入形成 fiber]
类型层 dot 在每个实际出现的 $X$ 赋值 $η$ 上检查内部类型：
#formula[
  $ #den($X.{τ}$) := X ▷ (#den($τ$)) $
  $ r ⊨ #den($X.{τ}$) ⟺ ∀ η∈#proj($r$,$X$). quad
    op("Fib")(r,X,η) ⊨ η(#den($τ$)) $
]
令 $h$ 为秘密整数，$l$ 为公开整数，$O={ν:upright("int") mid ⊤}$，$low=□ O$。取 $X={l}$，得到函数类型
$ h:O → l:O → {l}.{low} . $
对全定义确定性函数，每个 $l=a$ 的 fiber 内返回值一致，即 $∀ h_1,h_2,a. quad f(h_1,a)=f(h_2,a)$。

#pagebreak()
#head[NI 一 · 例子][Hypra secure 的两个秘密分支]
#program("secure(h, l):\n    o := if h > 0 then 2*l else l\n    if h <= 0: o := o+l\n    return o")
#table(columns: (1fr,1fr,1.3fr,1fr), inset: 5pt, stroke: none,
  table.header([秘密 $h$], [公开值 $l$], [中间值 $o$], [返回值]), table.hline(),
  [1], [3], [6], [6], [−1], [3], [3], [6], [1], [4], [8], [8])
固定 $l=a$，两个分支分别返回 $2a$ 和 $a+a$。公开值不同的 fiber 可以有不同的返回值。

#pagebreak()
#head[NI 二 · 定义与例子][用函数类型保持 Low]
#formula[$ h:O → l:low → low $]
对每个公开值一致的输入 capability，函数都保证返回值一致。

*例子 · Hypra secure*
#program("secure(h, l) =\n  let o = if h > 0 then 2*l else l in\n  if h <= 0 then o+l else o")
输入 $(1,3),(-1,3),(1,4)$ 含有两个公开值。对 $l=3$ 的组应用类型，两次执行都返回 $6$；对 $l=4$ 的组应用类型，得到 $8$。

#pagebreak()
#head[NI 三 · 定义与例子][用依赖公开输入的 refinement 描述结果]
#formula[$ h:O → l:O → {ν:upright("int") mid ν=g(l)} $]
给定可由 qualifier 表达的 $g$，公开输入同为 $a$ 的执行都返回 $g(a)$。在全定义确定性整数函数上，存在这样的数学函数 $g$ 与 NI 等价。

*例子 · 秘密条件与恒等函数*
#program("id(x) = x\nf(h, l) = if h > 0 then l else id(l)")
真分支返回 $l$，假分支返回 $upright("id")(l)=l$。取 $g(l)=l$，两个分支具有相同的结果 refinement $ν=l$。

#pagebreak()
#head[GNI 一 · 定义与例子][用 Over 与 Under 指定逐输入的输出集合]
#formula[
  $ h:O → l:O #wand
    ( {ν:upright("int") mid {h,l}.{ν=0∨ν=1}} \
    quad ⊓ [ν:upright("int") mid {h,l}.{ν=0∨ν=1}] ) $
]
固定 $(h,l)$ 后，Over 限定输出范围为 $\{0,1\}$，Under 要求两个值均可达。

*例子 · RHLE nondet-nonleak2*
#program("flip() = if boolGen(()) then 1 else 0\nrun(h,l) = let b = if l<h then 0 else 1 in\n           if flip()=0 then 1-b else b")
对任意输入，独立选择都能产生 $b$ 与 $1-b$，故改变秘密不会改变完整输出集合。

#pagebreak()
#head[GNI 二 · 定义][在执行关系中分离低侧观察与秘密输入]
设 $R$ 包含全定义程序在乘积输入域上的全部执行 $(h,l,ν)$。低侧观察为 $(l,ν)$，高侧输入为 $h$。在返回类型中使用资源类型
$ ρ = {{l,ν}.{⊤}} ∗ {{h}.{⊤}} . $
#formula[$ R ⊨ ⟦ρ⟧ ⟺ #proj($R$,$\{l,ν,h\}$) =
  #proj($R$,$\{l,ν\}$) × #proj($R$,$\{h\}$) $]
从一次执行取 $(l,ν)$，从另一次取 $h$。乘积等式要求存在具有这组三个取值的执行。

若允许的秘密依赖 $l$，则在每个 $l$-fiber 内检查 $h$ 与 $ν$ 的乘积等式。

#pagebreak()
#head[GNI 二 · 例子][布尔生成器的结果资源分解]
#program("secure(h, l) = genbool(())")
令 $B=\{upright("false"),upright("true")\}$，$U=[ν:upright("bool") mid ⊤]$。函数的语义规格为
#formula[$ upright("secure"): h:U → l:U #wand
  {ν:upright("bool") mid {{l,ν}.{⊤}} ∗ {{h}.{⊤}}} $]
对完整结果资源 $R$，取分离合取两侧的见证：
$ #proj($R$,$\{l,ν\}$) = {[l↦b,ν↦c] mid b,c∈B}, quad
  #proj($R$,$\{h\}$) = {[h↦a] mid a∈B}. $
每个输入 $(a,b)$ 都能返回任意 $c∈B$，因此这两个资源的乘积恰好等于 $R$，返回类型中的分离合取成立。

#pagebreak()
#head[GNI 三 · 定义][结果分离类型与输出 capability 的单例语义]
完整结果资源为 $R_e(r)={σ[ν↦v] mid σ∈r, σ(e)↪^* v}$。
#formula[
  $ r ⊨ #den($∗_X {τ}$) ⟺ r ⊨ #den($τ$) \
    ∧ ∀ η∈#proj($r$,$X$). quad
    #output($op("Fib")(R_e(r),X,η)$) = #output($R_e(r)$) $
]
对闭合全定义函数 $f=λ h.λ l.e$，取 $τ_(upright("GNI"))=h:O_H → l:O_L #wand (∗_({h}) {O_B})$。
固定 $l=b$，全部秘密的输出 capability 构成集合
$cal(C)_b = {#output($R_e({[h↦a,l↦b]})$) mid a∈H}$。
#formula[$ bold(1) ⊨ ⟦τ_(upright("GNI"))⟧_∅ f ⟺ ∀ b∈L. quad ∃ q_b. quad cal(C)_b={q_b} $]

#pagebreak()
#head[GNI 三 · 例子][ForEx p4_gni：为另一个秘密匹配输出]
#program("p4(h) = if h > 0 then\n          (if genbool(()) then 1 else 2)\n        else\n          (if genbool(()) then 2 else 1)")
$ upright("p4"): h:O → ∗_({h}) {O} $
若两个秘密进入同一分支，则第二次执行保留布尔选择；若进入不同分支，则将布尔选择取反。这样总能得到相同的返回值。

#formula[每个秘密的输出 capability 都是 $q=\{[ν↦1],[ν↦2]\}$。收集这些 capability 得到 $\{q\}$：外层只有一个元素，内层有两个可能输出。]

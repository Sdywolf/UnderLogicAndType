#set document(title: "NI / GNI 程序基准：HeapLang 程序与 Hyper Hoare Logic 规格")
#set page(paper: "a4", margin: (x: 19mm, y: 17mm), numbering: "1")
#set text(font: ("Noto Sans CJK SC", "DejaVu Sans"), size: 10pt, lang: "zh")
#set par(leading: .53em)
#show raw: set text(font: ("DejaVu Sans Mono", "Noto Sans CJK SC"), size: 9pt)
#show raw.where(block: true): it => block(width: 100%, inset: 7pt, fill: rgb("#f1f5f5"), it)
#show link: set text(fill: rgb("#146660"))
#let src(url, label) = link(url, label)
#let ml = "https://www.normalesup.org/~simonet/publis/fpottier-simonet-popl02.pdf"
#let tini = "https://iris-project.org/pdfs/2021-popl-tiniris-final.pdf"
#let iris(f) = "https://github.com/logsem/iris-tini/blob/master/theories/examples/" + f + ".v"
#let seloc = "https://iris-project.org/pdfs/2020-seloc-submission.pdf"
#let hhl = "https://pm.inf.ethz.ch/publications/DardinierMueller24.pdf"
#let rhle(f) = "https://github.com/rcdickerson/rhle-benchmarks/blob/0a4e11eb0a0fe8656c91b319895a7ebeb3fa4d38/gni/" + f + ".imp"
#let red = "https://arxiv.org/html/2301.07783"
#let ifspec(f) = "https://github.com/statycc/ifspec/tree/916bdac9f17b25f4edf6c53151589d7ab560f9fb/JavaSourceCode/" + f

= NI / GNI 程序基准
*SeLoC 的 HeapLang 程序与 Hyper Hoare Logic 规格*

== 程序与观察
程序采用 Frumin、Krebbers 与 Birkedal 在 SeLoC §III.A 中使用的 HeapLang 论文记法。H6、H7 就来自该论文。函数是可传递、可捕获环境的值；函数定义可递归，动态分配产生新位置。以下写法中，`r ← e` 写入单元，`!r` 读取单元，`fork {e}` 创建线程。模式绑定、柯里化多参数和顺序执行沿用论文的派生记法。#src(seloc)[SeLoC §II.D、§III.A]

```
let rand () = let r = ref(true) in fork {r ← false}; !r
let rec nat n = if rand () then n else nat (n+1)
let integer () = let n = nat 0 in if rand () then n else 0-n
let rec diverge u = diverge u
```

`rand` 取自 SeLoC：父线程可以在写入之前或之后读取。每次调用使用新单元，所以对任意自然数 n，调度可以让前 n 次读取为假、下一次为真；`nat 0` 的完成结果恰为自然数，`integer ()` 的完成结果恰为整数。这里观察可能结果，不赋予调度概率。列表的 `[]` 和 `x::xs` 分别是和类型的左注入单位值、右注入有序对。并列的 `let` 定义按出现顺序嵌套，公共定义在引用处可用。

令 `Post(e,S)` 收集从 S 中每个输入环境及其堆执行 e、主线程返回时的所有观察记录，保留起始逻辑变量。三元组解释为对每个 S，`P(S) ⇒ Q(Post(e,S))`。中间的函数定义通过词法作用域绑定到条目末尾的调用。单个返回值记为后置断言的输出字段，有序对依列出的字段顺序解包；公开堆投影 `u` 在调用前后分别读取。断言中的 `∀⟨a⟩`、`∃⟨a⟩` 量化当前集合中的记录。这是对 HeapLang 观察记录使用 HHL 断言的解释。#src(hhl)[HHL §3、§4.1]

```
Low(e)     ≔ ∀⟨a⟩ ∀⟨b⟩. e(a) = e(b)
Box(p)     ≔ ∀⟨a⟩. p(a)
NI(I; O)   ≔ { Low(I) } C { Low(O) }
Mix(H,O)   ≔ ∀⟨a⟩ ∀⟨b⟩ ∃⟨c⟩. c(H) = a(H) ∧ O(c) = O(b)
GNI(I,h;O) ≔ { Low(I) ∧ Box(a ↦ a(H) = a(h)) } C { Mix(H,O) }
```

`I` 是公开输入投影，`O` 是公开输出投影，`H` 是记录初始秘密的逻辑变量，执行中保持其值。`Low(())` 恒真。`NI`、`GNI` 的位置由各项程序体 `C` 填入；输入域或额外前提与前置断言合取。反例通过指定满足前置条件的初始集合，并证明其终态集合违反后置条件给出。G1–G7 在规定输入域上均有完成执行，且可观察结果由所列输入决定；此时 GNI 等价于固定公开输入后，不同秘密产生相同的公开输出集合。对于存在发散的回调，`Low(O)` 仅比较完成执行；终止差异在相应条目中单独说明。

#pagebreak()
= 高阶程序
下文用 HeapLang 记法呈现各个基准。回调可访问参数以及闭包捕获的位置。H1–H6、H8、H9 比较顺序回调的完成执行，H7 使用并发客户端。H8 的原始程序及定理位于作者工件的 `lambda_sec` 语言中。这里给出的断言关注每项列出的公开观察。

== H1　iter：回调调用与异常
原程序把列表元素传给回调。用和类型 `ok | error k` 表示正常完成与异常传播，k 是可观察的异常值；回调通过捕获的引用更新状态。iter 返回的两个分量依次绑定观察字段 calls 和 ex。#src(ml)[ML 信息流类型推断，§9]

```
{ ∀⟨a⟩∀⟨b⟩. len(a(xs)) = len(b(xs)) ∧ a(u) = b(u) }
let rec iter f xs =
  match xs with [] → (0,ok) | x::tail →
    match f x with
      ok → let (n,e) = iter f tail in (1+n,e)
    | error k → (1,error k)
in iter F xs
{ ∀⟨a⟩∀⟨b⟩. a(calls) = b(calls) ∧ a(ex) = b(ex) ∧ a(u) = b(u) }
```

回调规格（对每次调用成立）：
```
{ ∀⟨a⟩∀⟨b⟩. a(u) = b(u) } F arg
{ ∀⟨a⟩∀⟨b⟩. a(ex) = b(ex) ∧ a(u) = b(u) }
```

规格为 `NI((len(xs),u); (calls,ex,u))`，其中 `u` 是回调的公开状态投影。回调前提：对任意相关调用，公开状态相同、元素可不同，两边均完成时公开状态和异常观察相同；为按迭代归纳使用此契约，前提须覆盖所有可达调用状态。两条完成的遍历在每轮具有相同的继续条件。原类型允许各异常具有独立安全标签；这里选择异常结果公开。若允许秘密决定是否抛出可见异常，下一次回调是否发生就可能暴露秘密。

== H2　length′：回调捕获计数器
```
{ ∀⟨a⟩∀⟨b⟩. len(a(xs)) = len(b(xs)) }
let length' xs =
  let count = ref(0) in
  iter (λx. count ← !count + 1; ok) xs; !count
in length' xs
{ ∀⟨a⟩∀⟨b⟩. a(o) = b(o) }
```

这里调用 H1 的 `iter`，并传入捕获 `count` 的递增闭包。`ok` 和 `error k` 用和类型的两个注入表示。每处理一个元素，计数增加一次，因此最终结果为 `len(xs)`。#src(ml)[原程序与推断类型，§9]

== H3　addPrivileged：依据公开标志选择 worker
```
{ ∀⟨a⟩∀⟨b⟩. a(report) = b(report) ∧ a(u) = b(u) }
let addPrivileged flag worker r =
  (if flag then r ← !r + !h else ()); worker r
in addPrivileged false sendToFacebook reportRef
{ ∀⟨a⟩∀⟨b⟩. a(u) = b(u) }
```

worker 规格（引用形参指向报告单元）：
```
{ ∀⟨a⟩∀⟨b⟩. a(report) = b(report) ∧ a(u) = b(u) }
sendToFacebook reportRef
{ ∀⟨a⟩∀⟨b⟩. a(u) = b(u) }
```

公开观察 `report` 读取 `!reportRef`，`u` 包含 worker 的公开效果，例如已发送的报告序列。标志为假，worker 收到原报告引用，且其公开内容保持到调用入口。#src(tini)[命题 5.2] · #src(iris("report"))[Coq 证明]

#pagebreak()
== H4　valDep：回调保持依值分类
```
{ ⊤ }
let valDep f =
  let r = ref((true,secret)) in f r;
  let (b,d) = !r in if b then 42 else d
in valDep F
{ ∀⟨a⟩∀⟨c⟩. a(o) = c(o) }
```

`(b,d)` 是引用 r 的内容。定义 `Inv ≔ Low(b) ∧ ∀⟨a⟩∀⟨c⟩. (¬a(b) ∧ ¬c(b)) ⇒ a(d)=c(d)`。回调满足 `{Inv} F r {Inv}`。初始化建立 Inv；标志为真时两边都返回 42，标志为假时载荷相等。#src(tini)[§5.2] · #src(iris("value_dependent"))[回调关系证明]

== H5　memoize：返回共享缓存的闭包
每次调用 memoize 都分配一个私有缓存。map 按请求序列 qs 的次序调用同一个返回闭包，其结果列表就是公开观察 out。#src(tini)[命题 5.4] · #src(iris("compute_with_cache"))[Coq 证明]

```
{ ∀⟨a⟩∀⟨b⟩. a(qs) = b(qs) }
let memoize f init =
  let cache = ref((init,f init)) in λv.
    let (key,saved) = !cache in if v = key then saved else
      let ans = f v in cache ← (v,ans); ans
in let rec map f xs = match xs with [] → [] | x::t →
     let y = f x in let ys = map f t in y::ys
   in map (memoize F 0) qs
{ ∀⟨a⟩∀⟨b⟩. a(out) = b(out) }
```

对固定的函数图 `g`，以下规格记录调用输入及公开状态。大写 `A,U` 是本次调用的新鲜逻辑变量。
```
{ ∀⟨a⟩. a(A) = a(arg) ∧ a(U) = a(u) } F arg
{ ∀⟨a⟩. a(ret) = g(a(A)) ∧ a(u) = a(U) }
```

规格 `NI(qs; out)`，实例化为公开参数和公开结果。取同一个纯函数图 `g`：每次完成的 `F` 调用返回 `g(arg)`，公开副作用与纯调用一致，回调无法访问缓存。循环不变量是 `saved=g(key)`，并且 `out` 已逐项保存请求前缀的函数值。因此命中和未命中都返回 `g(v)`。这里考察有限次顺序调用；论文的语义类型另外量化可与闭包组合的类型正确客户端。

== H6　awk：覆盖私有引用后执行回调
```
{ ⊤ }
let awk v = let x = ref(v) in λf. x ← 1; f (); !x
in (awk v) F
{ (∀⟨a⟩. a(o) = 1) ∧ (∀⟨a⟩∀⟨b⟩. a(o) = b(o)) }
```

令断言字段 x 读取私有单元的内容。回调规格为 `{∀⟨a⟩. a(x)=1} F () {∀⟨a⟩. a(x)=1}`。

规格 `NI((); o)`，秘密为 `v`。私有单元只可通过闭包访问；完成的回调保持“若调用前 `x=1`，则调用后 `x=1`”。这项前提允许经闭包再次调用：同一个实例的每次写入都写入 1。于是每个完成调用都返回 1。对 H7 的固定并发客户端，将子线程的写入也全部取为 1，可得到同一结论。#src(tini)[命题 5.5] · #src(seloc)[SeLoC §II.D]

#pagebreak()
== H7　awk_bad：回调创建线程并再次调用闭包
父线程将一个捕获闭包 a 的回调传给 a。该回调创建子线程，子线程再次调用同一闭包实例；两次调用访问同一引用。#src(seloc)[原程序、客户端和调度，§II.D]

```
{ ∀⟨a⟩. a(H) = a(v) }
let awk_bad v = let x = ref(v) in λf. x ← v; x ← 1; f (); !x
in let a = awk_bad v in a (λu. fork {a (λz. z)})
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(o) = b(o) }
```

上面的安全规格不成立。令 `C_H7` 表示上面的完整命令，下面的泄露规格成立。
```
{ (∀⟨s⟩. s(H) = s(v)) ∧ (∃⟨a⟩. a(v) = 2) ∧ (∃⟨b⟩. b(v) = 0) }
C_H7
{ (∃⟨a⟩. a(H) = 2) ∧ (∃⟨b⟩. b(o) = 0)
  ∧ (∀⟨c⟩. c(H) ≠ 2 ∨ c(o) ≠ 0) }
```

子线程依次写入 v 和 1。父线程在这两次写入之间读取便得到 v；在两次写入前或之后读取便得到 1。因此父线程的输出集合为 `{1,v}`。秘密为 0 时可返回 0，秘密为 2 时无法返回 0。这是对原文客户端的最终返回值 GNI 推导。

== H8　lambda_service：顺序调用两个租户函数
```
{ ∀⟨a⟩∀⟨b⟩. a(u) = b(u) }
let service f g s1 s2 = f s1; g s2
in service F G secret1 secret2
{ ∀⟨a⟩∀⟨b⟩. a(u) = b(u) ∧ a(o) = b(o) }
```

作者的源程序顺序执行两个函数应用。定理 `lambda_typed` 对两个输入类型分别量化，两个回调都返回低布尔值。第一次调用产生的堆成为第二次调用的入口堆，因此两个回调可以通过同一个引用通信。若第一次调用发散，第二次调用无法开始。#src("https://raw.githubusercontent.com/logsem/iris-tini/1f3440dc1a992329635a25b1fd81703cd058c817/theories/examples/lambda_service.v")[作者的程序和类型定理] · #src("https://raw.githubusercontent.com/logsem/iris-tini/1f3440dc1a992329635a25b1fd81703cd058c817/theories/lambda_sec/lang.v")[源语言的顺序求值和引用规则]

此处的 HHL 规格另行选择公开堆投影 u。第一次调用须使两次完成执行的中间公开状态相等，第二次调用须保证最终公开状态和返回布尔值都相等。CoreLang 版本采用显式状态传递，任意源回调的堆行为与目标回调之间的观察保持仍是待证前提。

== H9　leak_funs：秘密选择函数值
```
{ ∀⟨a⟩∀⟨b⟩. a(u) = b(u) }
let select h f g = (if h then f else g) ()
in select high F G
{ ∀⟨a⟩∀⟨b⟩. a(u) = b(u) ∧ a(o) = b(o) }
```

两个回调各自满足 `{∀⟨a⟩. a(U)=a(u)} B () {∀⟨a⟩. a(u)=a(U) ∧ a(ret)=()}`，其中 `B` 分别取 `F` 和 `G`，`U` 是公开状态的入口快照。

两侧可能调用不同函数；上述共同契约仍保证公开状态与返回值一致。源函数类型用高 latent effect 约束写入。取 `F=λu. ()`、`G=diverge` 时，两个分支的终止性不同；后置断言仅比较完成执行。#src(iris("leak_fun"))[程序与语义类型证明]

#pagebreak()
= 非确定性 GNI
== G1　C3：无界整数加法
```
{ ∀⟨a⟩. a(H) = a(h) }
let y = integer () in h + y
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(l) = b(l) }
```
规格 `GNI((),h;l)` 成立。取秘密源状态 `a` 和输出源状态 `b`，从产生 `a` 的初态选择 `y=b(l)−a(H)`，便能得到所需终态 `c`。逻辑快照由该初态继承，输出等于 `b(l)`。#src(hhl)[HHL §2.3，C3]

== G2　C4：给非确定选择增加上界
```
{ ∀⟨a⟩. a(H) = a(h) }
let y = integer () in if y ≤ 9 then h + y else diverge ()
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(l) = b(l) }
```
泄露规格成立，其中 `C_G2` 表示本项命令。
```
{ (∀⟨s⟩. s(H) = s(h)) ∧ (∃⟨a⟩. a(h) = 10) ∧ (∃⟨b⟩. b(h) = 11) }
C_G2
{ (∃⟨a⟩. a(H) = 10) ∧ (∃⟨b⟩. b(l) = 20)
  ∧ (∀⟨c⟩. c(H) ≠ 10 ∨ c(l) ≠ 20) }
```
规格 `GNI((),h;l)` 失败。取秘密分别为 10 和 11 的初始集合。秘密 11 可产生 20，秘密 10 的每个结果均不超过 19。因而后置集合满足 `∃⟨a⟩∃⟨b⟩∀⟨c⟩. c(H)≠a(H) ∨ c(l)≠b(l)`，即 `Mix(H,l)` 的否定。#src(hhl)[HHL §2.3，C4]

== G3　ForEx：在另一分支构造见证
```
{ (∀⟨a⟩∀⟨b⟩. a(l) = b(l)) ∧ (∀⟨a⟩. a(l) ≥ 0 ∧ a(H) = a(h)) }
if h > l then
    let t = nat 0 in l + t
else
    let x = nat 0 in if x ≤ l then l else x
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(o) = b(o) }
```
规格 `GNI(l,h;o)` 加入输入域 `Box(l≥0)` 后成立。固定公开输入 `l`，任一目标 `o≥l` 在第一条分支取 `t=o−l`，在第二条分支取 `x=o` 即可实现。两个分支的每个结果也都满足下界。该输入域有实质作用，例如取 `l=−2` 时第二条分支无法输出 −1。#src("https://finkbeiner.groups.cispa.de/_assets/paper.D8f6mRa8.pdf")[ForEx 图 1]

#pagebreak()
== G4　RHLE：硬币翻转公开位
```
{ (∀⟨a⟩∀⟨b⟩. a(low) = b(low)) ∧ (∀⟨a⟩. a(H) = a(high)) }
let bit = if low < high then 0 else 1 in
if rand () then 1-bit else bit
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(low) = b(low) }
```
规格 `GNI(low,high;low)` 成立。前置的 `low` 是输入，后置的 `low` 是终值。对任一秘密均可选择翻转或保持，输出集合恒为 `{0,1}`。选择命令保留了外部硬币契约中两个选择都可达的保证。#src(rhle("nondet-nonleak2"))[RHLE 正例与外部契约]

== G5　RHLE：硬币控制秘密加法
```
{ (∀⟨a⟩∀⟨b⟩. a(low) = b(low)) ∧ (∀⟨a⟩. a(H) = a(high)) }
if rand () then high + low else low
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(low) = b(low) }
```
泄露规格成立：
```
{ (∀⟨s⟩. s(low) = 0 ∧ s(H) = s(high))
  ∧ (∃⟨a⟩. a(high) = 0) ∧ (∃⟨b⟩. b(high) = 1) }
C_G5
{ (∃⟨a⟩. a(H) = 0) ∧ (∃⟨b⟩. b(low) = 1)
  ∧ (∀⟨c⟩. c(H) ≠ 0 ∨ c(low) ≠ 1) }
```
规格 `GNI(low,high;low)` 失败。固定初始 `low=0`，分别取 `high=0,1`。前者的输出集合为 `{0}`，后者为 `{0,1}`。取秘密 0、目标输出 1，就没有匹配终态。#src(rhle("nondet-leak2"))[RHLE 反例与外部契约]

== G6　p4_gni：逆序的非确定选择
```
{ ∀⟨a⟩. a(H) = a(h) }
if h > 0 then (if rand () then 1 else 2)
else          (if rand () then 2 else 1)
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(o) = b(o) }
```
规格 `GNI((),h;o)` 成立。对任一源秘密分支和任一目标值 1 或 2，目标分支中都存在对应赋值。固定左右选择的语法位置会漏掉跨分支的见证。#src("https://github.com/ravenbeutner/ForEx/blob/ecbcea64d3c25d56995d71ba86defd667d58235e/benchmarks/hypa/p4_gni.txt")[ForEx 实验输入]

== G7　HSL：链表中的前缀和掩码
令 `xs` 为输入链表的元素序列，`out` 为从结果头节点起读出的元素序列。每次在堆中创建新头节点，对应在序列左端添加元素。保留输入顺序、前缀和、每轮独立选择与结果顺序。#src("https://arxiv.org/pdf/2604.12870#page=20")[HSL 图 6，含所有权断言的原证明]

```
{ (∀⟨a⟩∀⟨b⟩. len(a(xs)) = len(b(xs))) ∧ (∀⟨a⟩. a(H) = a(xs)) }
let rec visit p s out =
  match p with None → out | Some r →
    let (v,tail) = !r in let sum = s+v in let k = integer () in
    let node = ref((sum XOR k,out)) in visit tail sum (Some node)
in visit head 0 None
{ ∀⟨a⟩∀⟨b⟩∃⟨c⟩. c(H) = a(H) ∧ c(out) = b(out) }
```

前提是 head 指向良构有限链表；断言字段 xs 与 out 分别从输入头与返回头读取节点值序列。`None/Some` 是和类型记法。取整数按位异或；对希望加入的目标值 t，本轮选择 `k=sum XOR t` 即可。每个节点分配一个新单元，结果长度与输入相同。原 HSL 证明另含节点所有权与堆安全性。

#pagebreak()
= 一阶 NI
== N1　Hypra secure：相关的条件判断
```
{ ∀⟨a⟩∀⟨b⟩. a(l) = b(l) }
let x = if h > 0 then 2*l else l in
let o = if h ≤ 0 then x+l else x in o
{ ∀⟨a⟩∀⟨b⟩. a(o) = b(o) }
```
规格 `NI(l;o)` 成立。两个 let 都是不可变绑定。若 `h > 0`，返回 `x = 2*l`。若 `h ≤ 0`，返回 `x+l = l+l = 2*l`。#src("https://doi.org/10.1145/3689756")[改写自 Hypra 图 2]

== N2　RedSoundRSE：不可达的秘密赋值
```
{ ⊤ }
let rec loop i w x = if i < x then
  let w' = if x ≤ 0 then priv else w in loop (i+2) w' (x+1)
  else (i,w,x)
in loop 0 2 100
{ ∀⟨a⟩∀⟨b⟩. a(i) = b(i) ∧ a(w) = b(w) ∧ a(x) = b(x) }
```
规格 `NI(();(i,w,x))` 成立。循环头满足 `x≥100`，故 `w` 保持为 2；`x−i` 从 100 开始每轮减少 1，终值为 `(200,2,200)`。这些公开变量均在读取前初始化。#src(red)[图 8(b)、表 2]

== N3　RedSoundRSE：三次迭代传播秘密
```
{ ∀⟨a⟩∀⟨b⟩. a(y0) = b(y0) ∧ a(y1) = b(y1) ∧ a(y2) = b(y2) }
let rec loop i a b c = if i < 3 then loop (i+1) b c priv
                       else (i,a,0,0)
in loop 0 y0 y1 y2
{ ∀⟨a⟩∀⟨b⟩. a(i) = b(i) ∧ a(y0) = b(y0) ∧ a(y1) = b(y1)
             ∧ a(y2) = b(y2) }
```
泄露规格成立：
```
{ (∀⟨a⟩∀⟨b⟩. a(y0)=b(y0) ∧ a(y1)=b(y1) ∧ a(y2)=b(y2))
  ∧ (∃⟨a⟩. a(priv)=0) ∧ (∃⟨b⟩. b(priv)=1) }
C_N3
{ ∃⟨a⟩∃⟨b⟩. a(y0)=0 ∧ b(y0)=1 }
```
规格 `NI((y0,y1,y2);(i,y0,y1,y2))` 失败。固定三个初始公开值，将秘密分别取为 0 和 1。三轮后秘密依次到达 `y2,y1,y0`；末尾只清除前两轮写入的位置，终态中的 `y0` 不同。#src(red)[图 8(c)、表 2]

== N4　Webstore：区分同一数组中的两个位置
```
{ ∀⟨a⟩∀⟨b⟩. a(prod) = b(prod) }
let t = array_make 2 0 in
array_set t 0 prod; array_set t 1 cc; array_get t 0
{ ∀⟨a⟩∀⟨b⟩. a(o) = b(o) }
```
采用 SeLoC §II.A 的数组库记法。两个下标均有效，根据 `0≠1`，第二次写入后读取位置 0 的结果仍为 prod。公开观察为一次调用的返回值。#src(ifspec("Webstore"))[IFSpec 源码和预期判定]

#pagebreak()
== N5 与 N6　ReviewerAnonymity：通知的输出顺序
输入 rs 是按添加顺序排列的评审列表。记录用嵌套有序对表示，字段依次是 id、score、content；字符串编码为 UTF-16 码元列表。`pub(r)=(r.score,r.content)`，断言中的 `P(rs)` 表示逐项投影。以下两个函数共享稳定插入排序，返回依次发送的公开记录。#src(ifspec("ReviewerAnonymity-NoLeak"))[N5 原程序] · #src(ifspec("ReviewerAnonymity-Leak"))[N6 原程序]

```
let rec lex xs ys = match xs with [] → true | x::xt →
  match ys with [] → false | y::yt →
    if x = y then lex xt yt else x < y
let publicLE r s = if r.score = s.score then lex r.content s.content
                   else r.score < s.score
let secretLE r s = if r.id = s.id then publicLE r s else r.id < s.id
let rec insert le r xs = match xs with [] → r::[] | s::t →
  if le r s then r::xs else s::(insert le r t)
let rec sort le xs = match xs with [] → [] | r::t →
  insert le r (sort le t)
let rec emit xs = match xs with [] → [] | r::t →
  (r.score,r.content)::(emit t)
let notify le rs = emit (sort le rs)
```

每个通知的固定分隔行和文字前缀都由 `pub(r)` 决定。观察记录保留评分、评论及发送顺序。点记号取相应的有序对分量；列表比较函数 lex 实现字典序的小于等于。

*N5*　相同公开序列决定相同的比较结果。公开键相等的记录也具有相同的可见字段。
```
{ ∀⟨a⟩∀⟨b⟩. P(a(rs)) = P(b(rs)) }
notify publicLE rs
{ ∀⟨a⟩∀⟨b⟩. a(out) = b(out) }
```

*N6*　优先比较秘密标识时，同一规格失败。对于不同的公开记录 A、B，交换其秘密标识就可以颠倒通知顺序。
```
{ ∀⟨a⟩∀⟨b⟩. P(a(rs)) = P(b(rs)) }
notify secretLE rs
{ ∀⟨a⟩∀⟨b⟩. a(out) = b(out) }
```
令 `ids` 按原序投影评审人标识。对任意固定的不同公开记录 `A,B`，下列泄露规格成立。
```
{ (∀⟨s⟩. P(s(rs)) = [A,B])
  ∧ (∃⟨a⟩. ids(a(rs)) = [0,1]) ∧ (∃⟨b⟩. ids(b(rs)) = [1,0]) }
notify secretLE rs
{ ∃⟨a⟩∃⟨b⟩. a(out) = [A,B] ∧ b(out) = [B,A] }
```

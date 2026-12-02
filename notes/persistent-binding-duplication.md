# Persistent 绑定的复制与同一个变量的联合取值

设 $\Gamma=(x:\Box\tau)$ 满足良构条件 $\mathrm{basic\_ctx}(\operatorname{dom}\Sigma,\Gamma)$，并令 $m$ 表示任意满足 $\Gamma$ 的 world。

## 复制绑定

由 $\Gamma * \Gamma$ 与 $\Gamma$ 的 context denotation 等价，可以得到以下推导式。左右两个绑定使用同一个变量 $x$。[Rocq 定理 ctx_bind_persist_star_dup](../Denotation/theories/Context.v#L1795)

$$
\frac{m\models (x:\Box\tau)}
     {m\models (x:\Box\tau)*(x:\Box\tau)}
$$

## 推导变量的取值集合

令 $S=\{x\}\cup FV(\tau)$。由 persistent 绑定的投影引理可得：[Rocq 引理 ctx_bind_persist_singleton_projection](../Denotation/theories/Context.v#L1480)

$$
\frac{m\models (x:\Box\tau)}
     {\exists\sigma.\;m\!\upharpoonright_S=\{\sigma\}}
$$

固定上式中的见证 $\sigma$。记 $\pi_x(m)=\{\rho(x)\mid\rho\in m\}$。由于 $x\in S$，将赋值限制到 $S$ 会保留 $x$ 的值，因此

$$
\begin{aligned}
\pi_x(m)
&=\pi_x(m\!\upharpoonright_S)\\
&=\pi_x(\{\sigma\})\\
&=\{\sigma(x)\}.
\end{aligned}
$$

## 推导同一个变量两次出现时的联合取值

用 $\llbracket(x,x)\rrbracket_m$ 表示在 $m$ 的每个赋值下读取两次 $x$ 所得到的有序对集合。两处出现都使用同一个赋值 $\rho$，因此

$$
\begin{aligned}
\llbracket(x,x)\rrbracket_m
&\overset{\mathrm{def}}{=}\{(\rho(x),\rho(x))\mid\rho\in m\}\\
&=\{(a,a)\mid a\in\pi_x(m)\}\\
&=\{(a,a)\mid a\in\{\sigma(x)\}\}\\
&=\{(\sigma(x),\sigma(x))\}\\
&=\{\sigma(x)\}\times\{\sigma(x)\}\\
&=\pi_x(m)\times\pi_x(m).
\end{aligned}
$$

两处 $x$ 的联合取值集合等于各自取值集合的笛卡尔积，由此得到 unentanglement 的语义推导式：

$$
\frac{m\models (x:\Box\tau)}
     {\llbracket(x,x)\rrbracket_m=\pi_x(m)\times\pi_x(m)}
$$

# 从小字看到一般规则

[导览](README.zh-CN.md) · 交互试算（未收录） · [精确到多项式的下标](polynomial.zh-CN.md) · [自变量移入](lift.zh-CN.md) · [强度所用前提](strength.zh-CN.md)

这里都用 **ZW-Θ** 的计数。相同的字在早先几版里可能有完全不同的含义。$[0]$ 始终删末列，以下公式默认 $n\ge1$。

## 1　短字

记 $W(x)=\omega^x$，$D=V_{(2,1),0}$，$\lambda=D(0)$。函数上的幂次表示复合次数。$\varphi_0=W$，$\varphi_1=\varepsilon$，$\varphi_2=\zeta$。

| 计数 | 值 | 第 $n$ 项的值 |
|---|---|---|
| `1,2` | $\omega$ | $n+1$ |
| `1,3` | $\varepsilon_0$ | $W^{n+1}(0)$ |
| `1,3,2` | $\varepsilon_0\omega$ | $\varepsilon_0(n+1)$ |
| `1,3,4,6` | $\zeta_0$ | $\varepsilon^{n+1}(0)$ |
| `1,3,5` | $\varphi_\omega(0)$ | $\varphi_{n+1}(0)$ |
| `1,3,5,7` | $\varphi_{\omega^\omega}(0)$ | $\varphi_{\omega^{n+2}}(0)$ |
| `1,4` | $F_{1,1}(\omega)$ | $F_{1,1}(n+1)$ |
| `1,5` | $\lambda$ | $F_{1,n}(\omega)$ |
| `1,5,6,7,8,9,10,12` | $D(1)$ | $F_{1,n}(\lambda+1)$ |
| `1,5,6,8` | $V_{(2,1),1}(0)$ | $D^{n+1}(0)$ |
| `1,5,7` | $V_{(2,1),\omega}(0)$ | $V_{(2,1),n}(0)$ |
| `1,6` | $F_{2,1}(\omega)$ | $F_{2,1}(n+1)$ |
| `1,6,8` | $V_{(2,2),0}(0)$ | $F_{2,1}^{n+1}(\omega)$ |
| `1,7` | $V_{(3,1),0}(0)$ | $F_{2,n}(\omega)$ |

例如 `1,3,4,6[1]` 是 `1,3,4,5,7`，值为 $\varepsilon_{\varepsilon_0}$。在 `1,5,6,8` 同一位置取 `[1]`，得到 `1,5,6,7,9`，值为 $D(\lambda)$。这两个基本列从各自函数的第二次迭代起步。另一个例子 `1,6,8[1]` 是 `1,6,7,8`，值为 $F_{2,1}(F_{2,1}(\omega))$。

普通复制也能产生有趣的边界。令 $Q=\varepsilon_0$。`1,3,4,4` 的母式为 $W(W(Q\omega))$，各项为 $W(W(Q(n+2)))$。外层有一份 $Q$，第一项就把它计入系数。详见[外层吸收](context.zh-CN.md)。

## 2　顶端和各个族

设 $S_d=\mathtt{TOP}[d]$，$P_{d,r}=S_{d+1}[r]$，$d,r\ge1$。计数为

$$
 S_d=(1,2d+1),\qquad
 P_{d,r}=(1,2d+2,2d+5,\ldots,2d+2+3(r-1)).
$$

将 $P_{d,r}$ 的末标记记成 $T(p,\omega)$。它的控制字就是普通 `1,2`。由[空环境的取项](lift.zh-CN.md)，

$$
       |P_{d,r}|=F_p(\omega),\qquad |P_{d,r}[n]|=F_p(n+1).
$$

如 `P2.1` 是 `1,6`，第 1 项是 `1,5,7,9`，值 $V_{(2,1),\omega^\omega}(0)$。第 2 项是 `1,5,7,9,11`，值 $V_{(2,1),\omega^{\omega^\omega}}(0)$。第 5 项是 `1,5,7,9,11,13,15,17`，值 $F_{2,1}(6)$。

沿用[原稿的逻辑定位](strength.zh-CN.md)时，$P_{d,r}$ 对应 $\Pi^d_r$ 概括片段的证明论序数，$S_{d+1}$ 对应 $\mathrm{PTO}(Z_{d+1})$，$S_2$ 也就是普通 BMS 极限。上面表中函数等式本身不依赖这些外部定位。这里没有得到普通 TBMS 极限的确切计数。

## 3　$\lambda$ 上面的一串 $\varepsilon$ 数

把下列计数分别叫作 `E1` 和 `Ee`。第二行是完整计数，前 23 列等于第一行。

```text
1,5,6,7,8,9,10,11,10,12,13,14,15,16,17,18,19,20,21,22,23,24,26
1,5,6,7,8,9,10,11,10,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,31,33,34,35,37,39
```

$$
            |\mathtt{E1}|=\varepsilon_{\lambda+1},\qquad
            |\mathtt{Ee}|=\varepsilon_{\lambda+\varepsilon_0}.
$$

**怎样手核。** 用[读回程序](support.py)把每一列还原。记 $J$ 为只放一个 $M$、一组、一行、空环境、控制为 $\omega$ 后接一个值为 $\lambda$ 的单根的栈。该单根标记就是 $(2,1)$ 族、零级、自变量 0。因为 $F_{1,1}(\lambda)=\lambda$，所以

$$
        V_{(1,1),I(J)}(0)=\lambda,\qquad I(J)=\lambda.
$$

第二个等号用 $g_{1,1}(\lambda)\ge\lambda$ 及 $V_{(1,1),\eta}(0)\ge\eta$。从而 $\lambda$ 固定 $V_{(1,1),\eta}$ 的每个 $\eta<\lambda$，当然也固定 $\varepsilon$。以下简写 $V_\eta=V_{(1,1),\eta}$。

| 列号，从 1 起 | 活动标记还原出的值 |
|---|---|
| 1 | 普通根，标记值 0 |
| 2 至 8 | 都是 $\lambda$ |
| 9 | $\varepsilon_0$ |
| 10 至 22 | 都是 $V_{I(J)}(0)=\lambda$ |
| 23 | $\varepsilon_{\lambda+1}$ |
| 24、26、28 | 依次是 $V_{\tau}(\lambda),V_\omega(\lambda),V_1(\lambda)$，都为 $\lambda$。此处 $\tau=\omega^{g_{1,1}(\omega)}<\lambda$ |
| 25、27、29 | 都是 $\varepsilon_{\lambda+1}$ |
| 30 | $\varepsilon_0$ |
| 31 至 33 | 都是 $\varepsilon_\lambda=\lambda$ |
| 34 | $\varepsilon_{\lambda+1}$ |
| 35 | 参数为一个值为 $\lambda$ 的根后接 `1,3`，故为 $\varepsilon_{\lambda+\varepsilon_0}$ |

所有列深度依次是 $0,1,\ldots$。每一个终点处，末标记都严格大于它前面的各个标记。这足以给出全字的值，不需要把重复出现的 $\lambda$ 当作无条件可删的项。尤其是单独删掉第 35 列时，不能再用原来的末标记值。

`E1` 恰是一个需要造下一枚 $\varepsilon$ 数的后继下标点。按[外层公式](context.zh-CN.md)，$|\mathtt{E1}[n]|=W^{22+n}(\lambda\cdot2)$。这里有 22 层来自原字深度，容易从字长读出。相反，`Ee` 的末标记已有极限自变量，整列都只动这一参数。

设 $A$ 是 `Ee` 的前 34 列。精确计数与序位如下。

| 输入 | 接在 $A$ 后面的计数 | 值 |
|---|---|---|
| `Ee` | `39` | $\varepsilon_{\lambda+\varepsilon_0}$ |
| `Ee[1]`，也写 `Ew` | `38,40` | $\varepsilon_{\lambda+\omega}$ |
| `Ee[2]`，也写 `Eww` | `38,40,42` | $\varepsilon_{\lambda+\omega^\omega}$ |
| `Ee[3]` | `38,40,42,44` | $\varepsilon_{\lambda+\omega^{\omega^\omega}}$ |
| `Ee[3][1]`，也写 `Ez` | `38,40,42,43,45` | $\varepsilon_{\lambda+\omega^{\omega^2}}$ |

其中 `Eww` 的唯一正指标极限母式就是 `Ee`。与 `Ez` 的关系则是 `Ez[0]` 再 `[0]`，两次删尾回到 `Eww`。这两种关系不可混用。详见[穷尽母式](inverse.zh-CN.md)。

## 4　用程序复核

在本目录运行。以下命令只需要 Python 3.10 或更新版本。

```text
python -B support.py 3 1 5
python -B veblen.py 1,3,5,7,8,10,12
python -B lift.py 1,2,3,3
python -B parents.py
```

第一条显示 `TOP[3][1][5]` 及它的基本列。第二条用普通 Veblen 项独立求值。第三条从 $\omega^{\omega^2}$ 的标准字算 `Ez`，并逆向读回。最后一条穷尽 `Eww` 的全部正指标极限母式。

# 旧折行矩阵、BTBMS 和 SRD 放到哪里

[总览](README.md) · [第四个整数](growth.md) · [三阶闭包](closure.md) · [分层强度](strength.md)

## 1　短式子的坐标

沿用旧版 [BTBMS 比较](../Fold-BM/BTBMS.md) 和 [SRD 比较](../Fold-BM/SRD.md) 的约定，使用 [BTBM.ts 的默认项](https://github.com/SmileLee-lyx/ne-rewritten/blob/master/src/notations/BM-like/BTBM.ts)和[隐根 SRD](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/SRPD/definition.zh-CN.md)。$G=$ `()(1^(2,1))(1,1)(3^(4,1))(3)`。$G(5)$ 表示**接上一列**，$G[n]$ 表示取基本列，两者区别很大。

| Fold-P 的输入 | 值 | 旧坐标 |
|---|---|---|
| `2` | $U_1$ | 原版 TBMS 极限，BTBMS 的 `()(1^(2,1))` |
| `3[n+2]` | $U_{n+2}$ | $G[n]$，对每个 $n\ge0$ 成立 |
| `3` 或 `4[1]` | $U_\omega$ | 原 Fold-BM 极限，$G$ |
| `4[2]` | $U_{\omega\cdot2}$ | 在 $G$ 和 $G(5)$ 之间 |
| `4[3]` | $U_{\omega^2}$ | 同上 |
| `4[4]` | $U_{\omega^\omega}$ | $G(5)$ |
| `4` | $U_{\varepsilon_0}$ | 已高于 $G(5)$ |
| `5` | $U_{\theta_2}$ | 若用 $\lim\mathrm{BMS}=\theta_2$，即 $U_{\lim\mathrm{BMS}}$ |
| `6` | $\theta_3$ | 三阶算术 |

$U_\alpha$ 在无限下标是 $B_1(\alpha)$。旧版结论 $B_2(0)\le s(1,2,4,8,15,17)<d_5$ 中，$B_2(0)$ 是枚举 $B$ 不动点的函数 $B_1$ 的第一个不动点，$d_j=|\mathrm{SRD.Top}[j]|$，$s$ 取 SRD 计数的值。用 [BMS 与二阶算术的校准](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z/518402)，有 $\theta_2=B(\omega)<B_1(0)$，故
$$
           |5|=B_1(\theta_2)<B_1(B_1(0))\le B_2(0).
$$
结合下一节，得到
$$
 \boxed{|5|<s(1,2,4,8,15,17)<d_5<\lim\mathrm{SRD}<|6|.}
$$
这把原讨论中“行标反复取不动点”的几种读法分开了。一直枚举下一个 $B$ 不动点到二阶算术那么长，仍低于 SRD 的第五项。直接把函数换成不动点枚举函数，反复求导，增长得快得多。旧版给出的 $B_\omega(0)\le d_5$、$\Gamma_B<d_6$ 说明两个自然的对角位置仍未到 SRD 顶端，其中 $\Gamma_B$ 是 $x\mapsto B_x(0)$ 的首个不动点。

## 2　给 SRD 一个独立的三阶上界

这一步无需先认定 SRD 等于 BTBMS 猜测点 $L=$ `()(1^(2,1))(2)`。有限图的搬运用[反射对的原型](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b13ce446d7a25b6e7fe380502cfd370020b020e1/OneY/PairPTO/Reflection.lean)和本地 `srd-oney-pto-20261214/SRDCore.lean` 里的 SRD 标签方式。下面直接在三阶算术中供应所需关系。

在[三阶闭包第 2、3 节](closure.md)的真实良序 $\Omega$ 上另添一个顶点，定义 $E(t,u,v)$，只取 $t\le u<v$。按 $(v,t)$ 先后递归。要求对有限 $X\subset u$ 和 $Y\subset [u,v)$，在固定 $X$ 时能把 $Y$ 严格保序地放到 $u$ 以下且高于 $X$，同时满足下述条件。

- 保持给定的有限多个以 $X\cup Y$ 中的点为坐标的真 $E$ 原子。
- 对给定的 $E(p,a,v)$，其中 $p<t$ 且 $p,a\in X\cup Y$，将 $v$ 换成 $u$，其余坐标按上面的映射移动后仍成立。

这是一条有界递归，首类原子右端较早，第二类原子的根更早。$E$ 对第一坐标向下封闭。与普通行图略有不同，**行号现在直接指定一个图上的点**。

取语言 $<,=,E,P$，其中 $P(p,a)$ 表示 $E(p,a,\Omega)$。如[行图第 2 节](rows.md)取正原子图式闭合真初段，记界为 $\delta$。若 $t\le y<\delta$，则
$$
                E(t,y,\delta)\ \longleftrightarrow\ E(t,y,\Omega).
$$
按 $t$ 归纳。向右时先把以 $\Omega$ 为顶的数据放进 $\delta$，保留 $X,y$ 及相应次序，边界原子用 $P$。其根 $p<t$ 已在 $X$ 内，归纳假设可把顶点换成 $\delta$。再按左边的关系下移。向左时把 $\delta$ 内数据的边界原子由归纳假设换顶到 $\Omega$，在 $y$ 以下所得的见证仍然可用。若 $\delta<\xi$ 均闭合，对 $t\le\delta$ 就有 $E(t,\delta,\xi)$。因为要移动的顶点原子的根都严格小于 $\delta$，可在 $\xi$ 处换成 $P$，由 $\delta$ 闭合性取见证，再换回来。即使 $t=\delta$ 也不需把 $\delta$ 用作自身真初段里的参数。因此取两个闭合点即有 $E(\delta,\delta,\xi)$。

## 3　核对每一次 SRD 复制

首个隐根编号 0，行号也从 0 开始。给图严格递增的标签 $f_0,\ldots,f_x$。若第 $j$ 列第 $s$ 行父为 $p$，要求 $s\le p<j$ 且 $E(f_s,f_p,f_j)$。起点 `[0]` 只要上节的两个点即可。

末列由前 $r$ 行及最后一个父 $c$ 组成。设 $d=x-c$。利用 $E(f_r,f_c,f_x)$，把末列以前的整图搬到 $f_c$ 以前，固定 $c$ 以前的点。前 $r$ 行作为指向 $f_x$ 的边界要求，根号都小于 $r$。得 $g_0,\ldots,g_{x-1}$。现用新标签
$$
             (g_0,\ldots,g_{x-1},f_c,f_{c+1},\ldots,f_x).
$$
它们符合[原程序](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/SRPD/srpd.py)的一轮临时复制。第 $x$ 列的前 $r$ 行由边界要求满足，其余行抄自 $c$，所有使用的根和父均在固定区。其余副本凡坐标不小于 $c$ 均后移 $d$，原标签原样重现。若有第 $c$ 行，在它移到的位置前插入的 $d$ 行使用同一个父，根更小，按第一坐标向下封闭即可。临时末标签仍为 $f_x$。重复任意有限次后才删除末列，此时末标签严格变小。空末列或零项直接删列。

于是 $Z_3$ 中有严格下降的末标签最小值，证明从固定起点的路径树良基。原规则的不同分支按真前缀相容，删列给出可达性，故树秩也是标准域的初段序型。原始递归的有限路径按 Kleene–Brouwer 序排列，仍可在 $Z_3$ 内证明良序，序型至少为 SRD 下降秩且还能添一点。这就给出 $\lim\mathrm{SRD}<\theta_3$。

先前研究 `srd-btbms-20261130/SRD-BELOW-THE-ROOT-STAR.zh-CN.md` 有 $\lim\mathrm{SRD}\le |L|$ 的纸面嵌入。另有 [MathOverflow 上关于 BTBMS 良序的说明](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z/518402)。如果采用其在弱于 $Z_3$ 的理论中对同一默认规则的良序结论，也有 $|L|<|6|$。这里没有独立重证后一项，没有把 $R=|L|$ 当作前提。

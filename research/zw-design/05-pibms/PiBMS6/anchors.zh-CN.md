# 位置、基本列和传统记号

$\rho$ 是严格初段序型。$D(h)$ 是两列、第二列在 $h$ 行都指向首列的单截秩，另置 $D(0)=1$。[单截篇](rank.zh-CN.md) 证明它严格递增、连续，且 $D(h)$ 正是所有列高严格小于 $h$ 的有限嵌套父表的秩上界，$h>0$。上确界不在其中。

## 1　常用位置

令 $\lambda=D(\omega)$，$\mu=\min\{\xi:D(\xi)=\xi\}$。下表是实际计数，含第一列。$D^n$ 表示函数迭代。

| 计数 | 序位 |
| --- | --- |
| `0`，`1`，`1,1` | $0,1,2$ |
| `1,2` | $\omega$ |
| `1,2,2` | $\omega^2$ |
| `1,2,3` | $\varepsilon_0$ |
| `1,2,3,3` | $\varepsilon_1$ |
| `1,2,3,3,4,5` | $\zeta_0$ |
| `1,2,3,3,4,5,6,7` | $\Gamma_0$ |
| `1,2,3,4` | $D(3)$，两行 BMS 的极限 |
| `1,2,…,n+1`，$n\ge2$ | $D(n)$，至多 $n-1$ 行的 BMS 极限 |
| `1,3` | $\lambda=\lim\mathrm{BMS}$ |
| `1,3,1,3` | $\lambda\cdot2$ |
| `1,3,2,2,4` | $\lambda^2$ |
| `1,3,2,2,4,3` | $\lambda^\omega$ |
| `1,3,2,3` | $\varepsilon_{\lambda+1}$ |
| `1,3,2,3,3,4,4,6` | $\varepsilon_{\lambda\cdot2}$ |
| `1,3,4` | $D(\omega+1)$ |
| `1,3,5` | $D(\omega\cdot2)$ |
| `1,3,6` | $D(\lambda)$ |
| `1,3,6,7` | $D(\lambda+1)$ |
| `1,3,6,9` | $D(\lambda\cdot 2)$ |
| `1,3,6,10` | $D(D(\lambda))$ |
| `1,4` | $\mu=\lim\mathrm{TBMS}$，按下文原生版本 |
| `1,4,5` | $D(\mu+1)$ |
| `1,4,7` | $D(\mu\cdot2)$ |
| `1,4,7,10,14` | $D(\mu\cdot\omega)$ |
| `1,4,7,10,15` | $D(\mu\lambda)$ |
| `1,4,7,10,16` | $D(\mu^2)$ |
| `1,4,7,10,17` | $D^2(\mu\omega)$ |
| `1,4,8` | $F_1$，第二个 $D$ 不动点 |
| `1,4,8,13` | $F_2$ |
| `1,5` | $F_\omega$，第 $n\ge1$ 项为 $F_{n-1}$ |
| `1,5,10` | $F_{\omega+1}$ |
| `1,5,11` | [至少](growth.zh-CN.md) $F_{\omega^\omega}$ |
| `1,5,10,15,21` | [两层混合](mixed.zh-CN.md) $D^2(V^2)$ |
| `1,6` | [至少](growth.zh-CN.md) $F_{\omega^{\omega^{\omega^{\omega}}}}$ |
| 外顶端 `TOP` | $\tau=|\Pi^2_1\text{-}\mathrm{CA}_0|_{\rm WO}$，见 [强度篇的依赖](strength.zh-CN.md) |

$\lambda$ 行的乘幂、$\varepsilon$ 与 $\Gamma$ 的换算见 [Veblen 篇](veblen.zh-CN.md)。独立拼接和抬高给出普通和与乘幂。特别地 `1,3,1,3` 可从 `1,3,2` 取 $[1]$。数值矩阵按父链长度读。

## 2　有限行就是原 BMS 的行界

$S_g$ 表示 `1,g+2`。$S_0[n]$ 是 $n+1$ 个空列，所以 $S_0$ 为 $\omega$。$S_1$ 的行树根的所有子树都只宽 1，因此 $S_1[n]$ 在第一列后写出恰为 $1,\ldots,n$ 行的第二列截段，全部指根。实际计数便是 `1,2,…,n+1`。把前面的截段按 [单截篇第 4 节](rank.zh-CN.md) 消去，得到序位 $D(n)$，$n\ge1$。

普通 BMS 的两列高度 $n$ 种子，按整块规则只用有限行。其数值是每格到根的父链长度，后继切行恰按同样的父表更新。有限行对应见 [原矩阵稿第 1、2 节](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/proofs/paper/wbm/matrix.zh-CN.md)，以及 [Hunter 的父链复制分析](https://arxiv.org/abs/2307.04606)。因此这里 $D(n)$ 确实是普通种子值。取上确界得 $\lambda$。

若还要辨认理论名称，采用 [有限行结果](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/tree/main/bms-bounds) 的编号，$D(j+2)=|\Pi^1_j\text{-}\mathrm{CA}_0|$，其中 $j=0$ 取 $\mathrm{ACA}_0$。按 [Goucher 的全 BMS 结果](https://github.com/apgoucher/z2_eq_bm4)，$\lambda=|Z_2|$。两种递归良序口径的转换见 [GWC 原稿第 1 节](../../02-gwc/GWC/序型.zh-CN.md)。本稿新规则的定义和顶端强度归约不需要先知道这两组理论名称。

## 3　为什么 `1,4` 是整个 TBMS

此处只认项目归档的 NER 默认 Transfinite Bashicu matrix，$T_0$ 是一个空列 `()`，$T_{i+1}$ 是 `()(1^T_i)`，外顶端第 $i$ 项为 $T_i$。只比较生成域。不使用其他短基本列变体。

原生行高以低一级的标准式给出。对照所需的是 [递归行端点原稿第 1、2、6 至 8 节](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/srpd-tbms/archive/output/tbms-e0mn-bridge-20260925/RECURSIVE-ENDPOINT-CLOSURE.zh-CN.md)，其有限断点处的数值复制见 [整段接口](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/srpd-tbms/archive/output/tbms-e0mn-bridge-20260925/WHOLE-TBMS-INTERFACE.zh-CN.md) 和 [多项式行界](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/srpd-tbms/archive/output/tbms-e0mn-bridge-20260925/POLYNOMIAL-ROW-BOUND.zh-CN.md)。以下说明哪些地方引用原稿，哪些地方由本篇给出。

* 由低一级已经完成的秩解释，原子给出纯幂，非增原子森林给出序数和。原稿的规范性与父森林论证把标准列解释为分段数值轮廓。累计端点按序数和理解。相同数值的连续段内原子长度非增。父链长度为轮廓数值，升高行号只会删去祖先。该段需要原生算法的证明，单凭低级极限共尾并不足够。
* 在最后一段为单位时，原生复制恰为相同支点上的后继切行。在最后标签为极限原子时，原生操作只将最后标签换为它的一个低级基本列，并拆成原子段。若此前累计为 $a$，最终高度由 $a+\beta$ 变为 $a+\beta[n]$，这在 $a+\beta$ 下共尾。这里不要求它是对累计高度本身直接取第 $n$ 项。
* 由此原生每步都降低单截秩，且逼近到同一个上确界。极限处任取一个单截，更高的原生截段都可覆盖它。后继处使用相同的各份。若原生极限步没有直接删列，去尾表仍被非空截段覆盖。故原生树良基，树秩等于所译父表的单截秩。用原稿关于广义前缀、可达性和森林的结论完成这一层的原生秩解释，再升一级。这样分层证明没有预设整套 TBMS 的序型。
* 所以 $\rho(T_i)=D^i(1)$。$T_1=\omega,\ T_2=\lambda,\ T_3=D(\lambda)$。取上确界，由 $D$ 的严格性和连续性正好是首个不动点 $\mu$。后文若直接以 $T_i$ 参加序数运算，表示它的这个秩。

现在看本版 $S_2$。余量 2 的空记录没有返回。第 $i$ 个孩子 $Y_i$ 用 $i+1$ 层带星两列种子包住空状态。因此第 $i$ 个孩子（从 0 起）宽 $T_{i+1}$。它们严格递增且为纯幂，累计高度就是最后一个。于是

$$
 S_2[n]=\left(1,3,6,10,\ldots,\binom{n+2}{2}\right),\qquad
 \rho(S_2[n])=T_{n+1}\quad(n\ge1),\qquad
 \rho(S_2)=D(\mu)=\mu.
$$

首个普通项 $S_2[0]$ 只是一个空列，值为 1。对整个原生 TBMS 标准域的双向算法和逐项位移见 [TBMS 篇](tbms.zh-CN.md)。


## 4　TBMS 点再取一层

设 $n\ge2$。$S_2[n]$ 的末高在一个宽 $T_n$ 的子树右端，此子树先前的序型为 $T_{n-1}$。由带星两列规则，该子树**内部**第 $k$ 个正端点的相对高度是 $D^{n-1}(k)$。对 $n$ 归纳，$n=1$ 时相对高度就是 $k$，下一层恰好是对它应用 $D$。于是

$$
 \rho(S_2[n][k])=
 \begin{cases}
 D(T_{n-1}) & k=0,\\
 D(T_{n-1}\cdot2)& k=1,\\
 D^n(k)& k\ge2 .
 \end{cases}
$$

第一行即 $T_n$。$k\ge2$ 时，新项已严格高于前一子树的宽且为纯幂，左边的 $T_{n-1}$ 被吸收。这是在第二层只出现一次旧系数的具体例子。$n=1$ 时直接是 $S_1[k]$。

例如 `1,3,6` 的前几项为

| 指标 | 计数 | 序位 |
| --- | --- | --- |
| 0 | `1,3` | $\lambda$ |
| 1 | `1,3,5` | $D(\omega\cdot2)$ |
| 2 | `1,3,5,8` | $D(\varepsilon_0)$ |
| 3 | `1,3,5,8,12` | $D(D(3))$ |
| 4 | `1,3,5,8,12,17` | $D(D(4))$ |
| 5 | `1,3,5,8,12,17,23` | $D(D(5))$ |

再往左一层，`1,3,5` 的首个孩子 `1,3,4` 给出 $D(\omega+1)$。以后用 $\omega+2,\omega+3,\ldots$ 作行高。对任意 $m\ge1$，取 `1,3,6,10,…` 到第 $m+1$ 个数 $\binom{m+2}2$，再添一个比它大 1 的数字，便是 $D(T_m+1)$。可从下一个子树沿零孩子走到最左叶，叶的前驱正是 $T_m$。计数只比上一列多一，因为最后一行再次指向空根。

**再下一层的精确值。** 下面所有 $n\ge2$，$k\ge1$。先取上一式中有旧系数的一项，
$$
 \rho(S_2[n][1][k])=D\!\left(T_{n-1}+D^{n-2}(k)\right).
$$
这是因为 $Y_{n-1}$ 的第 0 个孩子同构于 $Y_{n-2}$，左前缀只有 $T_{n-1}$。例如 $n=5$ 时，$[1]$ 后的正项已经在 $T_4$ 后加上 $D^3(k)$，第 1 项加的就是 $T_3$。

令 $j\ge2$，$B_j[k]$ 表示普通 $j$ 行两列种子在原生 BMS 中的第 $k$ 项的值，即 $\rho(\Delta_{j-1,k})$，不用主记号的编号。则
$$
 \rho(S_2[n][j][k])=
 \begin{cases}
 D(\omega\cdot3)&n=j=2,\ k=1,\\
 D^{n-1}\!\left(D(j-1)\cdot2\right)&k=1,\ (n,j)\ne(2,2),\\
 D^{n-1}(B_j[k])&k\ge2.
 \end{cases}
$$
在 $Y_1$ 内，达到高度 $j$ 后的带星两列表用 $[k]$ 展开，写出 $\Delta_{j-1,k}$。此前的子树贡献 $D(j-1)$。$k=1$ 时正好再加一份相同的宽，$k\ge2$ 时这个较低项被吸收。以后升一层 $Y$，两列处直接把这个内部端点套入 $D$。所得首项已严格高于该层原有的左兄弟，此处没有额外系数。最外部还有从更早的 $Y$ 来的 $T_{n-1}$，仅在 $n=j=2,k=1$ 时再多出一份 $\omega$。对最外层行高再套一次 $D$ 就是上式。

特别地，$j=2$ 时 $B_2[k]=w_{k-1}$，$w_0=\omega$，$w_{r+1}=\omega^{w_r}$。例如
$$
 \rho(\mu[5][2])=D^5(2),\qquad
 \rho(\mu[5][2][5])=D^4(w_4).
$$
这里保留的四层 $D$ 都没有额外的后缀。原生 TBMS 外顶端的第 0 项是 $T_0$，上述主记号中的 $\mu[5]$ 对应它的第 6 项，不能把这两个顶端的指标直接混用。

## 5　更高的精确值

写 $F_\alpha$ 为从 0 开始枚举的 $D$ 不动点。[不动点篇](fixpoints.zh-CN.md) 给出种子、不动点的后继、连续两次取项和两处高乘法的公式，尤其
$$
 \rho((1,5)[n])=F_{n-1},\qquad
 \rho(1,b,2b)=\min\{\xi>\rho(1,b):D(\xi)=\xi\}
$$
其中 $n\ge1,b\ge4$。后一个点的正项恰为 $D(\sigma\cdot2),D^2(\sigma^2),D^3(\sigma^2),\ldots$，$\sigma=\rho(1,b)$。

## 6　各个种子的计数

令 $a_1=0,a_2=1$，$a_g=g-2$ 对 $g\ge3$。则
$$
 c_g(t)=1+gt+a_g\binom t2,\quad
 S_g[n]=(1,c_g(1),\ldots,c_g(n))\qquad(g,n\ge1).
$$
相邻增量恰是 $g+a_g(t-1)$。$g=1$ 是连续整数，$g=2$ 是三角数，$g=3$ 是三角数再加 $t$。$g=0$ 的 $S_0[n]$ 是 $n+1$ 个 1。这些式子来自 [行树篇第 5 节](rows.zh-CN.md) 的 $G$ 公式，父列为空，不需借行。

对 $g,n\ge2$ 继续取 $[k]$，保留到 $c_g(n-1)$。若 $k>0$，第 1 个新数字恰为 $c_g(n)-1$。第 $i+1$ 个新增数字减第 $i$ 个，$i\ge1$，恒为
$$
 \begin{cases}
  \binom{n+i}{n-1}&g=2,\\
  1+(g-2)n+a_{g-1}i&g\ge3 .
 \end{cases}
$$
原因是 $g=2$ 时 $G_{Y_0}=1$，$G_{Y_{n-1}}(0)=n$，每升一级都把前一级从正指标开始累加，得到 $\binom{n+i}{n-1}$。$g>2$ 时，末端是一条余量 $g-1$ 的记录，按生长公式或余量 2 公式一次算出。

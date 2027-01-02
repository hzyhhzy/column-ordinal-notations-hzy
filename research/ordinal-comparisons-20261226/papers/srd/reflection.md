# SRD 的极限与单带严格价格表

这里用 hzyhhzy 的隐根 SRPD 解释题中的 SRD。记 $S=([0])$，$I_m=S[m]$，其严格位置为 $d_m$。因此 $I_m$ 的可见列是 $C_1=[], C_j=[j-1]^{j-1}\ (2\le j\le m)$。记 $R$ 为 $S$ 严格以下的序型。

**纸面定理。** 采用 zball-bz 的 [严格根](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/gap-next/strict-roots.md) 定义 $J_m$，则

$$
 d_m\le J_{m+1},\qquad J_m\le d_{m+3},\qquad
 R=\sup_m J_m\le |W_0|_{\mathrm{WO}}.
$$
这允许直接调用 [JBound.lean](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/JBound.lean) 的逐项上界。反方向的理论下界另见 [compiler.md](compiler.md)。以下两条模拟均为纸面证明，可用 [check.py](check.py) 检查有限实例。

## 1　价格、行号、复制

列和行下标从 0 起。为 SRPD 在物理位置 0 保留隐根。价格表 $M$ 的点为 $0,\ldots,m-1$，对角线 $M(x,x)=x+1$，严格上三角满足 $M(x,y)\le x$。写

$$
 E_i(x,y)\iff x<y,\quad i<M(x,y).
$$
即一条费用为第 $i$ 行的真边。每行满足祖先森林律，对于 $x<y<z$，

$$
 E_i(y,z)\ \Longrightarrow\ (E_i(x,y)\iff E_i(x,z)).
$$
起始表 $K_m$ 在 $x<y$ 时取 $M(x,y)=x$。一次准备任取 $E_p(c,u)$，设 $\delta=u-c$，$F(x)=x+\delta[x\ge c]$，$L(t)=t+\delta[t>c]$。新宽度增加 $\delta$。对于 $x<y$ 更新为

$$
 M'(x,y)=
 \begin{cases}
 M(x,y)& y<u,\\
 M(x,y-\delta)& x<c,\ y\ge u,\\
 \min(p,M(x,u),L(M(c,y-\delta)))& c\le x<u\le y,\\
 L(M(x-\delta,y-\delta))&u\le x.
 \end{cases}
$$
其中 $L(i+1)=F(i)+1$。新表仍满足森林律。可直接按三点在三段中的位置逐项取最小值，亦见 [Price.copy](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneY/PairPTO/Threshold.lean)。严格性由 $p<c$ 和分段公式立即得到。一轮是任意有限次准备（允许 0 次）之后取真前缀。$J_m$ 是从 $K_m$ 开始的轮关系秩。[JState](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/JState.lean) 和 [Relax.step 1](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/Carry/Relax.lean) 中的另一带始终只有对角项，不能发起准备。宽度外的表值不影响今后任何操作。

注意 $J_m$ 要保留接缝的全部正信息，含公式中由 $M(c,y-\delta)$ 间接传出的边。下证也借鉴 [Fold-BM/SRD.md 的有限图模拟](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/zw-design/06-fold/Fold-BM/SRD.md) 中留出末端工作列的方法。此处不给稀疏三元关系和整个阈值表的有限秩预设等号。

## 2　$d_m\le J_{m+1}$

对 $I_m$ 以下采用[官方反射规则](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/definition.zh-CN.md)。固定物理 $x<y$，令 $C(x,y)$ 为从 $y$ 沿各行父链能走到 $x$ 的行数。起始 $C=K_{m+1}$，可达行是初始区间。所有非空列均有长度不超过最小父号，故 $C(x,y)\le x$。

对末列 $u$、末父 $c$、高度 $p+1$ 做一次完整反射，暂留临时末列。其容量变化恰为上式。理由如下。

* $u$ 以前不变。接缝 $u$ 的前 $p$ 行来自旧末列，以后继承 $c$。前 $p$ 行本就经过 $c$，故对于 $x<c$，到 $x$ 的行集合恰与旧 $c$ 相同。对于 $c\le x<u$，仅旧连接的前 $p$ 行可用。
* 在右侧副本内，行 $i<c$ 不变，行 $i\ge c$ 右移 $\delta$ 并用第 $c$ 行填补空档。这给出 $L$。到旧 $c$ 对应的新 $u$ 为止，只用 $i<c$ 的行。跳出副本到 $x<c$ 时，无论直跳还是经新 $u$ 中转，连接与旧列一样。到 $c\le x<u$ 必经新 $u$，两段取交再截到前 $p$ 行。

这些公式也归纳证明可达行仍成初始区间。参见[逐行容量七类公式](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/archive/output/tbms-e0mn-bridge-20260925/FULL-REFLECTION-CAPACITY-INTERFACE.zh-CN.md)。所以一次真实基本列步正是若干准备再截掉一个点，空列或零指标用零次准备。起点以后的可达表有秩，因而基本列下降良基。

为核对秩的口径，基本列都严格按字典序下降，且 $[i]$ 是 $[j]$ 的前缀或与之相等（$i<j$）。两条下降路径第一次分岔于这样的两项时，较长项的后代要么仍含较短项作前缀，要么已先经过较短项，因为一步只改末列或删一列。前一种情形可反复用 $[0]$ 回到较短项，后一种情形以较短项为共同起点继续，路径长度之和严格减少。此归纳证明可比的不同标准项总能从较大项下降到较小项。因此下降秩就是标准字典序的严格位置。得到 $d_m\le J_{m+1}$。

## 3　可用任意内部终点的反模拟

先说明一个原生操作。若物理末列 $z$ 有 $C(x,z)\ge h\ge1$，可把它降低到恰有 $h$ 行且末父是 $x$。一次局部降低用 $[1]$ 后接若干 $[0]$ 恢复原宽。先逐次降低到高度 $h$，再沿第 $h-1$ 行父链降低到该父。每次减小有限字典序，固定宽度只有有限多种列。凡在该行以上恢复的尾先清掉即可。特别地，若只知 $C(x,z)\ge1$，先露出高度 1 的 $x$ 再降一次，末列就等于原列 $C_x$，此前所有列不变。

用物理图模拟宽 $l>0$ 的表，保留

$$
 2\le f_0<\cdots<f_{l-1}<P<Q,\qquad Q\text{ 是末列}.
$$
要求 $f_i,P,Q$ 两两从早到晚的物理容量至少为 2。此外对每个逻辑 $E_p(i,j)$ 要求物理 $C(f_i,f_j)\ge f_p+1$。这里和下文均把 $f_i$ 自身当作第 $i$ 个逻辑根的物理行号。初始 $I_{m+3}$ 取 $f_i=i+2,\ P=m+2,\ Q=m+3$ 即满足。

设给定一轮有 $N>0$ 次准备。先在 $Q$ 露出高度 2 的 $P$，做一次真实 $[N]$ 并裁至第 $N$ 个接缝。得到 $N$ 个工作列 $z_j=P+j(Q-P)$。它们依次在 $P$ 的右边，从 $P$ 沿底行串联，且任意 $f_i$ 均是每个 $z_j$ 的底行祖先。即使 $P,Q$ 不相邻，这些结论仍由完整反射公式逐次成立。$f_i,P$ 之间的原约束不变。

每次取最右的剩余工作列 $z$，以下一步把它用掉。欲实现 $E_p(c,u)$，

1. 由底行暴露使末列等于物理 $f_u$ 的列。继而露出高度 $H=f_p+1$、末父 $f_c$。在这第二次暴露中，第 $0,\ldots,H-2$ 行不变。
2. 做一次真实 $[1]$。物理移距为 $z-f_c$，可以大于逻辑移距。旧逻辑点用各自的物理旧点像，所有 $i\ge c$ 移至 $f_i+z-f_c$。新插入的逻辑区间 $[c,u)$ 用原 $f_c,\ldots,f_{u-1}$。$P$ 及未用的工作列都随旧点移动。工作列没用完时裁至最右的剩余工作列，用完时裁至移动后的 $P$。被 $[1]$ 删掉的临时列只对应刚用完的 $z$。

核对每种边。旧点之间随动的价格仍由 $L(i+1)=F(i)+1$ 保证，插入区内部及此前的边原样保留。若一条新跨缝边要求逻辑行 $q$，必有 $q<p<c$，且 $M(x,u)>q,\ M(c,y_0)>q$，其中 $y_0$ 是目标的旧编号，允许 $y_0=c$。物理行 $f_q$ 未移动，且 $f_q<f_p=H-1$。第二次暴露保留该行，物理接缝恰好接通。对 $y_0=c$ 直接止于接缝即可。同理所有跨缝所需的底两行都保留，因为 $f_p\ge2$，$f_i,P$ 之间原来均有两行。剩余工作列只须保留与 $P$ 的底行连接，此为旧点间的边。由森林律它们也能访问全部新代表。

准备结束，逻辑真截短若非空，至少扔掉一个代表。用原逻辑最后一个代表作新 $P$，旧 $P$ 作新 $Q$，保留所需代表即可。旧 $P$ 已是末列。若 $N=0$，只需从原 $Q$ 裁至原 $P$，此时也有严格下降。截至空表时直接裁到零。故每一轮都用至少一次原生下降实现，归纳得 $J_m\le d_{m+3}$（$m=0$ 平凡）。两侧取上确界即证。

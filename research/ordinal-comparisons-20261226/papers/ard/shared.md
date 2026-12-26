# 03011 的第二个正点可接任意良基附件

记 $K=\mathsf{KP}_\omega+\exists\omega_1$，$X=03011$，$W=()(1:\omega^\omega)(2:\omega^\omega+\omega)$。用方括号记一次原版 iBLP 操作。取
$$
 \begin{aligned}
 D'&=030120000\underbrace{11\cdots1}_{12\ \text{次}}=030120000111111111111,\\
 D''&=030120000\underbrace{11\cdots1}_{11\ \text{次}}2001=030120000111111111112001.
 \end{aligned}
$$
新纸面论证给出
$$
 \boxed{R(03011)<R(D')<R(D'')<\min\{|K|_{\rm WO},\ \rho_{\rm e0MN}(W[24])\}.}
 \tag{1}
$$
这里的上界并未把 $K$ 与 e0MN 彼此排序。用到的游戏、模型与过程完全沿用 [B 的幂](B-powers.md)、[跨过间隙](gaps.md)、[双模型上的解释](B-axis.md)和[较短的起点](e0-short.md)。下文直接给出把其中的 $X$ 提至 $D''$ 所需的增补，不改变获准询问的规则。

## 1　第一条边

沿用 $G$、$r$、$\Lambda$、$\operatorname{Clear}$。所有局部图及要求读入的组合图均假定可达。$S\odot_zY$ 把 $Y$ 的局部 0 置于 $z$，正号点 $j$ 置于 $|S|+j$。若 $z=|S|$ 则简写为 $S*Y$。

**首边引理。** 若 $T\in G$ 且第一行是 $(0,1)/1$，可以把 0 标成段首 $(\Omega,0,A_*,0)$，把 1 标成冷续格 $(\Omega,0,A_*,1)$，其余全部隐藏，所得标记有 $\operatorname{Clear}$。

先给出更一般的形式。取任一有 $\operatorname{Clear}$ 的 $s$，其末可见点 $z$ 冷且为上述段首，物理图为 $S$。在 $S\odot_zT$ 上增加唯一可见点 $l=|S|+1$，把它标为冷续格 $(\Omega,0,A_*,1)$。父点是 $z$，后续行在 $l$ 以下只能引用 $z$，故路、覆盖与定价合法。按[间隙引理](gaps.md)，底图在 $G$。

对全部这样的组合用 [MultiInvariant](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiInvariant.lean)。有切点的询问只分两种。

- $P\le z$ 时先取 $s$ 的应答 $t$。末点仍为 $\phi(z)$ 且冷。按间隙引理的逐行扫描，整段 $T$ 以 $\phi(z)$ 为根、正号点顺次平移接入。新首点正是 $\phi(l)$，后部仍全隐藏。
- $P=l$ 时取供应本身为 $t$。由 [Supply](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelA/Replies.lean) 和 [MultiCall](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiCall.lean)，$t$ 有 $\operatorname{Clear}$、末点 $\phi(z)$ 保持原标记与冷出口。整段 $T$ 从第一行起连续复制。这里根在低侧，正号点都在高侧。每个旧星号的配对点至少为局部 0，追溯严格位于配对点以后，所以访问的全是高侧点，星号保留。逐行扫描时星号读的是更早的正号行，记录均为空。需检查中央的行其中央是正号点，父就是本行切点，平移后仍然如此。局部首行是 $(\phi(z),\phi(l))/1$，无额外补全。故结果仍为同形附件。

两种情形都可用 [MultiReceipt](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiReceipt.lean) 的冷点续接。与只接二点行的 [MultiTwo](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiTwo.lean) 相比，物理全表一直保留到整段 $T$ 结束，变化的唯一物理等式已由上述扫描给出。其余可见点、价格、热链、低侧字段和 $\phi(l)$ 处的末字段与二点行相同，故得到合法应答。由此全类均有 $\operatorname{Clear}$。以 [blank_clear](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiPlatform.lean) 为空前缀即得首边引理。

## 2　共用 0 和 1 的块

对以 $(0,1)/1$ 开头的 $T$，令 $a=|T|+1$，依次取下一点 $p,h,v,u$。在 $T$ 后加四行得到 $Q(T)$，再加第五行得到 $J(T)$：
$$
\begin{array}{c|l}
 a&(0,1,a)/1\\
 p&(0,1,a,p)/2\\
 h&(a,p,h)/1\\
 v&(a,p,h,v)/2\\
 u&(0,1,a,v,u)/3 .
\end{array}
$$
这五行都无星。令 $L=(Y_1,\ldots,Y_m)$ 为 $G$ 中的有序列表。定义
$$
 T_\varnothing=((0,1)/1),\qquad
 T_{L^\frown(Y)}=J(T_L)\odot_{|T_L|+1}Y .
$$
每一块都像 $X$，共用第一条边。每块的附件却挂在该块自身的 $a$，即局部的 2 上。

**列表引理。** 若 $T_L$ 可达，则 $T_L\in G$。

在模型内对 $\nu(L)=\sum_i\omega^{r(Y_i)}$ 作归纳。空表由第一行成立。以下写 $T=T_{L_0}$，$L=L_0^\frown(Y)$。

若 $Y$ 的局部末切点为正，每个后继仅把 $Y$ 改为 $Y[n]$，由 [Link.op_eq](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Scan.lean) 可得。若 $Y$ 非空、局部末切点为 0，末行是 $(0,|Y|)/1$，在组合图中的切点变成 $a$。记 $Y^-=Y[0]$。

- $[0]$ 只把 $Y$ 换成 $Y^-$。
- $[1]$ 在此基础上再添一行 $(0,1,\text{新点})/1$。这是 $T_{L_0^\frown(Y^-,Y^-)}$ 的物理前缀。
- $[n]$，$n\ge2$，将列表末项替为 $n$ 份 $Y^-$。

确实，切点 $a$ 以前固定，从 $a$ 开始复制。每个新 $a$ 的父仍是 1，第二行无需中央补全，第三、四行保持 $p$ 为 $h$ 的父，第五行仍用 1 作 $a$ 的父。各份 $Y^-$ 连根平移，星号和中央记录同第 1 节。工作控制依次成为新 $a$ 到下一新点的二点行。上述所有列表的价均严格下降，特别是 $\omega^{r(Y^-)}n<\omega^{r(Y)}$。对 $[1]$ 用 $[2]$ 的可达性即可。

若 $Y$ 为空，当前操作的控制是 $J(T)$ 最后一行。此时
$$
 J(T)[0]=Q(T),\qquad
 J(T)[1]=Q(T)*((0,1)/1),\qquad
 J(T)[n]=Q(T)^{[n]}\quad(n\ge2), \tag{2}
$$
右端是按 $*$ 拼接的幂。因切点为 1，0 送到 $v$，所有正号点从第一行起平移到下一份。星号与中央补全按第 1 节第二种扫描，控制行复制后成为同形工作控制。$[1]$ 是 $[2]$ 的物理前缀。

为读出所有这些幂，先由 $\nu(L_0)<\nu(L)$ 和物理截短得 $T\in G$。由首边引理，$T$ 有可见 0、1 的冷末对。应用 [MultiSiblings](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiSiblings.lean) 的无叶情形，如 [first_platform](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiPlatform.lean)，接入 $a$ 为第 1 带顶价的红格。该三点行只读 0、1 和下一物理点，1 后至 $a$ 前的隐藏行保留在表内。接着在 $a$ 处作 [MultiStair](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiStair.lean) 的单行阶梯，新增 $p$ 为同价蓝格。所需的 [Stair](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelStair/Sealed.lean) 有初边 $0\to1$、唯一中央边 $1\to a$，长参数 $m=0$，而 $a$ 是原标记的冷续段末点。末点 $a$ 的号正是 $|T|+1$，不要求等于 2。

于是 [B 的幂第 6 节](B-powers.md) 对 $a,p$ 适用。用自然数归纳，对已有的 $Q(T)^{[j]}\in G$ 取单项列表 $(Q(T)^{[j]})$，其价小于 $\Lambda$。在 $h$ 后接 $v$ 及这份附件，得到 $Q(T)^{[j+1]}\in G$。所有非空次幂均由 (2) 可达，零次幂为空。故 $J(T)$ 的全部后继在 $G$，完成列表引理。

## 3　实际地址与界

$L$ 只有一项时得 $X\odot_2Y\in G$，条件是 $Y\in G$ 且组合图可达。原版 [op](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/030/lean/IBLP030.lean#L150-L160) 计算出 $D'$ 为 $X$ 加一行 $(0,1,2,7)/2$，无星。$D'[0]=X$。令 $Z_1=X$，$Z_{j+1}=X\odot_2Z_j$。则
$$
 D'[n]=Z_n\quad(n\ge2),
 \qquad D'[1]=X\ \text{后加}\ (2,7)/1.
$$
这里切点为 1，局部 0 的像是 2，每一份的局部 2 接入下一份的根。复制仍由第 1 节第二种扫描得到，$D'[1]$ 是 $Z_2$ 的物理前缀。按 $j$ 归纳得到所有 $Z_j\in G$，故 $D'\in G$。

两次列表归纳用同一个 $\Lambda$ 和同一张 $\Gamma$。第 2 节对 $\nu$ 的归纳在外，调用已证的 [B 的幂第 6 节](B-powers.md)，不对 $\Gamma$ 再套一层递归。首边的应答、首尾拼接和第 3 节均只用已有的标记和数归纳。由此在 $K^L$ 加真算术、以及 [B-axis](B-axis.md) 的两种辅助模型中都得 $D'\in G$。把下降历史树的初始图改为 $D'$，在 $K^L$ 侧用 [B 的幂第 7 节](B-powers.md) 的真算术守卫，在 e0MN 侧用 [e0-short 第 4 节](e0-short.md) 的末尾加新最大元。两边定价、查询次数和计费公式的形式都不变，先给出 $R(D')$ 的上界。

## 4　再加一层附件

在第 2 节的每个块内再取任意有限列表 $F=(L_1,\ldots,L_k)$，各 $L_i\in G$。在 $J(T)$ 后、最终的 $a$ 附件 $Y$ 以前，逐项加入
$$
 (0,1,a,s_i)/2\quad\text{后接以 }s_i\text{ 为根的 }L_i .
$$
每个 $s_i$ 都取当前的下一点。这里可以有 $k=0$。记这一整个块为 $C(T,F,Y)$，下一块从此构造新的 $a$，仍然共用 0 和 1。

**二层列表引理。** 只要组合图可达，从单条首边按此方式接任意有限多个块，所得仍在 $G$。

给块分配二元价 $(\nu(F),r(Y))$，按第一项优先的字典序。以左乘和右加的通常序数运算
$$
 d(F,Y)=\Lambda\cdot\nu(F)+r(Y)
$$
表示此价，因为 $r(Y)\le\omega^{r(Y)}<\Lambda$。对整张图依次求和 $\sum \omega^{d(F,Y)}$ 作归纳。所有序数在可数头部 $M$ 内，列表中 $L_i$ 与 $Y$ 的可达性和良基性作为假设。记当前最后一块开始前的图为 $T$。

- 若末块 $Y$ 非空，正切点严格降低 $r(Y)$，根切点则复制末块，可能有任意多份，均将 $Y$ 换成 $Y^-$。$[1]$ 是 $[2]$ 的物理前缀。每个 $s_i$ 的中央点仍是 $a$，且 $a$ 的父仍为 1。各 $L_i$ 连根平移，故验证同第 2 节。
- 若 $Y$ 为空且末项 $L_k$ 非空，正切点和根切点的处理改在 $s_k$ 上进行。根切点复制的是第 $k$ 项连同 $L_k^-$，不复制以前的 $s_i$。此时 $a$ 固定，$[1]$ 只裁到下一 $s$，也是 $[2]$ 的前缀。两类变化都严格降低 $\nu(F)$。
- 若 $Y$ 为空、$F=F_0^\frown(\varnothing)$，末行就是 $(0,1,a,s_k)/2$。取 $P=C(T,F_0,\varnothing)$，令 $P_1=P$，$P_{j+1}=P\odot_a P_j$。当前图的 $[0]$ 为 $P$，$[1]$ 为 $P$ 加 $(a,|P|+1)/1$，$[n]$ 为 $P_n$（$n\ge2$）。这是第 3 节相同的逐行扫描，仍有第 1 节根在低侧、正号点连续搬动的条件。现在末块第一价减少，允许在 $a$ 后接任意 $G$ 附件。先按整图归纳知 $P_1\in G$。若 $P_j\in G$，则 $P_{j+1}=C(T,F_0,P_j)$ 也由原归纳在 $G$，因为
  $$
   \Lambda\cdot\nu(F_0)+r(P_j)
     <\Lambda\cdot(\nu(F_0)+1)=\Lambda\cdot\nu(F).
  $$
  这些图都由上述基本项可达。以此作数归纳即可。
- 若 $Y$ 与 $F$ 都空，末行仍是 $J(T)$ 的末行，完全沿用 (2) 及其证明。所需的 $T\in G$ 由删掉最后一块得到，首边引理不对 $T$ 的其余部分另加条件。

最后令 $Q=X$ 加 $(0,1,2,7)/2$，即 $D'$。实际 $D''$ 是 $Q$ 再加
$$
 (0,1,2,7,8)/3.
$$
这次 0 送到 7，所有正号点平移，基本项为 $Q$、$Q$ 加 $(7,8)/1$ 和 $Q^{[n]}$（$n\ge2$）。按 $n$ 归纳，$Q^{[n+1]}$ 是只含一块的 $C(((0,1)/1),(Q^{[n]}),\varnothing)$，括号中的 $Q^{[n]}$ 是单项列表的唯一附件。故每份幂在 $G$ 中。由此 $D''\in G$，并且 $D''[0]=D'$。如第 3 节把历史树初始图换成 $D''$，这给出 (1) 中更高的界。

## 5　有限核对与边界

在工作区运行 Python 命令 `python -B papers/ard/shared.py --save`。用[原版带星解释器](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/code/iblp_original.py) 核对了 [2,364 次展开](shared-results.json)，其中两个地址各核对 16 项和 17 项，另测共用首边、二层附件的根切点、正切点和首边改址，共比对 162,686 条行与 68,714 处星号。[脚本](shared.py)对组合几何使用自建样例，未断言每个样例都是某个标准操作地址。

在 $D'$ 处少按一次 1 得 $X$ 加 $(3,7)/1$，后继有多份块共用 $0,1,2$。上述首边引理只保证前两点可见，故本文尚未判定这一更高地址。若直接禁止在 $v$ 处切点的询问，初始二点行的封闭类就失去依据。原因是其任意供应末点可以是刚重启为段首的 $v$，而 [Clear.two](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiRowsRead.lean) 需要在同一个 $v$ 处切割。

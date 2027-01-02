# 弱 ω-Y 的 iBLP 地址与有限树读入

本文给出一个纸面证明。上游已经有形式化的单向比较和有限树模拟。这里补上有限树到实际图的方向。新证明还没有由 Lean 检查。有限例子的核对方式放在末节。

## 1　结论和引用范围

沿用 [zball-bz 的符号](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/y-next/siblings.md)，$R$ 是原版 iBLP 的严格初段序型，$J=030111$，$F_K$ 是 $01$ 后接 $K$ 行 $(2,3,4,5+j)/2$，$j=0,\ldots,K-1$。$J[K]=F_K$ 对 $K\ge2$ 成立。$b_D$ 取弱岩浆、无提取 $\omega$-Y 的 $(1,D+2)$ 严格初段秩。$\mu(K,r+1)$ 是 Phyrion 的永久名序 $\operatorname{type}(\mathrm{Fair.Lt}\ K\ r)$。本文对每个 $K\ge1,\ r\ge0$ 证明

$$
  \mu(K,r+1)<R(F_K[2r+8]).
  \tag{1}
$$

因而
$$
  b_{K+1}\le R(F_K)\le W_K\le G_K
  \le\mu(K+1,7)< b_{K+2},
  \qquad
  \boxed{R(030111)=\lim(\omega\text{-Y})}.
  \tag{2}
$$

其中 $W_K$ 指 $\operatorname{pto}(\mathrm{Window.single}\ K)$。这里的下标 $K$ 为正。取 $r=6$ 另得 $G_K<R(F_{K+1}[20])$。例如 $G_2<R(030111[3][20])$。[混合时钟](G-mixed.md)另给 $G_K\le\mu(K+1,1)<R(F_{K+1}[8])$。逐个 $K\ge2$ 的 $R(F_K)=b_{K+1}$ 仍需更紧的上界。

使用的源文件来自下列三个版本。下文引用模块名均可在这些目录核对。

- [hzyhhzy/laver-table-results，IBLP030.lean](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean) 给出原始操作和 $030$ 以内的合法性。
- [zball-bz/IBLP-PTO-Lean，YNext](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext) 和 [IBLPShift](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift) 给出上界、有限树和几何引理。本地便于检索的入口有 [几何说明](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/y-next/geometry.md)、[有限树说明](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/y-next/trees.md)、[Ranks](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean)、[WeakBounds](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean)。
- [Phyrion1343/WO-PTO-Lean 的 OmegaPTO](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO.lean) 中的 `fixed_fair_lub`、`seed_jump` 和 `omega_exact` 给出取上确界的接口。zball-bz 的上游快照为 b4dc2463930f30eea58652e6055ad94e9380e1be。

## 2　只需读入哪些操作

详见 [TreeSentinel](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSentinel.lean) 的 `Down`、`play`、`measure`。固定 $K>0$。帧的列从 $0$ 数，列 $x$ 的有序叶集记为 $S_x$，第一片是 $1$，末边界记作 $L$，不在各叶集中。两相邻叶 $s<t$（允许 $t=L$）有 $t=s+\omega^d$，$0\le d\le K$，即 `Row.bump s d`。下文把这个 $d$ 叫作进到 $t$ 的跳级。它由 $t$ 唯一确定，等于其末项指数。初帧的 $L$ 是 $\omega^K$ 的正整数倍，因此进到 $L$ 的跳级总是 $K$。

边 $x\to_s y$ 含 $x<y$，$s\in S_x\cap S_y$，且对 $v\in S_x,\ v\le s$ 皆有 $x\to_v y$。同叶边传递。两条到同一列、同一叶的边可按源列比较，故只须存每个 $y,s$ 的**最大入父** $x$。反复追最大入父恰好给出所有入边。这些性质取自 [TreeFrame](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeFrame.lean) 的 `Ordered`，包括其中更强的异叶同靶性质。

实际要模拟的下降由以下动作组成。

1. [Push](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreePush.lean) 在 $c$ 的 $a$ 后插入一次，所选级 $\ell$ 满足 $a$ 的下一跳级至少为 $\ell+1$。作用范围为 $c$ 及 $c\to_a y$ 的列。在这些列保留一份 $a$，把每个原 $s\ge a$ 由 $a+\xi$ 重读成 $(a+\omega^\ell)+\xi$，其余位置不动。每条原边按源列重读，另保留原来的 $a$ 边。有限次这样的动作称为 Edits。
2. [Stroke](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeStroke.lean) 从严格帧 $F$ 和边 $c\to_b u$ 出发。先用 [Align](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeAlign.lean) 的 Forward 从 $1$ 扫到 $b$。按**原** $u$ 列的相邻地址 $a,t$，若 $c$ 尚缺 $t$，就在 $c$ 的 $a$ 处做跳级为 $t$ 末项指数的 Push。所得帧记作 $H$。然后按 [paste](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSeam.lean) 拼接，保留 $F$ 的 $0,\ldots,u-1$，接上 $H$ 的 $c,c+1,\ldots$。末后再做一串 Edits。**实际图中 Forward 和拼接由同一笔操作同时完成**。
3. [Travel](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/LeafBookCarried.lean) 是有限次 Stroke。[Released](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeClose.lean) 在最后一列的 $2$ 处做一次 Stroke，再截回这笔 Stroke 以前的列数。至少一整列被舍弃。一次 Down 是 Edits、Travel 和一次 Released。

第 3 节至第 9 节证明这样的一次 Down 在原版图上严格下降。无须对那些未被有限树方案采用的图路径作反向解码。

## 3　几何工具

用 $q(v)$ 表示行 $v$ 的倒数第二点，$p(v)$ 表示切点，即来源串末点。$e(v)$ 是来源串后的第一个点。$d(v)$ 是来源串长度。这里的 $d(v)$ 与跳级无关。相邻一词如未注明，均指 $q$ 父子。沿 $q$ 父链向上读称为取祖先。

在可达图 $X$ 上，最后一个点暂记 $N$，活动行 $C$ 的切点为 $P>0$。用原操作 $[m+1]$ 取 $m\ge1$ 个块。记 $\phi$ 为第 $m$ 块的族底映射。低于 $C$ 首点的地址固定。首点至 $P$ 之间的来源点按 $C$ 的配对映到上一块，第一块的上一块是旧图。$P\le v<N$ 称为高区。每一步复制和补全均按原表。特别是取两块时，两块都从原表读。

以下采用 [Precise](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/Precise.lean)、[Width](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/Width.lean)、[Quiet](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/Quiet.lean)、[Paths](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/Paths.lean)、[Fibre](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/Fibre.lean) 的公式。

- 可发送旧点的祖先也可发送，且祖先关系保留。正地址 $v$ 的宽度 $w(v)$ 定义为 $\phi(q(v))$ 与 $\phi(v)$ 之间的严格内部父链长度。高区内的内部点恰为 $\phi(q(v))+1,\ldots,\phi(q(v))+w(v)$。
- 高区 $v$ 若 $d(v)\le2$ 则 $w(v)=0$。若 $d(v)>1$ 则 $w(v)=w(p(v))$。新族底的切点等于 $\phi(p(v))$，旧 $d(v)\le2$ 时新族底仍有来源点数至多二。低区的宽度为零。
- 对步长大于一的行，每个旧来源格 $(f_i,f_{i+1};g_i)$ 的实际补全恰好插入 $\phi(f_i)$ 到 $\phi(f_{i+1})$ 的全部严格内部父链，并与 $\phi(g_i)+j$ 逐一配对。中央格的间隙长度等于 $w(e(v))$，族共有 $1+w(e(v))$ 个成员。

最后一条的多处同时插入形式如下。若旧行为直行，来源父链为 $f_0,\ldots,f_l$，中心为 $f_{l+1}$，配对像依次是 $g_0,\ldots,g_l$，$g_l=v$。令 $D_i=w(f_{i+1})$。在来源串的每条边内插入上述 $D_i$ 个内点。在像侧每个 $\phi(g_i)$ 后相应地列出 $\phi(g_i)+1,\ldots,\phi(g_i)+D_i$。那么第 $j$ 个新成员，$0\le j\le D_l$，恰有直到新来源串中 $\phi(f_l)$ 后第 $j$ 点为止的所有配对，中心为其下一点。这里“后第零点”指本点。

证明时，$i<l$ 的每个位置分别应用 `Exact.fill` 与 `AtBlock.mapped_column`。所得格按 $i$ 再按本格序号排列，首点、末切点和两者之间的来源格已全部列出。最后一个位置应用 `AtBlock.family_growth`，其旧格条款保留上述配对，新格条款逐点补上中央格前 $j$ 点，并给出新切点和中心。这正是 [Vertical](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/Vertical.lean) 的 `Face.grow` 证明中逐格部分，把单个增长位置换成各格自己的 $D_i$。此处尚未认定新配对在目标列里应该落到哪里，第 6 节给出核对。公式已含星标筛选的效果，故不需另作星号恒存的假设。

另用 [Seek](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/Seek.lean) 的 `ancestor`。只要 $v>0$ 是当前末行父亲的祖先，就能仅用 $[1]$ 复读到末行 $(v,N)/1$，其余物理行原样保留。之后再 $[1]$，可在末点读出 $v$ 行。下文用的进一步复读总是读更早列中的行。其来源串在当前控制最小点以前，或读到的行本来就是三点行，因而没有额外的补全。各次复读的具体配对见第 5 节。

## 4　列的物理表示

在同一条 $q$ 链上按列号依次标记各列。相邻两列之间可有任意未标点。各列内部从一个列头 $h_x$ 开始，按顺序列出

$$
 h_x,\quad (A_x(s),B_x(s))_{s\in S_x},\quad
 A_x(L),B_x(L),\quad A_x(*),B_x(*).
 \tag{3}
$$

列内每两相邻位置真的是 $q$ 父子，物理行号未必相差一。星号 $*$ 是额外的一对，不属于有限树地址。完整图在末列的 $B(*)$ 结束。工作图在末列省去 $*$ 对，改在其 $B(L)$ 后留任意指定数目的尾点，尾点在同一父链上，最后一点是图的末行。

要求以下条件。

**安静位置。** 称一行安静，若来源点数至多二，或切点是某个严格更早列的 $A$ 点（含 $A(L)$、$A(*)$）。所有 $A$ 点都安静。对列头不要求安静。

**有最大入父的叶。** 若 $s$ 在 $y$ 的最大入父是 $x$，要求 $A_y(s),B_y(s)$ 各为一条步长大于一的直行。把来源列 (3) 从列头取到 $A_x(s)$ 或 $B_x(s)$，切点即所取末点，中心为来源列的下一点。像侧从 $h_y$ 开始，到当前同名位置结束。每个先前叶 $v<s$ 的配对为

$$
 A_x(v)\mapsto A_y(v),\qquad
 B_x(v)\mapsto B_y(\max\{t\in S_y:t<\operatorname{next}_x(v)\}).
 \tag{4}
$$

$\operatorname{next}_x(v)$ 是 $x$ 中 $v$ 的下一片叶。到当前叶 $s$ 时，已出现的 $A_x(s),B_x(s)$ 直接配到 $A_y(s),B_y(s)$。称这个位置对应为 $\tau_{xy}$，在当前叶按上述规则截断。因为 $x$ 在 $s$ 以前的每个叶也指向 $y$，式 (4) 都有定义。在两条完整直行的来源串里，$A_x(s)$ 的下标至少为 1，$B_x(s)$ 的下标至少为 2，故 $B_y(s)$ 的来源点数至少为三。

**没有入父的叶。** 该叶的 $B$ 点要安静。若进到这个叶 $t$ 的跳级 $d>0$，再要求它是三点行

$$
 (B_y(s),A_y(t),B_y(t))/1,\qquad s=\operatorname{prev}_y(t),
 \tag{5}
$$

其后紧跟至少 $d-1$ 条 $(B_y(s),A_y(t),B_y(t),v)/2$。这 $d-1$ 条同父行都在下一个所选点之前。第一叶无前驱，按零级处理。三点行和同父行的要求仅涉及行的点和步长。复制时原有星号仍按原规则处理。

**两种额外位置。** 在 $B_y(L)$ 要求式 (5) 及同父行，取 $d=K$，或允许一条来自更早列 $x$ 的行，步长大于一，切点 $B_x(L)$，最后两个来源格把 $B_x(\operatorname{prev}_x(L)),A_x(L)$ 依次配到 $B_y(\operatorname{prev}_y(L)),A_y(L)$。$B_y(*)$ 同理，前驱固定为 $L$，取 $d=1$。这两处不需要假设完整的跨列边。工作图末列的尾点在 $B(L)$ 规定的同父行之后。

## 5　如何选择实际控制行

**纵切控制。** 给定 $c\to_b u$，先复读到 $(A_u(b),N)/1$，再读出末端换成 $N$ 的 $A_u(b)$ 行。若其最大入父 $x$ 不是 $c$，再读 $A_x(b)$，如此重复。每次新读行的来源及中心都在更早列，故相应地址固定。其像侧各点由当前控制行按 (4) 送到 $u$，末点送到 $N$。这里确有

$$
  \tau_{xu}\circ\tau_{cx}=\tau_{cu}
$$

在所取前缀上成立。对 $A$ 点和列头显然。对 $B_c(v)$，其在 $x$ 的像是下一片 $c$ 叶 $t$ 之前的末 $B$ 点，后者的下一片 $x$ 叶正好是 $t$，故再取 $u$ 中 $t$ 之前的末 $B$ 点即可。由同靶比较，追最大入父必经 $c$。最终末行的切点为 $A_c(b)$，此前的配对为 (4) 的 $c\to u$ 版本。

**横向控制。** 设要在 $c$ 的 $a$ 处 Push，$t=\operatorname{next}_c(a)$ 可为 $L$，进到 $t$ 的跳级为 $d>\ell$。简写

$$
 Q=B_c(a),\qquad P=A_c(t),\qquad T=B_c(t).
$$

先复读到 $(T,N)/1$。若 $T$ 本身不是指定三点行，就继续按最大入父追溯，$t=L$ 时按额外位置的较早切点追溯。每次读出的行末两格保证其直接前驱 $B$、当前 $A$ 的像正是 $Q,P$。对实际叶这是式 (4) 的特例。跳级由 $t$ 唯一确定，追溯中始终是 $d$。最终得到控制行，其切点为一条有至少 $d-1$ 个同父行的三点行的地址，两前点在复制时送到 $Q,P$。若控制行仍是最初的二点行，这两个点由低区固定。

- 若 $\ell=0$，再 $[1]$ 一次，得到 $(Q,P,N)/1$。
- 若 $\ell>0$，此处用 $[2]$，保留三点行的重本 $(Q,P,N)/1$ 和其后最早的 $\ell$ 个同父行，截去其余后缀。每片同父行只占一行，因为重本 $N$ 的父恰为 $P$，中央无间隙。新末行就是 $(Q,P,N,N+\ell)/2$。其中 $N$ 后尚留 $\ell-1$ 个同父行。

以上两种情况都只动了旧末点及其以后。最后用这个控制行做第 7 节的操作。特别注意，三点行的起点是**前一叶的 $B$ 点**。若从该叶的 $A$ 点起步，下文 $w(B)$ 所需的宽度会丢失。

**补充尾点。** 完整图的末行 $B(*)$ 用同样的复读直接降到 $(B(L),A(*),N)/1$。三点行本身在末端时无需再读。做 $[m]$，$m\ge2$，从 $B(L)$ 往后有 $m$ 个尾点可用。确实，$A(*)$ 的父是 $B(L)$，每一块里 $B(L)$ 映到前一块的 $A(*)$。$A(*)$ 安静，若其切点位于更早列则固定，故每个 $A(*)$ 重本入边都无增长。取这些族底及原点为尾点，截到最后一个即可。

## 6　插入的共同计算

这一节同时用于单次 Push 和同一根列 $c$ 的整次 Forward。

**旧叶的后代区间。** 对单次 Push，把作用列中的 $a$ 分成两片 $a,a+\omega^\ell$，其余叶按重读后的单片计算。多步则合成，把每片旧叶 $s$ 对应到一段连续的新叶 $I_x(s)$，保持各段的顺序。列头及 $L,*$ 不分裂。令 $e_x$ 把旧 $A(s)$ 送到该段第一片的 $A$，旧 $B(s)$ 送到该段最后一片的 $B$。记

$$
 D_x(s)=2\bigl(|I_x(s)|-1\bigr).
 \tag{6}
$$

以下三点是配对能穿过插入的原因。

**甲**　若 $y>c$，旧 $s$ 在 $y$ 的最大入父为 $x$，则 $I_x(s)=I_y(s)$，且这段每一新叶在 $y$ 的最大入父仍是 $x$。若 $s$ 原来无入父，它在 $y$ 的段是单片，仍无入父。

先证单次 Push。若 $y$ 在作用范围、$s=a$ 且 $y\ne c$，则 $c\to_a y$。最大入父 $x\ge c$，按同靶比较，$x=c$ 或 $c\to_a x$。故 $a$ 的两份都以 $x$ 为最大入父。若 $s>a$ 且入边源在作用范围内，目标也在其中。反过来，源在外、目标在内时，[Push.outside](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreePush.lean) 给出 $s\ge a+\omega^{\ell+1}$，重读固定 $s$。所以同一旧叶的所有入边被送到相同的新叶，只有 $a$ 另须分成两份。重读严格递增，且外来的不动入边在上述范围以外不能落入插入区。$s<a$ 完全不变。这也证明无入父叶的断言。逐步应用即可。

**乙**　根 $c$ 在单次 Push 中，$a$ 的第一份仍取原最大入父，第二份无入父，其余旧叶的入父都不变。此处所有入边源都在 $c$ 以前，均未移动。在 Forward 中，设 $s<b$ 是原 $c$ 叶。则

$$
  I_c(s)=S_u^{\,F}\cap [s,\operatorname{next}^{F}_c(s)),
  \qquad I_c(s)=\{s\}\ \ (s\ge b).
  \tag{7}
$$

确实，原 $c$ 叶到 $b$ 为止全在原 $u$ 中。扫描时所缺的下一片总插在当前已处理位置之后。因 Push 的空间条件，该处的下一旧叶在 $a+\omega^{\ell+1}$ 以上，连同更右各叶都保持原名。因此 (7) 按扫描次序成立。$c$ 以前的列在两种操作中都不动。

**丙**　设 $x\to_s y$。考虑式 (4) 中位于当前叶以前的部分。每个 $v<s$ 的 $I_x(v)$ 都是 $I_y(v)$ 的初段，且 $x\ge c$ 时相等。理由仍是甲中同靶比较的论证，那里用最大入父只是为了确保源在 $c$ 及其以后。对任意 $x\ge c$，若 $y$ 因 $a$ 增长且 $x\to_a y$，同样有 $x=c$ 或 $c\to_a x$。若 $x<c$，其叶均为单片，目标中该叶总是对应段的第一片。这个结论可随多次同根操作直接合成。

特别地，旧 $A_x(v)$ 的新像应配到 $e_y(A_y(v))$。旧 $B_x(v)$ 的新像应配到 $e_y(B_y(w))$，其中 $w$ 是 $y$ 中严格低于 $\operatorname{next}_x(v)$ 的最后一片旧叶。因为下一段的首片在两列同名，其前一片恰为 $I_y(w)$ 的末片。至于 $I_x(v)$ 内部的各新增位置，若有新增，则 $x\ge c$，两列的这一段完全相同，插入点按槽序逐个同号配对。甲所述的当前叶 $s$ 也有完全相同的两段，故从两端 $A(s)$ 起，新增位置乃至最后的 $B(s)$ 均逐个配对。

### 从这些区间恢复直行

假设在高区实际复制时，原位置的族底映射实现了 $e$，每个 $A$ 的入边宽度为零，每个 $B(s)$ 的入边宽度为 $D_x(s)$。后两节将在根及高区证明这些条件。这里先说明如何恢复旧叶 $s$ 在 $y>c$ 的最大入父 $x$ 所给的直行。

- 旧 $A_y(s)$ 行的中心是 $B_x(s)$。由第 3 节产生 $D_x(s)+1$ 条行。从这一族的第零个成员到末成员，依次是该段第一片的 $A$、第一片的 $B$、第二片的 $A$，如此交替到最后一片的 $A$。高区严格内部父链是连续物理地址，且 $D_x(s)=D_y(s)$，所以这一族真正在指定位置。
- 旧 $B_y(s)$ 行的中心是 $x$ 的下一片 $A$，其宽度为零，故只产生该段最后的 $B$。每个成员的切点和中心正确，前面完整经过的所有配对及新增配对由丙和第 3 节的逐格公式给出。

对于 $y=c$ 的高区直行，当前叶在原根没有分裂，最大入父 $x<c$ 未移动，沿用丙即可。这里对当前叶之前的各 $B$ 点一定要取各段**末**点。若只配同名旧叶，接缝处会错。

## 7　真实水平增长

从第 5 节的横向控制行出发。$Q=B_c(a)$，$P=A_c(t)$。旧 $A_c(a)$ 在低区，保持原位。

- $\ell>0$ 时做一次 $[2]$，控制行为 $(Q,P,N,N+\ell)/2$，故 $\phi(Q)=N$。从 $A_c(a)$ 到 $N$ 的内部链恰为 $Q,P$，因为 $N$ 处正是 $(Q,P,N)/1$。于是 $w(Q)=2$。
- $\ell=0$ 时对 $(Q,P,N)/1$ 做 $[3]$。第一块把 $Q$ 送到 $P$。因 $P$ 为安静的 $A$ 点，第一块的 $\phi_1(P)$ 直接以 $P$ 为父。第二块把 $Q$ 送到 $\phi_1(P)$。故 $A_c(a)$ 与 $\phi_2(Q)$ 间又恰有 $Q,P$，仍为 $w(Q)=2$。以下均取第二块的映射和补全。

根列的 $A_c(a),Q$ 是第一份的 $A,B$，$P,\phi(Q)$ 是第二份的 $A,B$。旧 $P$ 原有的安静条件还在，且其指向更早列的切点不变。第二份无入父。$\ell>0$ 时 $\phi(Q)=N$ 是所需的三点行，接着保留恰够用的 $\ell-1$ 个同父行。$\ell=0$ 时 $\phi(Q)=\phi_1(P)$ 安静，理由是安静的 $P$ 位于第一块高区，新族底保留来源点数至多二或固定的更早 $A$ 切点。原 $P$ 在最终块的重本才是新 $A_c(t)$。它以 $\phi(Q)$ 为父。

下面给出高区的统一核验，也适用于下一节的纵切。根列在切点以前已核验，从根列高区往后依列号归纳。对根列的高区，可用的更早列全在低区。对于第 8 节的纵切，更早列指复制后的相应列。

1. 安静的旧行在高区宽度为零。若来源点数至多二，直接用第 3 节，且新族底仍满足该条件。若指向更早列的 $A$，由该 $A$ 宽度为零及切点转移得证。如果更早 $A$ 本次也分裂，其族底对应第一份 $A$，仍是允许的地址。故所有旧 $A$ 的入边宽度是零。
2. 有最大入父 $x$ 的旧 $B_y(s)$ 的宽度等于 $w(B_x(s))$，即 $D_x(s)$。对 $y>c$ 用甲得到 $D_y(s)$，对根的高区两者均为零。没有入父的 $B$ 是安静位置，段长一，宽度零。
3. 两个额外 $B$ 的切点或者来自更早列相同种类的额外 $B$，或者是三点行的切点。前者沿列号归纳，后者直接用来源点数二，宽度都为零。所以所有旧点间的父链准确给出 (6) 所需的插入数。由第 6 节恢复直行，新增的 $A$ 也全指向更早的 $A$。不同列之间只要求祖先关系，由第 3 节的祖先搬运保持。
4. 未分裂的无入父叶若原来要求三点行，进到它的跳级不变。对 Push，这由 [skip_bump](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSkip.lean) 及插入点以前的固定性得到，包含原来的下一片 $t$。该行复制后仍是三点行，前两点依次是前一段的末 $B$ 和本段的 $A$。紧跟的同父行各只占一行，因其中央对应的 $A,B$ 间无增长，来源点数为二亦无须填入新的来源格。它们仍在下一所选点以前。额外 $B$ 的三点情形相同。若它来自更早列，最后两格的来源边都是零宽，故格仍在，配到的前驱 $B$ 是前段的末 $B$，恰好是新前驱。这同样适用于 $B(*)$。

在根切点之前的原行中，$s\le a$ 的有父行和无父行原封不动。进到 $a$ 的跳级也没变。由此完整实现单次 Push。

## 8　一次纵切实现整次 Forward 和拼接

用第 5 节读出的纵切控制行做 $[2]$。低于 $h_c$ 处固定，$P=A_c(b)$ 是高区起点。根列新编号为 $u$。在 $P$ 以前由实际控制行直接给出

$$
 \phi(h_c)=h_u,\quad
 \phi(A_c(s))=A_u(s),\quad
 \phi(B_c(s))=B_u(\max I_c(s))\qquad (s<b).
$$

这里的右侧是切前 $F$ 的位置。结合 (7)，这就是段首、段末映射。每个 $A_c(s)$ 宽度为零，$B_c(s)$ 宽度为 $D_c(s)$。所有内部点正是原 $u$ 的相应各对，内部物理行号在这个中区无需相邻。根的 $A_c(b)$ 在高区，安静，父恰为 $b$ 在 $u$ 的前驱 $B$，若 $b=1$ 则为列头 $h_u$。由此接上根列其余高区。对 $c$ 以后每个旧列 $z$，按第 7 节统一核验得到 $H$ 的列 $z$，新列号是 $z+u-c$。早于 $c$ 的位置一直固定。因此整个右侧的配对在按照列号转移以后全部正确。

尚须检查真实最大入父是否等于 paste 的最大入父。左侧所有 $y<u$ 未变。以下分三种情形。

- 在接缝列 $u$ 的 $s<b$ 处，入边恰好是 $F$ 中到原 $u$ 的入边。对于 $c\le x<u$ 这直接来自 paste 的跨缝定义。对于 $x<c$，$H$ 中 $x$ 的边没变，且 $F$ 中 $x\to_s c$ 等价于 $x\to_s u$，见 [Align.at_base](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSeam.lean)。故确应继续使用原 $u$ 的实际直行和其他约束。
- 在接缝列的 $s\ge b$ 处，不存在来自 $[c,u)$ 的跨缝边。所有入边恰是 $H$ 中原根的入边，保持原来的 $x<c$ 编号。由 (7)，这一部分没有分裂，正合高区的核验。
- 对新编号 $z+u-c$、$z>c$，每条来自 $[c,u)$ 的跨缝边都要求 $H$ 中已有 $c\to_s z$。于是新图有更靠右的入边源 $u$，跨缝边不可能是最大入父。最大入父及无入父情形都与 $H$ 对应，旧编号 $x<c$ 固定，$x\ge c$ 加上 $u-c$。

注意这里各列都在一条共同父链上。左侧到接缝的祖先关系由原图到 $h_u$ 的父链给出。其后各列沿原父链搬运。由于 $u$ 在被切前严格大于 $c$，接缝列所需的 $A(*),B(*)$ 来自切前非末列 $c$，即使旧 $u$ 是末列也够用。最后的 Edits 已可由第 7 节逐次执行，因而整个 Stroke 得证。

## 9　尾点的使用和严格下降

一次水平或纵向操作消耗**一个**尾点。具体地，原有 $m\ge2$ 个尾点 $v_1,\ldots,v_m=N$。第 5 节的准备只改动 $N$ 及其后的行。所用最终块的高区包含 $v_1,\ldots,v_{m-1}$，它们及各列所选点的像都在同一父链上。取到 $\phi(v_{m-1})$ 为止的物理前缀，余下 $m-1$ 个尾点即可。需要保留的规定同父行都在这一前缀中。

给定任一 Down 的整份有限见证，先计数它需要多少笔 Push 和纵切。第 8 节的每组 Forward 计入同一笔纵切，只有随后的修复逐笔计数。在完整图的末端按第 5 节取足量尾点，多留两个。因而可在工作图中执行全部见证，到末次 Stroke 结束仍有尾点。Released 至少舍弃一列，于是被保留的最后一列在工作图中原来是非末列，有完整的 $A(*),B(*)$。截到它的 $B(*)$ 就是下一轮的完整图，新图不欠尾点。

这说明若完整图 $X$ 表示 $F$，则对每个 $\mathrm{Down}\ K\ G\ F$，都有表示 $G$ 的完整图 $Y$，经有限次合法原操作从 $X$ 到 $Y$，且 $R(Y)<R(X)$。这里可先给任意一份下降，再决定本轮尾点数。用 $R(X)$ 归纳同时得到 $F$ 对 Down 可及，以及 $\operatorname{rank}_{\mathrm{Down}}(F)\le R(X)$。这一步不需要固定的统一尾点界。

## 10　从同父叶组启动，计算序型

取 $m=2(r+1)+1=2r+3$，$n=m+2=2r+5$。[TreeSentinel.initial](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSentinel.lean#L17-L21) 对 $K,r$ 调用 $\operatorname{begin}(K,m,23)$。[TreeInitial.labels 和 begin](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeInitial.lean#L40-L49) 取 $\operatorname{range}(m+2)$ 在 $\operatorname{base}(K,\cdot)$ 下的像，末边界取 $\operatorname{base}(K,m+2)$。因此初帧宽 23，每列恰有 $n$ 片叶，依次是 $1,\omega^K,\omega^K\cdot2,\ldots,\omega^K\cdot(n-1)$。末边界 $L=\omega^K\cdot n$，每个合法的前列至后列的同名边都在。这里 $m+2$ 已包含底带和顶带，另留的 $L,*$ 两对仅用于物理实现。

从 $F_K[n+3]$ 开始。[LongShape.formula](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/LongShape.lean) 和 [FitTiles](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/FitTiles.lean) 给出恰好 $n+3$ 个完整块。每块含一座阶梯、一条三点行、$K-1$ 个同父行。删去最后 $K$ 行，留下末座阶梯。记 $l=2n+5$。此时有一条实际父链

$$
 f_0,\ldots,f_l,\ f_{l+1}=g_0,\ g_1,\ldots,g_l,\qquad f_0=0
$$

以 $g_l$ 为图末。$f_{2j+4}$ 是基于 $f_{2j+2},f_{2j+3}$ 的三点行，随后有 $K-1$ 个同父行，$0\le j<n+2$。每个 $1\le i\le l$，$g_i$ 是从 $f$ 到 $g$、各槽同号的直行，切点 $f_i$，中心 $f_{i+1}$。

可直接按原生行族核这套下标。首块的父链依次为 $0,1,2,3,4$。任一后继块的阶梯从上一三点行 $a$ 出发，裸行为 $(0,1,a,v)/2$，中央补进从 $1$ 到 $a$ 之间的严格内部父链。所得第 $i$ 个成员从 1 数，来源是旧父链的第 $0,\ldots,i$ 点，中心是第 $i+1$ 点，像从 $a$ 起列出本座各先前成员和本身。下一条三点行用 $a$ 和本座第一成员，故通往下一块的可见链每块只增两个位置。末座前已有 $n+2$ 条三点行，故 $a=f_{2(n+2)+2}=f_{l+1}$，末座共 $l$ 行。

在 $g_l$ 处做一次 $[22]$。保留 $f,g$ 各自的第 $0,\ldots,l-1$ 点作头两列，再取 21 个块中 $g$ 的同样区间作其余 21 列。每列末槽 $l-1=2n+4$，恰是 $n$ 对叶、$L$ 对和 $*$ 对的最后一个位置。每一新列都从紧邻的前列取得所有同号直行。

为核实末句，活动行把 $f_0,\ldots,f_{l-1}$ 逐点送到前一块的 $g_0,\ldots,g_{l-1}$。在第一块，前一块就是旧图。这些点为连续父链，各入边的宽度为零。$f_l$ 的行是末座以前上一座的第一成员，来源点数为二，故高区的 $f_l$ 宽度也为零。$g_0=f_{l+1}$ 是三点行。对 $1\le i\le l-1$，$g_i$ 的切点是 $f_i$，中心是 $f_{i+1}$，逐个应用第 3 节，无任何间隙增宽，得到相同的直行和连续父链。这一论证直接按块号归纳，包含通过 $f_l$ 接到下一列列头的两条边。首列 $A(1)=1,B(1)=2$ 安静，往后每一 $A$ 是一座阶梯的第一成员，来源点数为二。首列各所需的三点行及规定同父行也齐全。

截到第 23 列的 $B(*)$ 得完整图 $X$。记 $Z$ 为截短以前、删去最后 $K$ 行后执行 $[22]$ 的实际输出。由 [TreeSentinel.measure](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSentinel.lean) 和第 9 节，

$$
 \mu(K,r+1)\le R(X)+1\le R(Z)+1<R(F_K[n+3]).
$$

最后的严格号有至少两步实际下降可用，因 $K\ge1$，删行之后又做了 $[22]$。这给出 (1)。

对 $r$ 取上确界使用 [Fair.type_eq_mu](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO/FairExact.lean) 及 [OmegaY.PTO.fixed_fair_lub](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO.lean#L46-L47)。前者的右边是 $\mu(K,r+1)$，后者直接给出这些实际名字序型的最小上界。因此
$$
 b_{K+1}=\sup_{r\in\omega}\operatorname{type}(\mathrm{Fair.Lt}\ K\ r)
        =\sup_{r\in\omega}\mu(K,r+1)\le R(F_K).
$$
结合 [WeakBounds.F_interval 与 J_upper](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean) 及 $J[K]=F_K$（$K\ge2$），再对 $K$ 取上确界。[seed_exact 和 omega_exact](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO.lean#L20-L33) 给出 $\sup_{K\ge0}b_{K+1}$ 等于弱岩浆无提取 $\omega$-Y 的序型，而同文件的 $\mathrm{seed\_jump}$ 保证去掉前两个种子不改变上确界，得到 (2)。

## 11　有限检验

[iblp.py](iblp.py) 实现上述构造。脚本按 $q$ 链直接恢复选定位置，逐个验证每条直行的来源、中心和完整像侧，检查安静条件、三点行、同父行以及所有标记点是否仍在同一父链上。拼接的最大入父另与 paste 的全部边核对。可在工作区根目录运行

```powershell
python -B papers/ard/iblp.py --compare
```

不带参数也能单独运行。带 `--compare` 时，两个短算例另调用 [原版 Python 解释器](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/code/iblp_original.py)，保留所有原生星标直至脚本结束，每次把用到的行的步长和完整点串与几何计算比较。较大算例直接用几何公式。固定测试的 [结果](iblp-results.json) 涵盖 842 个状态，最大 14,990 行，318 笔纵切，348 笔水平插入，含同一笔内三次对齐和在 23 列启动的情形。原解释器参与 304 步对照。脚本也对小宽度、允许暂缺叶的一些帧测试单局部操作。有限检验只用于发现公式或实现错误，取上确界依赖前面的论证。

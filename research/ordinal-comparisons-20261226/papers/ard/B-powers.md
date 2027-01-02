# 原版 iBLP 的 03011 在 KP 加第一不可数序数以下

这是本次的新纸面论证，没有形式化到 Lean。记 $K=\mathsf{KP}_\omega+\exists\omega_1$，取全公式的集合归纳。$R(S)$ 是原版 iBLP 标准域在操作地址 $S$ 下的严初段秩。$B=02$，$B^{[n]}$ 表示 $n$ 份 $B$ 首尾相接，各份局部点 0 与前一份末点重合。证明
$$
 \boxed{R(03011)=\sup_{n\ge 2}R(B^{[n]})<|K|_{\rm WO}.}
$$
合用[树到原版 iBLP 的模拟](IBLP.md)就有
$$
 |\omega\text{-}\mathrm{Y}_{\rm weak}|=R(030111)
   <R(030112)<R(03011)<|K|_{\rm WO}.
$$

主要依据是 zball-bz [同父叶组](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/y-next/siblings.md)的两种换价和 [KP 的构造头部](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/z3-next/kp.md)。下文模块名相对于该仓库 [lean 目录](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102/lean)。本文新加的是带附件的同父叶、保存附件的真实试验、按可数秩分配的价格以及单一比较程序。另见[按可达前缀作分量的 021 证明](../iblp/021.md)。

## 1　操作地址和附件

沿用原版行的点列与步长。点号从 0 起，点 0 无行，其余每点有一行。若 $X$ 有 $v$ 行，$X*Y$ 是在 $X$ 后接 $Y$，把后者所有点号和星号加 $v$。空图是单位元。定义
$$
 B=\big((0,1)/1,\ (0,1,2)/1,\ (0,1,2,3)/2,\ (2,3,4)/1,\ (2,3,4,5)/2\big).
$$
$D=030$ 是 $B$ 后添 $(4,5,6)/1$。$D[1]$ 改末行为 $(2,3,4,5,6)/3$。$X=D[1][1]=03011$ 改末行为 $(0,1,2,5,6)/3$。这里写出的行都无星。由原版 [op](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/030/lean/IBLP030.lean#L150-L160)
$$
 X[0]=B,\qquad X[1]=B*((0,1)/1)=030111,\qquad
 X[n]=B^{[n]}\quad(n\ge2). \tag{1}
$$
确实 $X$ 切点为 1，点 $0\mapsto 5$，点 $i\ge1$ 送到 $5+i$。每份裸复制再把控制行化为同样的末控制，首点前移一份。各成品块五行均无需中央补全，也无星号。原生 $[n]$（$n\ge2$）作 $n-1$ 份复制，故一共 $n$ 块。$[1]$ 只取第一份至原行数。标准初段由各基本项共尾给出第一等号。

下称从某个 $D[i]$ 经有限次操作得到的图为**可达**，即 [PanelA/Reach](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelA/Reach.lean) 的 `Reach`。它对截短和展开封闭。以下所有组合图均要求可达，附件自身也要求可达。这个条件可由一个数码给出。特别地，(1) 给出了所需的每个组合图。几何上使用 [Standard](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Standard.lean) 和 [Source](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Source.lean) 的可达行条件。所需的是行形正确、正切点展开音健、成品图无剩余中央空隙、原有星号按序且在像侧的严格内部，以及切点为 0 的非空图末行恰为 $(0,N)/1$。

## 2　模型和一份可数的备用秩

在 $K^L$ 内工作，暂加自然数域的真算术。$K^L$ 的可构性、可数性均按 [KPLevels/Theory](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/Theory.lean) 内部理解。后文不对数域或序数域作标准性假设。只把有限图的固定算术引理作为真算术句使用，涉及无限表的归纳要在模型内证明。

记 $\Omega=\omega_1$，$M=L_\Omega$。由 [KPLevels/Head](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/Head.lean)、[Reals](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/Reals.lean) 及 [Bare](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/Bare.lean)，$M$ 是全体遗传可数集，含所有实数，有全分离、替代与选择。模型外层可对任一已有集合良序化，对有界的总关系作集合选择。可数个可数序数的上确界在 $\Omega$ 以下，因为能同时给这些序数选可数性见证。

在 $M$ 内取非空图到其各个 $[n]$ 的展开关系，用 $G$ 表其良基部分。具体取一切从它出发不存在无限展开列的标准图码，码合法性只是算术的。$G$ 中每个非空图的一切下步也在 $G$，反之若所有下步都在 $G$ 则该图在 $G$。空图在 $G$。反复用 $[0]$ 知物理前缀保持 $G$。这些是 [YNext/WorldSteps](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WorldSteps.lean) 所用的全部读图规则。由于 $M$ 和外层有同一批实数，外层也没有从 $G$ 出发的下降列。

有一张 $M$ 中的表 $r$ 在 $G$ 上满足
$$
 r(\varnothing)=0,\qquad r(Y)=\sup_i (r(Y[i])+1)\quad(Y\ne\varnothing).
$$
这里直接在 $M$ 中对 $G$ 上的逆展开关系作良基递归。每个非空子集有极小元，否则逐次取码最小的更小点给出下降列。全分离、替代可由各点向下闭包上的唯一相容部分解取并。该论证不要求任意实数集上的无下降关系有序数排名。

为有限列表 $F=(Y_1,\ldots,Y_j)$，各 $Y_i\in G$，定义
$$
 \nu(F)=\omega^{r(Y_1)}+\cdots+\omega^{r(Y_j)}.
$$
空列表取 0。仍在 $M$ 中，在 $G^{<\omega}$ 上作替代，取一个序数 $\Lambda$ 严格超过每个 $\nu(F)$。故 $\Lambda<\Omega$。$G$ 是先按展开本身定义的良基部分，只给已经在其中的图取秩。稍后对 $B^{[n]}$ 归纳时，只让 $B^{[n-1]}$ 充当这样的附件。

## 3　可数指数的价格

沿用 [MultiMoment](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiMoment.lean) 的四元时刻
$$
 (u,b,A,i),\quad u\le\Omega,\quad b=0,1,2,\quad i=0,1,2,
$$
按段号、带号、键、格的顺序比较。格 2 只用于界。价格指 $(b,A)$。键 $A$ 改为有限词
$$
  ((\tau_1,c_1),\ldots,(\tau_k,c_k)),\qquad
  \Lambda\ge\tau_1>\cdots>\tau_k,\qquad 0<c_j\le\Omega.
$$
允许空词。系数 $\Omega$ 记为 $\top$，仅末项可用。合法性要求每个真系数 $<u$，顶系数始终允许，指数一律不随段号限制。键按字典序比较，真前缀较小。用 $\beta=\Omega+\omega$，$A\mapsto\sum_j\beta^{\tau_j}c_j$ 是严格保序的，故全部键在 $K^L$ 内确有一份集合序数界。最大键是 $A_*=[(\Lambda,\top)]$，在每个段号都合法。若段号增大，所有原有的合法键仍合法。

若 $A$ 的末项为 $(\tau,\top)$，就说它有余量 $\tau$。余量 0 仍能付一次原来的三点行。选 $\Lambda<\delta<\Omega$ 高于所有真系数，将末项换成 $(\tau,\delta)$。若指定了 $\sigma<\tau$，可再添 $(\sigma,\top)$。称所得为 $C$。在段号 $\Omega$ 下 $C<A$，并且
$$
 W\text{ 在段号 }\delta\text{ 合法},\quad W<A
       \quad\Longrightarrow\quad W<C. \tag{2}
$$
若首个差异在末项以前，或在末项处是指数较小，原差异不变。若末项处同指数、系数较小，那么它是真系数且小于 $\delta$。若为真前缀也仍较小。$W$ 不能在读到 $A$ 的末顶以后还有别的项。这恰是 [MultiPrice](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiPrice.lean) 的 `Lowers` 条件。带号较小的价格当然也保持较小。

## 4　为何可换掉固定维数

本节列清 [YNext](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext) 里沿用的局部推理及换键后须重证的部分，以免把固定外部维数的结论当作模型内的统一结论。数码表用 `PanelA`、`PanelTack` 原定义，含完整物理图、指定可见父路、段首、格和热出口。另在每个可见点写一份时刻。只用有限张稀疏标记表，既不需把所有集合当成表，也不让闭合高度成为一个新常量。下文“低”相对于 $\delta$，表示标记中除顶端符号外的序数均 $<\delta$。$\top$ 和段号 $\Omega$ 用专用标志编码。

**定价与应答。** 用 `MultiRoutes.Lawful`、`MultiMove.Use`。段首提高段号、取第 0 带最大键和格 0。同段内续格 0 严格涨价，续格 1 从同价格 0 接入。热出口的对应点同价同格；热出口 $i$ 的 $\rho(i)$ 在严格较早段。若后继仍在本段，要求在 $\rho(i)$ 所在段合法、且比 $\rho(i)$ 便宜的每个价格都严格低于后继价。待接则用上界替后继。实点全小于上界，连待接条件称为 `Under`。

用 `PanelA/Gate` 和原 `Supply` 试验。指定外部控制与块次 $k$，切点 $P$ 必须可见。供应保留每个可见 $j<P$ 在 $\phi(j)$ 的标记。以保留这批标记、且属于当前表 $\Gamma_{\operatorname{stamp}(P)}$ 的供应为合格询问。应答用 `Step` 的真实数码表。低段照抄供应，原点在 $\phi$ 下搬运，热出口后增添的点保留该出口的段号，价格和格由 $\rho$ 入边像路中对应的点决定。

[MultiRepeat](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiRepeat.lean) 的应答唯一性只比对各字段的相等性和在先的地址。[MultiWithin](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiWithin.lean) 保持 `Under` 所需的是，处在同段两点中间且右端格为 0 时，每个中间点价格严格低于右端价，仍在原段合法。对每个新增点应用它与热出口的全称条件即可。这里没有用合法键在不同段号下形成初段。两项都适用于新键。

**求解。** 以 `MultiFailure` 定义失败。有限次合格询问及合法应答之后，若物理图不在 $G$，或者有合格询问而无合法应答，就有一个失败证书。合法且无失败称为 `Clear`。在时刻 $U$，用只准查 $<U$ 处的过去表判定
$$
  \Gamma_U(s)\ \longleftrightarrow\
      \operatorname{Under}(U,s)\ \land\ \operatorname{Clear}(s).
  \tag{3}
$$
全部候选标记、证书、原始数码和时刻有集合界。单步包括否定“存在应答”，量词仍然有界。按第 3 节的序数界递归，部分历史逐行检验为有界公式，重叠处按最早差异一致，由有界收集和并集拼合，空时刻填空行。这在 $K^L$ 即可完成。由 `Under` 保持，整条失败串中的查询都更早，故满表也满足 (3)，如 [MultiUnroll](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiUnroll.lean)。由此有 `Clear.play` 以及 [MultiInvariant](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiInvariant.lean) 的不变量规则。如果一类合法标记的底图均在 $G$，且每个询问都至少有一个还在该类内的应答，所有成员就都有 `Clear`。这是用应答唯一性对内部有限失败证书长度作的归纳。

**闭合。** 任给有限一批标记，有 $\Lambda<\delta<\Omega$ 使它们低，且满足 [MultiVertical](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiVertical.lean) 的两项选择要求。

* 低标记有失败证书时，可选低的整条失败证书。
* 为低的界 $U$、任意原数码表、任意有限低的指定字段表，在 $\Gamma_U$ 中若有满足所指定字段的见证，可选低的见证。

给所有这些请求用环境中已有集合良序选首个见证，空缺用默认值。因核验查已有的 $\Gamma$，这是集合图。对任一 $\eta<\Omega$，低于 $\eta$ 加顶符号的有限表只有可数多张，故所有相应见证中真序数有共同的 $<\Omega$ 严格界。从超过参数的高度起，在 $\omega$ 上迭代取更高的这种界，取上确界为 $\delta$。每个低于 $\delta$ 的请求所需数据有限，必已在某一步进入。取界所用的选择和数次迭代可由第 2、3 节的集合界、有界选择和收集完成。两个选择条件只要求标记低，数码表可任意大。

**段号和末点。** 为明确换键对反射的影响，以下列出每项实际调用。

1. [MultiExchange](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiExchange.lean) 至 `MultiVertical.Locked.vertical`。$J_\delta$ 仅把段号 $\delta$ 换成 $\Omega$，其余段号 $<\delta$。价格和格不变。真实系数在低段原已小于 $\delta$，逆换只对低表做。热出口的 $\rho$ 是早段，故定义界时所量化的合法域完全相同。两边供应和应答按各字段搬运。对 $U$ 归纳证换段前后的 (3) 等价。上面有 `Clear` 时，任一下方询问的供应也可上移，因为它在切点时刻以下，按归纳和应答搬运得下方不变量。反向若上面失败，选一份低的失败证书，每一步供应都可下移。下方 `Clear` 给出应答，移回时用唯一性对齐该证书，不能在无应答或底图坏处终止。若还要保留固定低字段，先由第二项选择重选见证再逆换，如 [MultiReflect](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiReflect.lean)。
2. [MultiHorizontal](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiHorizontal.lean) 的 `LastPair.compress` 和 [MultiSoloStep](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiSoloStep.lean) 的 `Single.compress`。对段号 $\Omega$ 上的冷续段末格 0，或同一价格的末对 $(0,1)$（首格是续段，末格冷），原标记全低时，可依 (2) 把键 $A$ 改到 $C$，其他标记不变，保持 `Clear`。直接前驱比原价低，热边的待接费用仅来自 $<\delta$ 的早段，故都比新价低。两个下调证明中剩余的 [MultiPairStep](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiPairStep.lean) 和 `Solo.update` 只用新价更小、蓝格紧邻和原字段相等性。把新询问转回旧表，在回答中改同一末点或末对的像即可，严格以前的插点不读被改的字段。若供应已有不低字段，不能直接用此步。要用 [MultiSoloFields](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiSoloFields.lean) 的 `Locked.solo`，先按第二项选择只固定低的指定字段，在原上界内重选一份全低见证。
3. [MultiRows](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiRows.lean) 的 `Clear.single` 只要求对每个块给出供应。具体为零块已有 `Clear`，若任一此前整块有 `Clear` 且复制了基图所有可见标记，就能为下块给合格询问。用 (3) 和应答搬运对块数归纳，全部 $[i]$ 都是这样的整块或其物理前缀。因而追加控制行的图在 $G$。
4. [MultiRowsRead](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiRowsRead.lean) 的 `Clear.three`，及 [MultiPlatform](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiPlatform.lean)、[MultiStair](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiStair.lean) 中 `first_platform` 和 `Clear.add_stair`。无附件三点行所需 `Reserve A 1` 就用“末系数为 $\top$”。降价由 (2) 给出。末对在续段时降到 $C$ 后，可把末格 1 重新标成原键 $A$ 的格 0。首格为段首时按第 1 项换段号。阶梯先换到低段，再从末点开新顶段，使用 `MultiNative.flight_good`。其中 `Locked.heating` 对时刻作归纳，在模型内部用第 3 节的序数界即可，热填使用对应点的整个价格，没有逐系数更新。所用裁剪、提价只检查相等、先后、最大键与合法性。因而这些推理都保持有效。整个构造不使用固定维数的 `MultiSolve.game_exists` 或固定自然数叶组的上界。

## 5　把附件都藏在长行之后

取有 `Clear` 的标记 $s$，最后一条可见边为 $a\to p$，即使物理图 $S$ 在 $p$ 之后还有行也允许。要求 $a>0$ 是续段，$p$ 冷，二点标记分别为
$$
  (\Omega,b,A,0),\qquad (\Omega,b,A,1).
$$
此时 $a$ 也冷，因为紧随它的是蓝格。记 $h=|S|+1$，先追加三点行
$$
 H=(a,p,h)/1.
$$
对有序列表 $F=(Y_1,\ldots,Y_j)$，为每个 $Y_i$ 先在当前下一行 $v_i$ 写
$$
  V_i=(a,p,h,v_i)/2,
$$
再以 $*$ 接上 $Y_i$，即将其局部 0 置于 $v_i$。所得图记为 $E(s,F)$。假定整图可达，每个 $Y_i$ 可达且属于 $G$。$Y_i$ 可以为空，其根 $V_i$ 仍在。把 $H$ 加为 $s$ 后唯一的新可见点，取冷、续段、格 0。整张表仍存至 $E(s,F)$ 末尾，这种可见方式记为 $E^\circ$。

有如下三个几何事实。

**可见性。** 新点的父是 $p$。新行里任何 $<h$ 的引用都是 $a,p$ 之一。$Y_i$ 的所有引用均 $\ge v_i$，所以 [LeafRoute.refs 和 silent](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/LeafRoute.lean) 的原证明适用。按 `PanelTack/Route.Refs`，只查这些 $<h$ 的引用，并不要求把 $v_i$ 放到路上。任给同一顶段上严格较高的合法价格 $U$，可以把 $H$ 标为 $U$ 的格 0，得到 `Added`，并保持合法性。

**真实试验整组搬运。** `Gate.cut` 强制切点 $P$ 在可见路上，故 $P\le h$。对 $E^\circ$ 的任一合格询问，在旧标记 $s$ 上有 [MultiReceipt](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiReceipt.lean) 的接收结果 $t$，有 `Clear`。若 $P<h$ 用旧问答，若 $P=h$ 则直接由供应取得 $t$，如 [PanelTack/Receipt](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelTack/Receipt.lean)。$t$ 的末边为 $\phi(a)\to\phi(p)$，两点标记不变，仍是原格与续段。蓝格紧邻保证中间没有别的可见点，冷保证新末点正是 $\phi(p)$。物理前缀到 $\phi(h)$ 以前即为 $t$ 的底图。真实复制对后面每一行如下。

* 三点行的像是 $(\phi(a),\phi(p),\phi(h))/1$。每个 $V_i$ 变成 $(\phi(a),\phi(p),\phi(h),\phi(v_i))/2$，没有额外点。因 $\phi(h)$ 的父正是 $\phi(p)$，中央间隙空。这是 [LeafPlain.copy_leaf](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/LeafPlain.lean) 的计算，不要求这些 $V_i$ 紧邻。
* 从 $v_i$ 开始，整个 $Y_i$ 都落在高区。裸复制只作平移。星号 $z$ 的配对点仍在该附件，原 [chase 和 survives](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/030/lean/IBLP030.lean#L60-L78) 只访问严格大于配对点的位置。因此路径没有低于切点的点，旧星号全保留。此前其他行若已插点，统一重编号仍把整个附件和根作同一平移。
* 逐行扫 $Y_i$。若有星号 $z$，其路径非空，末点在本附件内且早于当前行。这由 [Marks.last_pos](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Marks.lean) 的同一不等式得到。该点的补全记录按归纳为空。故星号补全不改变当前行。步长为 1 时不问中央，其余行的中央父仍为本行切点，因为附件原已补完，且中央严格大于局部根，其行也已平移。中央间隙仍空。于是本行仍是一行，补全记录仍空。这个推理只要求本附件中记录为空，前缀的记录可以非空。

从而真实结果到原群末行的像，逐点恰为 $E(t,F)$。整张图仍可达，因为所取正是实际结果的物理前缀。这补充了 [LeafTransfer.copied](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/LeafTransfer.lean) 对连续叶子的论证。后续的 `copied_silent`、`cluster_step` 只读这些等式、可见点和接收结果，所以给出 $E^\circ(t,F)$ 作为本询问的应答，新标记仍为 $U$ 的格 0。

**用一个空附件的根作控制。** 以后一个 $V=(a,p,h,v)/2$ 为控制，前缀 $E^\circ(s,F_0)$ 可含任意已接附件。若含控制的整图可达，则 [LeafSupply](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/LeafSupply.lean) 的 `duet` 和 `supply` 都适用。逐项说明如下。控制的最小点是 $a$，切点是 $p$，父是 $h$，唯一移动的低可见点是 $a$，像是上一块的 $h$。$a$ 与 $h$ 都是续段格 0，$p$ 是格 1。$a$ 冷，故中间不要求星号；$h$ 冷，末端不用接热链。点 $a$ 以前的可见点固定。原标记在 $p,h$ 间没有别的可见点。由此前一个完整块的可见路和物理全表就给出本块需要的 `Supply`，其尖端是 $\phi(a)$。这是把 `LeafSupply.Plant.supply` 中的 `control_last` 和 `control_low` 代入，参数 $v$ 只要是整张物理表的下一行即可。前缀内隐藏的附件不参加可见路检查，仍必须全部留在物理供应中。

## 6　列表引理

设 $A$ 有余量 $\tau\ge\nu(F)$。在第 5 节条件下同时有

1. $E(s,F)\in G$。
2. 在段号 $\Omega$ 上给 $H$ 用任一严格较高的合法价格、格 0，$E^\circ(s,F)$ 有 `Clear`。

按 $\nu(F)$ 在 $K^L$ 内归纳，对本级的所有 $s,b,A,F$ 先证 1，再证 2。$F$ 为空时，1 就是 `Clear.three`。下面设它非空，分末附件 $Y$ 是否有行。

### 6.1　末附件有行

取整图的任一后继。若 $Y$ 局部末行切点为正，操作只替换它为 $Y[n]$。这是 [IBLPShift/Scan.Link.op_eq](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Scan.lean) 取基点等于前缀长度的情形，包括 $n=0,1$。新图仍可达，附件也可达且在 $G$，$r(Y[n])<r(Y)$ 使 $\nu$ 严格下降。

若局部末行切点为 0，则该末行是 $(0,N)/1$。整体切点为 $v$，是最后一个 $V$ 的点号。写 $Y^-=Y[0]$。$n=0$ 仅把末附件换为 $Y^-$。$n=1$ 把最后一项换为 $(Y^-,\varnothing)$。$n\ge2$ 则把最后一项换为恰 $n$ 份 $Y^-$。确实，整体末行 $(v,v+N)/1$ 裸复制时固定所有 $<v$ 的点，故复制出的 $V$ 仍在 $a,p,h$ 上。后面的每个 $Y^-$ 连根平移，三点至四点间的间隙和星号扫描按第 5 节原样。每个工作控制仍是前一份根到下一根的二点行。$[1]$ 恰裁到新根。包括 $N=1$ 时的空后缀，这些列表的 $\nu$ 都严格下降，因为
$$
 r(Y^-)<r(Y),\qquad \omega^{r(Y^-)}\cdot k<\omega^{r(Y)}
 \quad(0<k<\omega).
$$
于是每个后继都由归纳的 1 在 $G$，当前图也在 $G$。注意这里可以有任意多份兄弟，直接按兄弟数作归纳不能证明此步。

### 6.2　末附件为空

记 $F=F_0^\frown(\varnothing)$，此时 $\nu(F)=\nu(F_0)+1$，实际控制行就是最后一条 $V$。选 $\delta$ 使 $s$ 低并有第 4 节两项选择。按 (2) 取得 $C<A$，指定新末项为 $(\nu(F_0),\top)$。用 `LastPair.compress` 把 $a,p$ 同时降到 $C$ 的格 0 与格 1，得 $s_1$。底图与数码表不变，$a$ 以前的标记不变。按归纳的 2 给 $E^\circ(s_1,F_0)$ 的 $h$ 标回原价 $(b,A)$ 的格 0，得有 `Clear` 的 $d$。

要用 `Clear.single` 读取最后的 $V$，考虑任意已完成整块 $f$，其中有 `Clear` 并在每个原可见点的族底处保留 $d$ 的价格。零块即 $d$。第 5 节末项给出以 $f$ 的数码表作物理供应。按 [MultiLeafPoint](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiLeafPoint.lean) 的 `KeptBlock.end_single`，其尖端 $\phi(a)$ 是冷的续段格 0，标记正是 $(\Omega,b,A,0)$。$a$ 以前的点在 $\phi$ 下固定，其标记与 $s$ 相同。

不能假设整个 $f$ 低。用界 $(\Omega,b,A,1)$，$f$ 已满足 `Under`，故有 (3) 的见证。只指定 $a$ 以前的可见点和 $\phi(a)$ 使用 $s$ 的相应字段。这是一张低表。先按该表重选低见证，再用 `Single.compress` 把末点改到 $(\Omega,b,C,0)$。结果仍有 `Clear`，新末点严格低于 $d$ 上切点 $p$ 的 $(\Omega,b,C,1)$，且上述指定点变为 $d$ 所要求的所有低点。供应的数码表完全不变。于是得到第 4 节要求的合格询问。这正是 [MultiLeafCall](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiLeafCall.lean) 中只固定部分字段的理由。

用 `Clear.single` 得追加 $V$ 的整图在 $G$。该图与 $E(s,F)$ 物理上相同，故 1 成立。

### 6.3　恢复可见标记

现在本级所有情况都有 1。对固定 $F$、固定价格，取第 5 节所有满足条件的 $E^\circ$。它们都合法，物理图在 $G$。第 5 节已经把每次合格询问送回同类，旧的 $a,p$ 在新表中仍有原价，$F$ 逐项不变。因此第 4 节的不变量规则给出 2。所有量词只需走过已有的图码、$G$、$r$、时刻和标记表。此处绝不以尚未得到的本级 2 为 1 选供应。

## 7　整张表的启动和取严格号

用 `MultiPlatform.first_platform`，带号取 1，得到头两行的 `Clear`。0 是段首，1 是格 1，2 为冷续段格 0，标为 $(\Omega,1,A_*,0)$。以空中间串、$0,1,2$ 三点作 [MultiLanding.Platform.seat](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiLanding.lean)，再用 `MultiStair.Clear.add_stair` 加第三行 $(0,1,2,3)/2$，得到 $a=2,p=3$ 的末对，$p$ 冷、标为 $(\Omega,1,A_*,1)$，原点 2 的价不改。这正是 [MultiFitted.Platform.advance](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiFitted.lean) 加叶组以前的步骤。

用自然数归纳证明所有 $B^{[n]}\in G$。$n=0$ 为空图。对 $n+1$ 用单元素列表 $F=(B^{[n]})$，它的附件由归纳已在 $G$，且 $\nu(F)<\Lambda$。第 5 节的 $H$ 为第四行，$V$ 为第五行，$E(s,F)=B*B^{[n]}$。整图与附件的可达性都由 (1) 和取前缀得到。第 6 节给出下一项在 $G$。因此 $X$ 的每个一步结果都在 $G$，包括 $[1]$ 是 $B^{[2]}$ 的前缀，故 $X\in G$。这里用了同一份表和模型内的归纳，因而得到了关于 $X$ 自身的结论。

最后说明如何消去真算术并保留严格号。可用 [History 的森林和 BarePort 的消去法](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/BarePort.lean) 的同一思路。为使结论不依赖形式语言之间的缩写，以下单独给出树的办法。

取 $X$ 的有限下降历史树 $T$，以索引串为结点，每步只准从非空图展开，图可由串恢复。有效历史是本原递归条件，若用部分递归解释器也可给每一步附齐肯定计算记录，得到本原递归树。上面的证明使 $K^L$ 加真算术推出 $T$ 无实数编码的分支。取实际所用有限多条真算术句的合取 $\chi$，有 $K^L\vdash\chi\to\text{“}T\text{ 无分支”}$。

取一棵本原递归树 $C$ 使 $K^L$ 能证明有分支蕴含 $\chi$，而在标准数上 $C$ 确有一条分支。具体地，把固定的 $\chi$ 前束化，为每个存在数变量记录此前全称数变量各取值上的见证。结点为这些函数合并编号后的前 $n$ 个数。检查每组分量不超过 $n$ 且所需函数值均已给出的全称输入，代回无量词矩阵。要求所有较短前缀也通过，空根不查。分支给出所有见证，反向在标准数上按真句逐个取最小可行见证。

对等长直积树 $T\times C$ 取 Kleene–Brouwer 序，以真延长在前，各步的二元组按配对数递增。无效数码按自然序放在所有有效结点之前。根最大，比较全域本原递归。该树在 $K^L$ 内无分支，因为分支在第二投影给出 $\chi$，在第一投影给出反例。若有非空无最小元的数集，逐层取与该集合相交的最左子树，交集仍无最小元，数归纳给出分支。因而这份程序 $P$ 的良序性在 $K^L$ 可证。由 [KPLevels/KLower](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/KLower.lean) 和 [FirstSpectrum](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/FirstSpectrum.lean) 的同程序转移，$K$ 也证明它良序。

在外部标准数上固定 $C$ 的一条分支。和这条分支逐层配对，$T$ 保留全部延长。由原版 iBLP 基本列的共尾性，对底图的严格初段秩归纳，每个此类结点的严格前段至少是其图的秩。尤其
$$
 R(03011)\le\operatorname{rk}_P(\text{空根})<\operatorname{ot}(P)\le |K|_{\rm WO}.
$$
这里的程序只须覆盖该地址，不要求提供从所有 $K$ 可证良序回到这些图的翻译。

## 8　有限复核

在工作区根目录运行 `python -B papers/ard/decor.py`。该[脚本](decor.py)直接调用 [iblp_original.py](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/code/iblp_original.py)，同时检查步长、点列和星号。[固定测试](decor-results.json)有 16 个地址检查、769 个局部正切点、78 个局部根切点、156 个在 $h$ 或更早处的切点，另核对 130 个由末 $V$ 触发的整块搬运，后者共搬运隐藏行 1,310 条、星号 950 处。该检验针对物理接缝和星号约定，模型内部换价及归纳不依赖测试。

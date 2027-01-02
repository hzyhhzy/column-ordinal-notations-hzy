# 03011 在普通 e0MN 中的短上界

**新推导，纸面证明。** 设 $\rho$ 为 NER 默认基本列下的普通 e0MN 初段序型，$R$ 为原版 iBLP 的初段序型。记
$$
 Z_h=()(1:T_h),\qquad T_0=1,\quad T_{h+1}=\omega^{T_h},\qquad
 W=()(1:\omega^\omega)(2:\omega^\omega+\omega).
$$
以下把 [B-axis](B-axis.md) 的上界降低到
$$
 \boxed{R(03011)<\rho(W)<\rho(Z_3[2])<\rho(Z_3)}.                 \tag{1}
$$
核心是把同一个序数名的多种系数放进隔开的相邻列。这样可以把任意长、指数严格递减的价格串写进 $\omega^\omega$ 以下。末尾的 $+\omega$ 用来承担其上的静态费用。

## 1　收窄要编译的理论

采用[带串的辅助演算](e0-compiler.md)，只用 [B-axis](B-axis.md) 的 $D,Q$ 两个递归符号，作如下三处限制。

1. $D$ 的合法键只取 $k(y)=(y,y,0,\varnothing,0)$。$Q$ 的键 $t=(a,u,b,A,i)$ 仍按原规定，另要求串 $A$ 中所有指数 $\tau$ 都不超过 $a$。$u$ 和各普通系数不受此额外限制。
2. 用两个符号各自的合法性、在先性原子。在先性要求两个键都对本符号合法。每个公共定义、守卫和本地查询均使用被调用符号的测试。
3. $O$ 归纳只取公式中不出现 $Q$ 查询的实例。实数概括、数归纳、数到 $O$ 的取界仍用全部公式。数归纳也可用实数概括和原有的集合归纳句。

[B-axis](B-axis.md) 的模型证明在这些条件下给出同一个 $P$ 的实数归纳句。核对如下。

- $D$ 所求的最小秩只在 $D$ 已定义以后求，检验和求最小的公式不含 $Q$。其余 $O$ 归纳若用于 $D$ 的参数或同构不变性，也不出现 $Q$。
- 在整个辅助语言里对 $\mathcal D$ 作可定义归纳，使用代表图的孩子、实数概括和图的良基性，见 B-axis 第 1 节。需要取含 $Q$ 公式的最小序数时，所取的是 $\mathcal D$ 的元素。迭代取界、有限表打包使用数归纳。故 B-axis 第 2 至 5 节没有在 $O$ 上对含 $Q$ 的公式作归纳。
- Tall 情形把首字母固定为 $a_0=j(\Lambda)$ 即可，所有查询都沿用它。因为 $\tau\le\Lambda$，新加的约束自动满足。First 情形直接在 $L$ 内分离和拼合。
- 秩移出的最后一步须排除一个带实数参数的下降分支。若原分支存在，则其各个 $r$ 值在 $\mathcal D$，且严格下降。用 $\mathcal D$ 的可定义归纳取此范围的最小值便得矛盾。此步也可直接对 $j\circ r$ 的值域取最小，它的定义只用该分支、$r$ 及 $D$。

对这三个限制使用一阶完备性，得到一份有限反驳。含 $Q$ 的数归纳可在反驳中先改写成实数概括和集合归纳的应用。以下只证明这份反驳可以在 (1) 给出的界内编译。

## 2　新价格

使用[正图反射](e0-fair.md)第 6 节的两种变体。选列号 $d(x)>8$，相邻选列间距至少为 7。记 $N_x=d(x)+1$。表中所有价格按表序依次升高，同类内部按指定字母或键再按槽点 $z$ 比较。$P_0$ 代表不含 $Q$ 查询的公共公式，$P_1$ 代表其余公共公式。

|类|实际用途|编码|
|---|---|---|
|常数|准备分隔点|$3,4,5,6$|
|$L_0(z)$|原子真值、成员关系|$N_z$|
|$D(y,z)$|$D$ 的查询和本地复合式|$\omega^2 N_y+\omega N_z+3$|
|$L_1(z)$|$P_0$ 的公共复合式|$\omega^3+\omega N_z+3$|
|$F(y,z)$|$O$ 归纳的单名费|$\omega^4+\omega^2 N_y+\omega N_z+3$|
|$Q(t,z)$|$Q$ 的查询和本地复合式|下式|
|$H(z)$|$P_1$ 的公共复合式、全部保护价、两个外层预算|$\omega^\omega+N_z$|

令 $A=((\tau_1,c_1),\ldots,(\tau_k,c_k))$。表中 $Q(t,z)$ 取
$$
 \omega^{N_a+5}
 +\begin{cases}
 \omega^{N_a+4} &u=\top,\\
 \omega^{N_a+3}N_u &u\ne\top
 \end{cases}
 +\omega^{N_a+2}(b+1)
 +\sum_{l=1}^k
  \begin{cases}
   \omega^{N_{\tau_l}+1}&c_l=\top,\\
   \omega^{N_{\tau_l}}N_{c_l}&c_l\ne\top
  \end{cases}
 +\omega^2(i+1)+\omega N_z+3.                                \tag{2}
$$
$Q$ 的合法性保证 $\tau_l\le a$，所以串首项的指数严格低于带 $b$ 的指数。两个不同 $\tau$ 的间距足以隔开顶系数标志。真前缀在式 (2) 中直接跳到指数 2，正确地小于所有非空延续。首项、段号 $u$、带、串、格和槽点按所需次序比较。用到的非常数系数全是某个 $d(x)+j$，$1\le j\le6$，包括指数内的系数。故价格严格保序，且每步切点搬运都与重命名精确交换。词长无固定上限，但每个有限字母集只有有限多个价格。

## 3　起点与锚点

$Z_3[2]$ 的后两列为 $(1:\omega^\omega),(2:\omega^{\omega^2})$。目标行 $\omega^\omega+\omega$ 是 2-正规的。用正图反射第 2 节的暴露引理，可把末列降到 $(2:\omega^\omega+\omega)$。这里供体的最高行严格小于目标，故每次 down 都是相邻控制的真实 $[1]$，直至得到 $W$。这证明了 (1) 的后两处严格号。

$W[N]$ 在第 $j+1$ 列有 $(j:\omega^\omega+j)$，$2\le j\le N+1$。因为模板的高行 $\omega^\omega+\omega$ 在复制时固定，且供体各行严格更小，这里没有其他继承行。

初始正图取三个点 $s<p<E$，两条边
$$
 R_6(s,p),\qquad R_{H(s)}(p,E),
$$
并取适用的降价闭包。可令 $d(s)=9,d(p)=16,d(E)=23$，末前列 $S=25$，在 $W[24]$ 标记 $E$。从第 16 列到第 23 列的每一条相邻边都有行至少 $\omega^\omega+16>H(s)$，故该初始图有完整表示。取 $p\to E$ 为备用支付，无须空支持最高价。所有后续图点仍在 $E$ 以前，秩论证给出
$$
 \operatorname{otp}X\le\rho(W[24])+1\le\rho(W[25])<\rho(W).      \tag{3}
$$

在 $s\to p$ 上反射单点及其到 $p$ 的价格 5，得 $s_2<s$，有 $R_5(s_2,s)$。再依次降价反射得 $s_0<s_1<s_2$，有 $R_4(s_1,s_2)$ 与 $R_3(s_0,s_1)$。分别在 $s_0,s_1,s_2$ 的这三条出边上反射低点和控制点，可得三列严格递增锚点
$$
 z_n<s_0<z'_m<s_1<z''_l<s_2<s \qquad(n,m,l\in\mathbb N).
$$
第一列起点可反射单点得到。第二列从 $s_0$ 以上开始，第三列从 $s_1$ 以上开始。每次把前一个已取点固定。分隔点取 $s$，全部锚点都在分隔点以前，任一有限批均可按原证明临时冻结。

## 4　编译的检查

保留[带串辅助演算](e0-compiler.md)的世界、合同、分配和计数。改动逐项如下。所引 Lean 文件在 [Gap](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap) 下。

**合法性与动态计价。** 对签名中每个符号都指定合法键子域，子域对严格递增换名保持且反映。定义合法性及在先性的两套公理仍为测试公式。对应 [CompGuardAtom](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompGuardAtom.lean)，本地模式 $i$ 下，同符号调用的条件改成“对 $i$ 合法且严格在先”。对于较早的 $j$，只测对 $j$ 合法，在公共和本地两边一样。非法调用直接给假位。[CompRecursion](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompRecursion.lean) 中 publicBody 检查当前 $i$ 的合法性。wrap 从正的合法性原子得到这一点，unwrap 从正查询得到同一点。不会在非法键上要求动态计价的单调性。需要给非法模式任意补值时可给常数 3。

动态价中 $z$ 仍是键的最大普通字母的一行上的槽，$F(y,z)$ 用 $y$ 的行。各槽的价格随槽号严格增加，早键的全部槽均比晚键的全部槽便宜。本地模式的 [private_lt](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompLocalPrice.lean) 按当前键的深度下降、同符号降键、$D$ 在 $Q$ 之前、真值位比二者都低这四种情形即得。$F$ 的支持、重命名、较低序数名的全部槽比原名的任一槽便宜，以及正槽适于某点推出 $y$ 早于该点，均保持。

**静态计价。** 数预算取 $H(z'_n)$，序数预算取 $H(z''_n)$。其余静态计价一律用第一列 $z_n$，含保护价。所有 $n$ 按原式取值。由第 3 节的锚点次序，每个标签的费用和每个保护价都严格低于任一数预算，数预算又都严格低于任一序数预算。启动所需的序数预算由 $R_{H(s)}(p,E)$ 降价即可。所有静态支持早于 $s$，故在新增锚点、保留已有标签及安装新标签时，使用具体的那一列锚点，仍会在控制点以前被固定。若同时需要两项就把二者一同加入有限环境。[CompFit](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFit.lean) 的 extra 仍只需给实际标签添加第一列的一个锚点。

公共复合式按语法是否含 $Q$ 查询选 $L_1$ 或 $H$。这个分类与名字赋值、搬运无关。正负费用仍由 $4\,\mathrm{depth}+\mathrm{tick}$ 给出，保护价一律取 $H(z_{4\,\mathrm{depth}+2})$。所有公共标签都严格低于自己的保护价。还需检查 [CompDispatch.invoke](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompDispatch.lean) 及 [CompDischarge.discharge](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompDischarge.lean) 的子式支付。若母式属 $P_0$，每个子式仍属 $P_0$，其直接原子至多为 $D$ 查询，复合子式按深度严格降价。若母式属 $P_1$，直接原子至多为 $Q$ 查询。复合子式或降到 $L_1$，或在 $H$ 内按深度降低。这里仅对真实子式使用此推理。原代码中对任意较小深度公式的中间断言相应改为对子式的断言。代入全称变量只写入环境，不改变分类。标签相同而忽略未用环境槽时，语法和分类也相同。

**较低的单名费。** 这是必须单独检查的改动。现在 $F$ 只严格高于全部 $P_0$ 公共标签的收费，未承诺高于 $Q$。在 [CompDebit](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompDebit.lean) 和 [CompOrd](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompOrd.lean) 内作以下限制。

- Path.val 只要求传送 $P_0$ 公式的公共合同。名字的活性及 Path 的复合不变。对单名费下的 Flow，用 [CompMove.Flow.transport](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompMove.lean) 及严格价差取得此版本的 Path。任一数预算或序数预算下仍有全部公式的传送。
- Debit.create 只安装真位 unit 或 $P_0$ 的公共标签。[CompAlloc.Spawn.install](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompAlloc.lean) 里“至少第 $r+2$ 带”仅用于推出新标签严格便宜，现在直接用新标签的价差。对 unit 的传送同样直接用 transport。较低的单名费仍由 [CompFee](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFee.lean) 的具体分配和余款步骤取得，不要求支付任何保护价。
- 在 Debit.build、opened、arrow、inst 中只使用 $P_0$ 公式。子式、改名、实例化、前件与后件都保持这一类。可能代入由含 $Q$ 公式登记的实数，此时成员原子仍按 $L_0$ 收费。正原子的检验引用登记材料由合同自身的未来检验负责，传送时只搬该成员合同。具体地，Flow.transport 通过当前合同的支持、边和未来复合实现，不需要从本次预算再支付登记保护价。Debit.build 对正原子没有安装分支。
- $O$ 归纳的公式 $p$ 按第 1 节限制属于 $P_0$。加入序数名相等、在先、蕴涵及全称组成的 ante、post、progress 都是 $P_0$。故同名分支和降名分支只用到上述受限计费，降名重置仍严格便宜。循环入口从序数预算支付第一笔单名费，循环的矛盾直接给出赢，无需向入口返回全体公式的 Path。

其余公理和有限反驳的安装在数、序数预算下仍能传送全部公共合同，保护价也在其下。故与原编译相同，得到在 $X$ 上的挑战机，$\operatorname{ot}(P)\le\operatorname{otp}X$。合用 [B-axis](B-axis.md) 结尾的 $R(03011)\le\operatorname{rk}_P(\mathrm{root})$ 和 (3) 即得 (1)。

还可把 (1) 的第一个严格上界写成 $\rho(W[24])$。在 $P$ 的根之后再加一个新最大元，例如给所有旧码加一，码 0 作最大元。该序仍有同一实数归纳证明，序型至少 $R(03011)+2$，编译后的上界仍是 (3)。因此
$$
 R(03011)<\rho(W[24]).
$$

## 5　有限复核

使用 Node 24 执行 `node --disable-warning=ExperimentalWarning papers/ard/e0-short.cjs`。脚本借用 [e0-fair.cjs](e0-fair.cjs) 载入 NER 的真实基本列。见[运行记录](e0-short-results.json)。

- 从 $Z_3[2]$ 到 $W$ 恰作 26 次 $[1]$。核对 $W[25][0]=W[24]$ 和初始图的所有相邻行。
- 三个字母上的 12,019 个全价逐个验证严格递增，三个切点共 36,057 次按 NER 系数移动规则核对重命名。
- 从同一初始图作 36 轮，共 238 笔支付，121 笔使用内部右端，75 笔支付第 (2) 式，七类全覆盖。核对 16,782 条正原子和 108 次标记重置。随机测试只保留部分可要求的降价原子。除了上面的 26 步，巨大行的暴露使用[正图反射](e0-fair.md)第 2 节的已证宏。此项测试不覆盖辅助演算。

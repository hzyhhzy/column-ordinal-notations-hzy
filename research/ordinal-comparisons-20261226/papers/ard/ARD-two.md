# ARD2 的两个带与两个字母

**新推导，纸面证明。** 沿用[主文](README.md)、[正图下界](ARD-bands.md) 和 [IBLP](IBLP.md) 的记号。令 $B_4=[][(1,0,0)]$，其 ARD2 计数是 $(1,4)$。这里 $G_d$ 表示相应理论的 WO 上确界。得到
$$
 \boxed{\begin{aligned}
 b_2<G_1&<\rho_{\mathrm{ARD2}}(B_4)<\lim(\mathrm{ARD2}),\\
 \mu(2,1)&<\lim(\mathrm{ARD2})<\mu(2,2)
   <R(F_2[10])<R(F_2),\\
 \lim(\mathrm{ARD2})&< b_3=\rho_{\omega\text{-Y}}(1,5)\le R(F_2).
 \end{aligned}}                                                   \tag{1}
$$
$F_2=030111[2]$。因此这里的下界是原版 iBLP 的 $R(02)=b_2$ 以上，强于把 ARD2 和整个弱 $\omega$-Y 比较。另见[混合时钟](G-mixed.md)对 $G_1\le\mu(2,1)$ 的推导。

第 1 节只用现有辅助演算的结论，已可把 [ARD2 的 $G_2$ 上界](README.md) 降到 $\mu(2,8)$。第 2 节以更紧的计价降到 $\mu(2,2)$。第 3 节反向在 ARD2 的初段中编译 $G_1$。给出各处改动，以区分新证明和已有 Lean 定理。

## 1　把虚端点的双 SELF 时钟放入原来的双名演算

采用 [AuxTheory](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTheory.lean) 的原始三类语言，键长是 2，即其零基下标 $K=1$。取三个递归符号 $D,Q_1,Q_2$。普通参数的槽数取足够大的固定有限值。无需有限字串种类。

### 1.1　模型中的序数

在任一等号已正规化的模型中，用 [B-axis 第 1 至 3 节](B-axis.md) 的 $D$、数码良基图商 $H$、$M=HC^L$、$\mathcal D=\operatorname{Ord}^M$ 及严格保序的 $j:\mathcal D\to O$。$D$ 的键取对角 $(y,y)$，递归方程为 B-axis 第 1 节的方程。非对角定义为假。上述三节中关于 $H,M,\mathcal D$、$j$、可定义归纳和可定义取界的各项推理都没有使用字串种类或长度不定的递归键。在本节的 Tall 情形量化所有带参数的三类语言公式，First 情形仍在 $L$ 内工作。

同[主文第 2 节](README.md)，对每个实端点 $b\in\mathcal D$ 在 $M$ 内取到 $b$ 为止的表。这是一份 $M$ 内的一阶定义。只剩一个虚端点 $\Omega$。候选的 $x$、普通坐标、内部有限图、标签串均是 $M$ 的元素。$\Omega$ 在键里以特殊数标志表示。定义 $R_\Omega(K,T,x)$ 如主文，$P=(K,T)$ 按字典序。所有输入的端点查询都先检验 $P'<P$，才读 $R_\Omega(P',x')$。

### 1.2　Tall 情形的实际时钟

对于 $K\in\mathcal D$ 及 $T\in\mathcal D\cup\{\Omega\}$，在 $Q_1$ 内用下列两个普通序数名作键。
$$
 \theta(K,T)=
 \begin{cases}
    (j(2\cdot K),\,j(2\cdot K+T))&T<\Omega,\\
    (j(2\cdot K+1),\,j(2\cdot K+1))&T=\Omega .
 \end{cases}                                                     \tag{2}
$$
这里是序数算术，$2\cdot K$ 指 $K$ 份 2。运算均在 $M$ 内，两个可数序数的和仍在 $\mathcal D$。因 $2\cdot K\le 2\cdot K+T$，键非降。固定 $K$ 时，$T\mapsto 2\cdot K+T$ 严格递增。第二坐标可以大于 $j(2\cdot K+1)$，改用顶根时第一坐标已经升高。$2\cdot K+1<2\cdot(K+1)$ 又使得下一行的任何键都更高。因此 (2) 严格保序且单射。

$K=\Omega,T<\Omega$ 的各行放在 $Q_2$，键取 $(j(T),j(T))$。$Q_2$ 可任意调用 $Q_1$。最后 $(\Omega,\Omega)$ 仅用一次定义式展开，读 $Q_1,Q_2$ 即可。不存在对此末行的递归调用。

为说明 (2) 确实是允许的语法，令 $Q_i$ 的普通实数参数 $w$ 为候选 $x$ 的一个码，在两个符号上用相同方式读取。右端先量化 $M$ 对象的代表，通过 $D$ 及 $M$ 中的序数算术检查当前键与 $K,T$ 的对应式，若无对应值或 $w$ 不是合格码则置假。有对应值时用 $x$ 展开主文的定义，实际查询以存在量词取早键的两槽及代表码，再调用相应原子。对同符号调用，原守卫检验的正是严格更早的非降键，故不会排除所需的查询。代表码只经所代表的对象读取，输出不依赖其选取。右端都是固定的有限公式。按 [AuxTheory](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTheory.lean) 的槽约定，保留首两个序数变量给键，所有其他束缚变量换用新名字。对未用的固定参数可传原来一批值，方程不依赖它们。

在编译器中用反射和搬运的是两个**已读出的普通序数名**。式 (2) 只在一阶模型证明中使用，不要求任意物理重命名保持序数加法或 $j$ 的值。闭合点论证按原始的 $K,T$ 和标签取界，也不对这两个名另设截断要求。若希望小参数的算术结果也落在小段里，主文的闭合函数可以再要求 $h(u)>2\cdot u+u+1$，仍只在 $\mathcal D$ 取严格界。

### 1.3　First 情形和取最小元

First 时 $\Omega$ 为 $L$ 中的集合，$M=L_\Omega$ 也是 $L$ 中的集合。完整地址和候选真位均可编码成 $M$ 的元素。直接按 [B-axis 第 4 节](B-axis.md) 的拼合论证在 $L$ 内分离出一份全部 $R_\Omega$。即对截到任一地址的局部解，在重叠部分取首次分歧可知一致。在 $M$ 中分离出某个解在其覆盖地址上判真的真位码。若存在最早无解地址，由已分离的旧真位和定义式再分离一次就能添加该行。这只用了含 $L$ 量词的分离。

现在在两种情形下照主文第 3 节取好点。把所需的两类请求按数枚举，取见证所需的最小高度，再用 B-axis 第 3 节的可定义取界。迭代轨道及闭合的证明和 B-axis 第 5 节相同。控制键的首差归纳改用 $\mathcal D$ 的可定义归纳。于是主文第 3、4 节的表示和单步下降同时成立，可对全部内部宽度取好点串。

令 $P$ 是主文第 5 节带有一个额外最大点、用脚本表示全部标准生成式的本原递归全序。每个非空图的最小末标签 $\nu(D)\in\mathcal D$，以及空图的 0，只用实端点表确定。主文的可比性证明给出不同图在正式列序下对应严格递增的值。First 情形先在 $L$ 内完成这些推理，所得关于每个内部自然数码的 $\nu$ 都由同一个 $M$ 读出。在外层，任意非空码集有最小值，先按 $j\circ\nu$ 取最小，再按自然数打破并列。因而 $P$ 的实数归纳句在任一辅助模型内成立。即使 First 情形的外层实数更多也不妨碍这一步。

### 1.4　现有编译器给出的八带界

原程序语法及数的真算术保证 $P$ 的读法在内部自然数上正确，见[主文第 5 节](README.md)。由 [AuxComplete](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxComplete.lean) 有有限反驳。使用 [CompCompiler](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompCompiler.lean) 的 setup 和 start，$r=3$ 个递归符号需 $r+5=8$ 带。取 [minimum](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO/Minimum.lean) 的最小双名八带模型，在同一个载体上用 [Saturation.saturated](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Saturation.lean) 的强关系。由 [Challenge.Machine.bound](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Challenge.lean)，
$$
 \lim(\mathrm{ARD2})+1\le\operatorname{ot}(P)\le\mu(2,8).
$$
这一步没有调整编译器的计价。

## 2　把八带降到两带

这里在同一模型证明中把 $D,Q_2$ 的合法键限制为对角，$Q_1$ 的合法键仍为任意非降双名。按[短上界第 1、4 节](e0-short.md)对每个符号分别规定合法性和在先性。第 1 节在所有查询处使用的都是这些合法键。仍可用所有 $O$ 归纳实例。

取同一 [minimum](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO/Minimum.lean) 意义下的双名**两带**最小模型，在其上取强关系。需要有限多个严格递增的前置锚点 $e_0<\cdots<e_5$ 及一列严格递增的静态锚点 $z_0,z_1,\ldots$，满足 $e_5<z_0$，全都严格小于分隔点 $s<p$。由 [Anchors.frame](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Anchors.lean) 的 $m=0$ 情形，把所给无穷锚点序列的前六项分出即可。

沿用 [CompPrice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompPrice.lean) 的深度、宽度和格号。$s_w(y,n)$ 简写为世界 $w$ 的第 $y$ 行上第 $\min(n,\mathrm{width})$ 槽。按表中次序，把每笔实际收费映为带、第一坐标、第二坐标。

|用途|带|第一坐标|第二坐标|
|---|---|---|---|
|一般真值位和成员原子|0|$e_0$|$z_n$|
|$D$ 的对角键 $(y,y)$|0|$e_1$|$s_w(y,n)$|
|$Q_1$ 的非降键 $(u,v)$|0|$u$|$s_w(v,n)$|
|$Q_2$ 的对角键 $(y,y)$|1|$e_0$|$s_w(y,n)$|
|公共复合式及保护价|1|$e_1$|$z_n$|
|$O$ 归纳的单名费|1|$e_2$|$s_w(y,n)$|
|数预算|1|$e_3$|$z_n$|
|序数预算|1|$e_4$|$z_n$|

所有活序数名都严格大于 $s$。因此列在同一带的不同行依表序严格升高。$Q_1$ 的第一坐标至多等于 $v$，$v$ 是自己的第零槽。其余第一坐标都在所需的第二坐标以前，故每个键确实非降。

以下核对替换计价所需的条件。与[带串编译第 2、3 节](e0-compiler.md)相比，这里没有新种类。

- 在初始世界额外放入 $e_0,\ldots,e_5$，在后续所有世界继续保留，所有嵌入固定这六点。它们在分隔点以前。取截断、反射、扩张、叠加、备用点、未来和未来复合都可保留这一要求。具体地，每次反射的控制点是高于 $s$ 的 Site，故旧锚点都固定。每次截到 Site 以下的点集仍包含这六点。给任意未来的量化也只用保留它们的未来。需要 $z_n$ 时仍按原程序临时激活。
- 每一笔动态价都在历史的相应截点以前受支持，嵌入携带整行槽，重算即为搬运。静态价固定。若在不超过当前位置的映射下重命名，价格不增。同一动态键上槽号在宽度内增大严格涨价。严格更早的 $Q_1$ 键，用第一坐标差或两行槽严格分离即可。对角键的先后只用槽行分离。单名费只需支持 $e_2$ 和相应槽。正槽适于某个位置推出原名严格早于该位置。
- 每个实际公式的费用低于单名费及两个外层预算。公共标签低于自己的保护价。本地自调用、较早符号调用以及子式费用按原证明严格下降。参见 [CompLocalPrice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompLocalPrice.lean)、[CompDebit](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompDebit.lean)。原先以带号推出价差的地方，按此表的先后推出同一价差。尤其 Flow.all、Spawn.install 只需具体的合格标签和当前费用之间的价差。未获合法性或活性条件的模式不参加上述比较。

这些条件给出相同的安装、合同搬运和取界。守卫所需的合法性、在先性仍只是一阶真值位，由键的相等和顺序检验。初始边可付表中的全部序数预算。于是有
$$
 \lim(\mathrm{ARD2})+1\le\operatorname{ot}(P)\le\mu(2,2).
$$
[IBLP 第 10 节](IBLP.md) 取 $K=2,r=1$ 得 $\mu(2,2)<R(F_2[10])$。由同节的 $b_3=\sup_r\mu(2,r+1)$ 及 [mu_strict](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO/Minimum.lean) 也有 $\mu(2,2)<b_3$。这就给出 (1) 中的上界。下界 $\mu(2,1)$ 见[正图下界第 4 节](ARD-bands.md)。

## 3　$G_1$ 的全部 WO 谱可在一个 ARD2 初段内编译

此处核对 $G_1$ 的上游解释实际需要哪些公式。保留 [AuxTheory](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTheory.lean) 的三类语言，仍用双名键。由 [Exact](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Exact.lean) 的 Schedule.process、Schedule.elementary、Schedule.promotes 和 [SetTreeInterpret](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeInterpret.lean) 的 interpret，外部维数 1 即内部下标 0 用一份固定的双符号签名。见 [AuxEquation](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxEquation.lean) 的 Script.laws 和 [AuxJoint](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxJoint.lean) 的 signature。第一个符号 $D$ 是 Ranking.body，第二个 $Q$ 是整份脚本。做两处限制。

**只用 $D$ 的对角递归。** [AuxRank](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxRank.lean) 的 pred 中所有自调用都在对角 $(b,b)$。保留这部分的合法性，其他键在本符号一律非法。若需要原来的全域符号，作定义扩张。在原来的合法键 $(u,v)$ 上，令
$$
 \widetilde D((u,v),X,x,d)
 \ \longleftrightarrow\
 \forall y\,\big(y<_{X}x\ \to\
 \exists b\,[(b,b)<_{\rm lex}(u,v)\land D((b,b),X,y,d)]\big).
$$
非法键置假。$d$ 是占位参数。对角处与原来的 $D$ 一致，故这就是全域定义方程。把原脚本中每处 $D$ 查询换成此式，换名避免变量捕获。对 $Q$ 的守卫不变，因替换式不含 $Q$。因此任一修改后的模型有原签名的定义扩张。所有原来的概括和取界实例用展开后的公式即可。原始非降键、在先原子仍可按原义读，$D$ 的专用合法性测试只用于它的递归守卫。

**只对不含 $Q$ 的公式用 $O$ 归纳。** 在上游，第一个进入 $O$ 归纳的接口是 [AuxOrdinal](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxOrdinal.lean) 的 Good.ordInd 和由此所得 Good.least。其在解释中的调用是 [AuxRankTotal.minimum](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxRankTotal.lean#L62-L67) 对 pred 求最小，实际归纳公式是该谓词的否定，只含 $D$。该处的 total 先用内部数码图的归纳、实数概括及取界。其后对图和集合对象的归纳用 [AuxSets.Class.induct](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxSets.lean) 的 SetTree.induction 或相应集合论背景。时钟的严格性用 [AuxClock](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxClock.lean) 的保序秩，时钟上的相应行直接按 [AuxRecursor](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxRecursor.lean) 的 equation 读出，不对 $O$ 上的 $Q$ 真值归纳。其他所用 Good 的性质是算术、分离所需的概括、取界、次序、递归方程。故把 Good.sat 改成只要求这些公理及受限的归纳实例，同一解释证明仍给出每个模型内的 $G_1$ 模型和 RankTransfer.Placement。这里是在检查上游证明的假设使用，不把受限签名当成已经通过原定理声明的 Good。

因此对 $G_1$ 任何已证的声明域良序 $A$，按 [AuxTransfer](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTransfer.lean) 中 Interprets.valid 及 transfer 的推理，其全数域呈示 $A.\mathrm{full}$ 的实数归纳句在这个受限演算内有有限反驳。以下的反射良序 $X$ 对所有 $A$ 相同。

取[正图下界第 5 节](ARD-bands.md) 中的 $s,p,E$。由 $s\to p$ 的价格 $(0,6)$ 依次用 $(0,5),(0,4),(0,3)$ 反射，得到[短上界第 3 节](e0-short.md) 的三列锚点 $z_n,z'_n,z''_n<s$。使用如下价格，表中 $s_w$ 与第 2 节相同，普通字母直接写原点名。

|用途|价|
|---|---|
|真值及成员位|$(1,z_n)$|
|$D$ 的对角查询和本地复合式|$(2,s_w(y,n))$|
|不含 $Q$ 的公共复合式|$(3,z_n)$|
|$O$ 归纳的单名费|$(4,s_w(y,n))$|
|$Q$ 的非降键 $(u,v)$|$(u,s_w(v,n))$|
|含 $Q$ 的公共复合式和所有保护价|$(\top,z_n)$|
|数预算|$(\top,z'_n)$|
|序数预算|$(\top,z''_n)$|

这一次允许第一坐标为顶而第二坐标为普通字母。低价常数是图语言里的常数。各价格类严格分离，$Q$ 的槽次序同第 2 节。其余核对与[短上界第 4 节](e0-short.md)相同。尤其单名费只用于不含 $Q$ 的公共标签。在初始边 $p\to E$ 上，$(\top,s)$ 严格高于每个序数预算，且预算适于 $p$。所以每个 $A.\mathrm{full}$ 都可在 $X$ 上建立挑战机。于是
$$
 G_1=\sup_A \operatorname{ot}(A)
 \le \operatorname{otp}X
 \le \rho_{\mathrm{ARD2}}(B_4[14])+1<\rho_{\mathrm{ARD2}}(B_4).
$$
加上 [GOne.seed_lt_G1](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/GOne.lean) 得 (1) 的第一行。

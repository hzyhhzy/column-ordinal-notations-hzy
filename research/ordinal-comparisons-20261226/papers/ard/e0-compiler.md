# 允许有限序数字串的辅助演算与普通 e0MN

这是纸面推广，未把新类型和新价格写入 Lean。依赖 [WO-PTO-Lean 的 Gap 目录](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap)，下文方括号链接均指该目录的文件。最后只需 [Challenge.Machine.bound](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Challenge.lean)，不使用该仓库把有限维价格嵌入某个 $\omega$-Y 种子的结论。

## 1　演算与结论

取 [AuxTheory](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTheory.lean) 的自然数 $N$、实数 $R$、序数名 $O$，新增一种对象 $V$，表示有限个 $O$ 的串。实数只通过成员关系和签名参数使用，实数之间没有原子等号。自然数和序数名各有相等原子，串也有。沿用自然数真算术、数归纳、$O$ 上的严格线序和无最大值、实数概括、$O$ 归纳及界公理
$$
 (\forall n\in N\ \exists x\in O\ P(n,x))\ \longrightarrow\
 \exists y\in O\ \forall n\in N\ \exists x<y\ P(n,x).
$$
概括、归纳、取界均准用扩充语言及参数。数归纳也可由原有的集合归纳句和概括得到。加上各等号的等价及同余律，实数参数按原演算要求用同一个名字。

**串公理。** 用 $L(w,n)$ 表长度，$I(w,i,x)$ 表零基第 $i$ 项。

- 每串有唯一长度。给定长度 $n$，每个 $i<n$ 有唯一坐标，$i\ge n$ 没有坐标。
- 相同长度、逐项相等的串相等。
- 存在长零串。对任意 $w,x$，存在在 $w$ 后接 $x$ 的串。这里用长度和坐标展开右端性质。

在任一模型内均可用数归纳打包由公式给定的内部有限序列，长短和各项都按该模型理解。打包时使用总图的单值性和追加公理，不假定含有所有外部序列。

**时钟。** 用一个固定有限签名，每个符号有固定多个各类普通参数，另有键
$$
 t=(a,u,b,A,i),\quad
 A=((\tau_1,c_1),\ldots,(\tau_k,c_k)).
$$
$a\in O$ 是必有的首字母。$u\in O\cup\{\top\}$，$b,i\in\{0,1,2\}$。$\tau_j$ 为严格递减的普通 $O$ 字母。$c_j$ 为普通字母，只有最后一个可为 $\top$。可用空串。依显示次序比较，真前缀较小。用两个 $V$ 分别存指数串和真系数串，后一个串比前一个少一项就表示末项为 $\top$。$u$ 另用一个数标志表示是否为顶，若为顶则其普通槽强制等于 $a$。有限标志、带和格都用数槽，非法取值使键非法。如此合法键编码唯一。

用两个原子表示合法性和严格在先性，其定义公理展开为上述长度、坐标、数及序数比较。两个键合法时在先性是严格字典序，第一键非法时为假，第二键非法时也可统一规定为假。非空有限签名内符号依次编号 $0,\ldots,r-1$。定义公理为
$$
 P_j(t,p)\ \longleftrightarrow\
  t\text{ 合法}\ \land\ B_j(t,p)[\text{过去}].
$$
$B_j$ 是任意固定有限公式，允许出现较早符号和自己。自调用要用合法、严格小于当前键的守卫，较早符号只受自身定义约束。键槽在本体内不得被捕获，必要时换名。上述守卫与 [AuxTheory](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTheory.lean) 的区别只是换了键。

**命题。** 对自然数上给定的本原递归全序 $P$，若以上演算推出该序的实数归纳句，则 $P$ 良序，且
$$
 \operatorname{ot}(P)<\rho_{\rm e0MN}(Z_3).
$$
这里 $Z_3$ 及直接极限的定义见[正图反射下界](e0-fair.md)。不要求发生递归的串长在演算外有统一有限界。

## 2　有限反驳和价格

从语义有效性到有限反驳可直接用多种类一阶完备性。若沿用 [AuxComplete](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxComplete.lean)，饱和有限有符号公式集时，对新种类也提供可数无穷名字，正全称在每个名字上实例化，负全称用一个此前未出现的名字。取各原子最终符号给出名字模型，公式归纳验证，其后对三种等号取商。这不要求在枚举时能判定自然数真算术。反驳树本身只有有限个结点，每一结点仍取原有的公理、冲突、蕴涵和量词规则。

现按 [CompCompiler](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompCompiler.lean) 的构造把反驳送入挑战机。下文给出替换价格、名字和公理后需要核对的条件。取 $D\ge20$ 且不小于所有定义本体的深度。保留原 [CompPrice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompPrice.lean) 的 $\mathrm{width}(D)$、计步函数和 $0,\ldots,r+4$ 各带。

在[正图反射下界](e0-fair.md)第 6 节的价格制内，每带可有空支持最高价、静态价 $\mathrm{const}(z)$、动态价 $(t,z)$，由有限标志隔开。静态价按 $z$ 增加，动态价按键再按 $z$ 比较。另设全局最高价。于是得到一个强反射良序 $X$，$\operatorname{ot}(X)<\rho(Z_3)$。有以下直接可用的性质。

1. 任意有限点集 $F$ 上，所用字母都在 $F$ 内的价格只有有限多个。对严格递增的 $f:F\to X$，重命名反映且保持价序，且连续重命名等于复合重命名。若 $f(v)\le v$，重命名后价格不增。最后一点逐槽比较即可。支持只需按 $f$ 取像。给定已知支持于 $F$ 的价格，按 $F$ 的有序编号把每个字母换成下标就得到模板。给定一个额外的价格，只须把其支撑并入 $F$。
2. 有分隔点 $s<p$，且有严格递增的 $z_0,z_1,\ldots<s$。仿 [Anchors](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Anchors.lean)，在初始最高价 $p\to E$ 上反射单点和较低价 $\mathrm{const}(p)$，得 $s\to p$。在此边上反射单点或 $y,s$ 两点，可先得 $z_0<s$，再逐次取 $y<z_{j+1}<s$，其中 $y=z_j$。
3. [Allocation](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Allocation.lean) 中的一次分配只用到上述模板性质、降价、传递及反射。具体地，在控制 $c\to b$ 下先把有限环境送到 $c$ 下，保留原来低于 $c$ 的点。在所得图上选下一笔较低价，把它的支持和所有要固定的点并在 $c$ 以下。继续用原控制反射，所有已冻结的点固定，在它们与 $c$ 之间可再取 $c$ 的像。把新点也冻结即可反复取点。每次所有受支持的到 $c$ 的入边以内部边身份复制到新点，较低价的到 $b$ 的边则可从新点接到 $c$。这些正是 [CompSpawn](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompSpawn.lean) 给新名字分配备用点和一整行槽所用的边。

有限环境 $w$ 沿用原来的世界，有端点 $w.b$、点集、其中的序数名及实数注册位置、票集。每个活序数名 $y$ 有一行严格递增的槽 $\mathrm{slot}_w(y,l)$，$l=0,\ldots,\mathrm{width}(D)$，首槽是自身，前后不同行不交叉，截点不劈开已经在截点以前开始的槽行。序数名都大于分隔点。实际的键取这些序数名为字母，固定槽用 $z_n$。令 $m(t)$ 是键中普通序数名的最大者，因有 $a$ 而总存在。动态价改为
$$
 \mathrm{dyn}_w(j,t,n)=
 (j,t,\mathrm{slot}_w(m(t),\min(n,\mathrm{width}(D)))).
$$
对序数归纳所用的单名费，取 $a=u=y,b=i=0,A=\varnothing$，记此键为 $k(y)$。

以下是 [CompFit](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFit.lean)、[CompFee](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFee.lean)、[CompLocalPrice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompLocalPrice.lean) 需要的全部键运算。

- 键各字母都活且在截点前，则整笔动态价适于该截点且只用已知点。原因是最大字母的整行槽也在截点以前。静态价的支持只需临时添加一个 $z_n$。
- 送到新世界，若嵌入按规定搬动各行槽，最大字母的槽同步搬动，所以重算价格与搬运价格完全相等。在反射时，环境中所有点只会下降或保持，故任何已经严格较低的价仍然严格较低。对附带截点的合同，只需支撑在该截点以前。
- 固定键时在宽度以内增大 $n$ 严格涨价。键严格较低时，它的每个槽价都低于较高键的每个槽价。$k(y)$ 随 $y$ 严格增加，且正槽号的单名费适于 $x$ 推出 $y<x$。这分别给出本体内下降、递归时重置格数、以及序数归纳时严格下降。
- 计数的其余部分只比较带号或静态槽号。原子真值或成员关系用第 0 带，符号 $j$ 的查询和本体内部公式用 $j+1$ 带，公共复合公式用 $r+1$ 带。按原式，每个复合公式用 $4\,\mathrm{depth}+\mathrm{tick}$，$\mathrm{tick}\in\{0,1\}$，保护价用 $4\,\mathrm{depth}+2$，查询用 $4(D+1)+\mathrm{tick}$。单名费、数和序数的外部预算依次用 $r+2,r+3,r+4$ 带。外部公式的深度无需统一有界。

## 3　名字、合同和安装

这里说明新增种类对原有编译过程的影响。为了区分物理名字和待证明的一阶模型，以下实数名、序数名、串名都在挑战机的标准数学环境内。

- [CompRules](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompRules.lean) 中 $V$ 的值取普通有限表 $\operatorname{List}(X)$，重命名逐项作用。活的含义为每个字母都是活序数名，若有截点则都须在该截点以前。可写入、投影、换名、复合、替换、冻结、忽略未用槽。证明逐项用原序数名公式，空表自动通过。量词的代入是写整个串槽。不把一个长度为 $k$ 的串变成 $k$ 个语法变量。
- 公式闭包的环境、实数登记表的环境以及固定个数的普通参数中都增加相应串槽。取等只查自由槽，串槽整串相等。键读取其全部实际数、序数名和串槽。读取本体时将这些槽和普通参数写到原先预留的互不相交位置。未用的数、实数、序数名和串名可分别用 0、外部实数、键首字母和空串填充。[CompGood.Input.opened](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompGood.lean) 中原来用第一个序数名补齐的地方仍然有 $a$。在初始环境中这个位置取最初分配的活名。
- [CompType](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompType.lean) 中新增的串原子和键测试是实际真值位。公式标记保持其余各类，合法调用产生查询，无效调用产生假位。本地模式 $(j,t)$ 下，查询还须针对较早符号或同符号的更早键。每个世界嵌入在涉及的活名上严格递增，故逐项保持和反映坐标、合法性及键序，长度和数标志固定。由此得到该文件的 ordered、lex、allowed、atom、label 五个换名性质。$\mathrm{Same}$ 所需的是只在使用的槽上比较，故即使某个未用串含不活字母也不影响证明。
- 一个标签的物理支持包含本地模式的键、自由参数、查询的键及参数、实数登记时捕获的自由参数等。对串全部取实际字母。凡原证明要求某槽整体早于截点，现在对其每个字母要求同一不等式。活性、映像、支撑并集、截点以前不变、随截点增大而扩大，遂逐字母成立。重命名支持的分配由第 2 节第 1 条完成。

为明确引用 [CompGood](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompGood.lean) 的范围，复述合同的递归。一个带符号的合同在 $w$ 成立，要求在某可用位置 $x<w.b$ 前有其物理支撑，环境包含计价所需的点，$x\to w.b$ 能支付该价格，且在 $x$ 有一个只差未用槽的合格合同。合格指对所有把 $x$ 以前的环境搬到端点不超过 $x$ 的未来，搬后的标签通过下列检验。记“赢”为该端点及当前票集可在 [CompAnswer](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompAnswer.lean) 意义下应答。

- 负标签在对应正合同成立时必须能赢。
- 正的真位自动通过，假位须赢。外部实数上正的成员关系要求已有对应票。登记实数上的成员关系要求登记点的保护价边及代入后的公式正合同。
- 正查询遇到其本体的本地负合同时须赢。正蕴涵遇到前件的正合同和后件的负合同时须赢。正全称遇到任一活的同类参数代入后的负合同时须赢。

检验调用的所有合同位置都严格低于 $x$，按 $X$ 归纳即得定义，连同把未来复合的搬运性质。它不需要在调用时对串长归纳。安装新合同时，[CompSpawn](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompSpawn.lean) 和 [CompAlloc](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompAlloc.lean) 使用第 2 节的分配。在新位置冻结先前环境的像及新价的支持，备用点在新位置以前。所需旧合同各带都低于外层预算，故边保留。新合同在任何未来中都要通过检验，因此调用安装的第一个子程序时，未来可以任取。安装后的继续程序则用新合同本身及备用点上的较低价。对同符号本地调用，严格降键允许在更早键上恢复全部深度格。带内的固定键、深度下降及正负位次序仍按原式。这里没有额外的“逐字母安装”。

[CompTransfer](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompTransfer.lean) 复制已有公共合同时，保护价高于该公式的两种符号价格，闭包的支撑早于指定登记点。反射使整个较早支撑固定，故各个串都原样保留。若查询或闭包中有更晚的被搬参数，则由逐项映像及第 2 节的重算价格公式处理。这说明原有的复制、调用、截点取界和安装并不假定名字仅为单个点。

## 4　新增公理可以编译

对无量词的同余和等价律，继续用 [CompTrace](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompTrace.lean) 和 [CompFrame](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFrame.lean)。在最后的不能赢的端点，解释新增原子为实际的有限串与键运算。若真值位与已存符号冲突，正假位直接给出赢，负真位可由数预算安装真位后调用，也给出赢。查询按实际正合同解释，其相等参数给出同一查询。故新增原子的同余及含新增槽的查询同余与先前的无量词律一起成立。

对含量词的新增公理，以下给出统一的有限预算论证。称只用数和字母比较、数上的算术测试、长度、坐标、串等号及键测试这些真值位，允许布尔联结、数上的量词和
$$
 \forall x\,(I(w,i,x)\to Q(x))
$$
这种坐标量词的公式为本节的测试公式。存在形式可取否定。测试公式的普通真值沿任何保留参数的环境嵌入不变。这里数域相同，每个坐标量词实际遍历空集或一个活字母。键定义公理可以这样表达，逐项检查和寻找首个差异只量化数和相应坐标。

**有限预算引理。** 对每个测试公式，有一个固定有限外层预算，使不能赢的状态中，该公式任一已有合同的符号都与其实际真值一致。对 [CompScript.Loss](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompScript.lean) 的不能赢状态作如下归纳。

- 原子如上。对于蕴涵，负合同由 opened 分成正前件及负后件，正合同由 arrow 得到负前件或正后件。二者都在一次或两次安装后到达另一个不能赢的状态，所有名字按 Route 搬运。
- 负全称由 opened 在新环境中取得一个活见证和相应的负合同。正全称可由 inst 在任意预选的活参数上取得正合同。数上全称若与正合同矛盾，取实际的反例数。若为坐标全称，则取该坐标上已经活的实际反例。反过来，若负的坐标全称给出一个新见证，$I$ 在它上面必须为真，否则蕴涵测试已经矛盾。此时它正是原有坐标的像。
- 明写一份够用的预算。原子取 0，蕴涵取 $2+\max(B(p),B(q))$，全称取 $1+B(p)$。根本只用 [CompFrame.compatible](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFrame.lean) 的位检验、opened 一步、arrow 两步、inst 一步及多余预算下调。负真位用该处的 unit 和 startFinite，毋须把正原子交给禁止它的普通 opened。坐标量词的内层蕴涵也计入这个预算。否定及存在按蕴涵和全称展开，或用 [CompBound](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompBound.lean) 的 give、take，各预留 4 步。这些数只依赖公式，代入任意长活串都不变。

将串公理的外层全称变量视作自由参数。唯一性、越界、长度相同且逐项一致则相等，以及键定义都是测试公式。总性需要的另几种见证分别为实际长度、实际坐标、空串和实际追加的串。任一这样的见证都已是活参数，不需要新序数名。对假设为负的总性用 give 代入该见证，再用测试公式引理。带前提的坐标存在则先用 opened 取前提。为免把不受限制的 $O$ 量词藏在追加公理中，可将追加串 $w'$ 的要求写成
$$
 \forall n\Big(L(w,n)\to
  \big(L(w',n+1)\ \land\ I(w',n,x)\ \land\
   \forall i<n\ \forall y\big(I(w,i,y)\to I(w',i,y)\big)\big)\Big).
$$
自然数后继按原算术测试展开。于是对 $w'$ 的一次 give 后只剩测试公式。外层全称若明写入公理，每个再花一次 opened 实例化负全称。故每一新公理都有原编译器要求的 supplies 证明。

## 5　余下的公理和提取

以下说明旧公理带新增参数及本体时的核对。被反驳的结论仍是只涉及数和实数的同一条归纳句。

1. [CompArith](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompArith.lean) 和 [CompNat](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompNat.lean) 用原来的自然数真值、数名、实数成员和两个较高的静态预算。空余串槽不在这些公式的支撑中。$O$ 无最大值仍由分配一个新行的首槽给出。
2. [CompCompre](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompCompre.lean) 用公式、数槽和被捕获的名字构造登记实数，保护价高于两个符号的公共公式价格。搬运登记实数只需把自由串槽也逐项搬运。代入数不改变这些串，数槽内作为递归键使用的值则按该次代入重读。被概括的实数变量不自由出现，故登记没有自引用。
3. [CompBound](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompBound.lean) 的取界先将固定参数置于一个新登记点以前。若对某个数有一个序数名见证，且在登记点以前尚无见证，则按保护价反射整条实例，固定登记点以前的参数而把见证移到登记点下。该数不动。第 3 节已核对这种复制对串、登记环境和查询的适用性。
4. [CompOrd](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompOrd.lean) 的归纳反例循环在序数名 $y$ 的单名费上开始。进展性给出的下一项若与原名相等，借同余抵消。若严格较低，则搬运后也严格低于原名，可按第 2 节用 $k(y')$ 恢复单名费的有限预算。原证明在 $X$ 上归纳，不对键集合另加良序假设。
5. [CompGuardAtom](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompGuardAtom.lean) 和 [CompGuardLogic](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompGuardLogic.lean) 比较公共守卫本体和本地本体。自调用未通过测试时本地读假位，公共守卫也为假。通过时为同一查询。较早符号的调用在两边相同。其余原子也相同，特别是新增真值位。本地模式只替换查询读取规则。蕴涵及任一全称沿用按深度的转换，每次写入参数都不捕获当前键。这里的清洁条件同时保护当前数、序数名和串的键槽。于是 [CompRecursion](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompRecursion.lean) 的 wrap、unwrap 仍用同一查询的正负调用和第 2 节的严格价差完成。全称量化串时处理整个活串一次，故转换预算仍只依赖本体。

至此所有公理都有固定有限的启动预算。沿有限反驳树作 [CompCompiler.start](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompCompiler.lean) 的安装和提取。树上唯一按种类分情况的是名字代入和量词见证，所需写、读、冻结、参数搬运均在第 3 节给出。初态向 $p\to E$ 申请最高预算，分配第一个序数名，未用串均置空。对每个数 $x$ 得 $\operatorname{Answer}(P,E,\{x\})$。具体含义是可从已有票中取一张 $n$，对每个 $m\,P\,n$ 都能在严格较低端点连同新票 $m$ 继续。

由 [CompAnswer.machine](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompAnswer.lean) 和 [Challenge.Machine](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Challenge.lean)，对传递的 $P$ 这给出良基性及 $\operatorname{ot}(P)\le\operatorname{ot}(X)$。也可直接对端点归纳。若当前全部票都大于等于某个 $P$ 元素 $y$，对任意 $z\,P\,y$ 都可用 $z$ 应答，新的全部票仍大于等于 $z$。因此 $y$ 可及，且它的秩不超过当前端点的秩。合用第 2 节中 $X$ 的严格界得到结论。

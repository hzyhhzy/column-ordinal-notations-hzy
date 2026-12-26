# 用一个自然数和 $d$ 个序数名编译 $G_d$

**新推导，纸面证明。** 下标 $d\ge1$，对应 WO-PTO-Lean 中的 $k=d-1$。[本文记号](README.md)中 $G_d$ 也用来表示该理论的 WO 上确界。证明
$$
 \boxed{\begin{aligned}
  G_d&\le\mu(d+1,1),\\
  R(02)=b_2<G_1&\le \rho_{\rm ARD}(A_2[24])+1
                   <\rho_{\rm ARD}(A_2)<\lim(\mathrm{ARD}).
 \end{aligned}}                                                    \tag{1}
$$
这里的 $A_2$ 是 **ARD** 的二列种子。合并[双键演算](ARD-two.md)及[原版 iBLP 的插入](IBLP.md)，有
$$
 G_1<\lim(\mathrm{ARD})<\lim(\mathrm{ARD2})
   <\mu(2,2)<R(F_2[10])<R(F_2),\qquad
 G_2\le\mu(3,1)<R(F_3[8]).
$$

以下先给出演算的语法、模型证明，再说明在单带反射关系中的计价。现有 Lean 定理用作引理，各节所述组合和改写均为本文推导。

## 1　辅助语言与守卫

采用 [AuxTheory](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTheory.lean) 的数、实数、序数名三类语言，键有 $d=k+1$ 个序数槽。两个递归符号 $D,Q$ 共用足够大的正有限参数宽度。保留原有的等号和合同公理、真算术、自然数与序数归纳、实数概括和序数界公理。只改变递归公理中**合法性**及**同符号在先性**的检验。

- $D$ 的合法键都是对角 $(y,\ldots,y)$，仅以 $y$ 比较，取 [AuxRank](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxRank.lean) 的 Ranking.body，详见 [B-axis 第 1 节](B-axis.md)。该式本身只向较低的对角键查询，其余键判假。
- $Q$ 的合法键为所有非降 $\mathbf u=(u_1,\ldots,u_d)$。在先性还读调用参数的第 0 号数 $n$。实际比较的是
  $$
        (n;\mathbf u)<(n';\mathbf v)\quad\Longleftrightarrow\quad
         n<n'\ \lor\ (n=n'\land\mathbf u<_{\rm lex}\mathbf v).
  $$
  令 $Q$ 的体内所有量词避开键槽和第 0 号数槽。任意 $D$ 查询允许出现在 $Q$ 的体内。

检验均以原语法的无量词公式展开，只读数的等号、lessIndex 测试、序数名的等号和严格序。递归式左边为带有当前键及全部当前参数的调用。右边是该键合法并且体成立，体内每一同符号调用都与“调用键合法且在先”取合取。非法的跨符号调用由被调用符号自己的方程判假。数 $n$ 仍是普通参数。没有把自变量的宽度改成依赖 $n$。

改动后的公式仍属于原来的 Aux.F。等号正规化、[AuxComplete](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxComplete.lean) 的完备性都适用于此理论。原来以 Good 为参数的模型证明取以下部分。算术与概括的导出只用 [AuxBase](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxBase.lean) 中展开的同名公理。[AuxGround.Plain](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxGround.lean) 只要求数等号标准化和扩充语言概括。在 $D$ 的取秩中，Ranking.rule 只对对角键使用递归方程，取最小和取界用 [AuxRankTotal](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxRankTotal.lean) 中的原公理。没有假设新理论满足旧 $Q$ 公理。

## 2　为什么第一格是数

在任意正规化辅助模型 $C$ 中工作。数域记作 $N$，序数名域记作 $O$。按 [B-axis 第 1 节](B-axis.md) 取数码图商 $H$ 和旧部 $M=HC^L$。令 $\mathcal D=\operatorname{Ord}^M$。从 $D$ 有可定义的严格保序映射 $j:\mathcal D\to O$。以下只在 Tall 情形使用这个映射。

令 $F$ 为 [Exact](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Exact.lean) 所用的 Schedule.process $k$。使用该处的 Schedule.elementary 和 Schedule.promotes。后者的输入是 [SetTreeCases](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeCases.lean) 中的背景 $B$、选择、可构性、遗传可数性、无枚举、Placement 以及 Solved。Solved 的要求有两项。其一，有一张行表 $R(p,z)$ 能用固定的外层有界公式和参数读出。其二，
$$
 R(p,z)\ \Longleftrightarrow\ F\,B\,p\,z\,
             (\lambda i\,w.\ i<p\land R(i,w)).                 \tag{2}
$$
有了这些输入就获得 $G_d$ 的模型及相应 Placement。

**First 情形。** 直接按 SetTreeCases.secondPromote。第一例外和其边界生成 SecondCase.Data，内部构造解用 [SetTreeSolution](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeSolution.lean) 的 solves，输入为 $k,F\,B$ 和 Elementary.step。secondCopy 的 range 只用 HC 的数码图定义，算术的译入用 Plain。由 [AuxPlacement](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxPlacement.lean) 得 Placement。这个分支没有向 $Q$ 提出任何要求。

**Tall 情形。** $H$ 的全部序数均在 $M$ 中，且 $M=L$。以 $M$ 为 HeadClass，以 [AuxClassHead](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxClassHead.lean) 及 [AuxClassCopy](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxClassCopy.lean) 的构造得到 $B$。其旧部是 $M$ 的忠实副本，以下认作相同。外层可把任意由辅助语言定义的 $H$ 上的类当作一个对象。HeadClass 的 formula 来自 HC 的数码图定义，代入用 Plain。无枚举用 [AuxNoEnum](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxNoEnum.lean) 的 noEnum，假设是 Plain 及所有序数都在旧部。Placement 仍用 AuxPlacement。这样 SetTreeCases.classPromote 的输入只剩 Solved。以上使用 Plain 的结论对任意有限槽数成立。

按 [HeadStage](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/HeadStage.lean)，表的一行以相位
$$
 p=((b,v_1,\ldots,v_d),i,l)
$$
为索引。$b,i,l$ 是旧部自然数，$v_h\in\mathcal D$。按书写顺序作字典序比较。compressed 保留 $b,v_1,\ldots,v_{d-1}$，把 $v_d$ 换成 [HeadStrip](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/HeadStrip.lean) 的 refineAt$(v_d,i,l)$，得到严格保序的地址。记换后的 $v_h$ 为 $v'_h$。按 [Uniform](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Uniform.lean) 的 digits、Accum.sums 以及 [HeadSum](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/HeadSum.lean) 的 tick，得到
$$
 m_0=\operatorname{add}(0,\operatorname{cast}(b)),\qquad
 m_h=\operatorname{add}(m_{h-1},v'_h)\quad(1\le h\le d).
$$
$\operatorname{add}$ 是该处用 SumDomain 和 Size 定义的可数序型和。只需它不减小首参数而且对次参数严格递增。这些旧对象组成 $\operatorname{mark}(p)$。每项的图均在旧部一致可定义。整个元组非降且对 $p$ 严格保字典序。特别地，第一项完全由 $b$ 决定且随 $b$ 严格递增。

现在用 [AuxCopy](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxCopy.lean) 的 Copy.e 把 $b$ 读成 $n(b)\in N$。这是映射 $N\to\operatorname{Num}(B)$ 的逆。图由 Copy.num 和 SetTree.num 给出。保序性见 AuxPlacement 中的 Copy.other.lt。取
$$
 \chi(p)=\big(n(b);j(m_1),\ldots,j(m_d)\big).                 \tag{3}
$$
第一项只在数槽，余下恰有 $d$ 个序数名。若 $b$ 改变，首项严格判序。若 $b$ 不变，$m_0$ 相同，删去它不影响后面的比较。因此 (3) 合法且严格保序。这一论证适用于非标准的 $b,i,l$。

## 3　给 $Q$ 写一个方程

由 [HistRec.Elementary.code](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/HistRec.lean)，有一条固定的有限公式 $q$。它用 $d+1$ 个旧对象 $\mathbf m$、一个旧对象 $z$ 和一个关系 $J$。对每个背景、所有输入、**任意** $J$，该式等价于
$$
 \exists p\,\big[\operatorname{mark}(p)=\mathbf m\land
          F\,B\,p\,z\,(\lambda i.\ J(\operatorname{mark}(i)))\big].    \tag{4}
$$
这是 tagged 的语义，不对 $J$ 预设因果性。

在 $Q$ 的参数槽中，除第 0 号数外取一份表示旧对象 $z$ 的数码图及根号。其余参数可忽略。体的第一步要求码合法且当前键等于某个相位的 (3)。量化相位和码时只量化辅助模型中的数、实数代表及序数名。旧部隶属、对象等价、HC 和 $j$ 的检验均由第 2 节的定义给出。若存在这样的 $p$，代入 $\operatorname{mark}(p),z$ 求值 $q$。把 $q$ 的每个 $J(\mathbf m',z')$ 换成
$$
 \exists i\,[\operatorname{mark}(i)=\mathbf m'\land
          \chi(i)<\chi(p)\land Q(\chi(i),[z'])].
$$
这里 $[z']$ 用存在量词选合法代表，键槽也先量化再检查。选择任意固定填充参数的做法可改为存在量化，体从不检查这些槽。自动守卫再次检验合法性和严格在先，故不改变所需的查询。这个翻译只展开固定的 $q$ 和固定维数的检验。即使 $q$ 中有否定或全称量词，仍由等价替换保持语义。取足够宽的普通参数槽，使用新变量避开第 1 节指定的保留槽。

定义 $R(p,z)$ 为对某个合法的 $z$ 代表及填充参数，$Q(\chi(p),[z])$ 为真。右端对当前 $z$ 只经所代表的对象求值，且不读当前填充参数，因此所有这样的代表给出相同答案。由 (3) 的单射性，当前 $p$ 唯一。由 mark 的单射性，在 (4) 中用到的 $J(\operatorname{mark}(i),w)$ 恰是 $i<p\land R(i,w)$。这就逐行得到了 (2)，无需外部对全部相位作良基归纳。

还要检查 Solved 的有界读取。用 [ScriptReads](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/ScriptReads.lean) 的 bundle 把 $\operatorname{mark}(p),z$ 迭代配对，取所有 $R(p,z)$ 为真的这些对象的副本。在 $H$ 中，这给出一个辅助语言可定义的类，故以 Tower.classObj 取得一个外层对象。ScriptReads.wrap_image 的证明仅用 Copy.pair 等式和有限归纳，适用于此处的 Copy。配对单射及 mark 单射排除了误读。按 bundle_def，对给定 $p,z$，量化一个旧对象检查其等于该包并属于刚才的外层对象，即为所需有界公式。

两种情形均已提供 Schedule.promotes 的全部输入。于是对 $G_d$ 证明的每个声明域良序 $A$，按 [AuxTransfer](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxTransfer.lean) 的 Interprets.valid、RankTransfer.back 及 transfer 的推理，全数域呈示 $A.\mathrm{full}$ 的实数归纳句在本演算内有有限反驳。

## 4　单带计价

取 [Minimum](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO/Minimum.lean) 的最小 $d+1$ 名单带模型，载体序型 $\mu(d+1,1)$。以 [Saturation.saturated](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Saturation.lean) 在相同载体取得强反射关系。设初始边为 $p\to E$。需要如下两列锚点，其中 $s_5$ 是分隔点。
$$
 e_1<e_2<\zeta_0<\zeta_1<\cdots<s_0<s_1<s_2<s_3<s_4<
 z_0<z_1<\cdots<s_5<p.                                       \tag{5}
$$
先用 [Anchors.under_start](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Anchors.lean) 在 $s_5\to p$ 上取得常键 $(s_5,\ldots,s_5)$。用 below 取 $y<s_5$。以该边为控制，对点集 $\{y,s_5\}$ 反射，端点附加较低的 $(y,s_5,\ldots,s_5)$ 从 $s_5$ 到 $p$。得 $y<s_0<s_5$ 和一条 $s_0\to s_5$ 的边。由该边的 below 和反复 between 取得 $e_1,e_2,\zeta_n$，由 $s_5\to p$ 从 $s_0$ 以上反复 between 取得 $s_1,\ldots,s_4,z_n$。两列只需严格递增。

在 [CompPrice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompPrice.lean) 的世界中，活序数名严格在 $s_5$ 以后。世界宽度、两个符号的固定体深度界、槽号 $h$ 和 tick 沿用原式。记 $a_w(y,h)$ 为世界 $w$ 中 $y$ 行上相应的槽，$x^d$ 表示重复 $d$ 项。实际物理价格为下表的 $d+1$ 元组，一律带号 0。

|用途|价格|
|---|---|
|真值位及成员原子|$(e_1,z_h^d)$|
|$D$ 的对角查询及本地复合式|$(e_2,a_w(y,h)^d)$|
|$Q$ 的查询及本地复合式|$(\zeta_n,u_1,\ldots,u_{d-1},a_w(u_d,h))$|
|公共复合式及保护价|$(s_1,z_h^d)$|
|序数归纳单名费|$(s_2,a_w(y,h)^d)$|
|数预算|$(s_3,z_h^d)$|
|序数预算|$(s_4,z_h^d)$|

模型语义中的数可非标准。此处在物理编译中与上游相同，数槽实际取外部自然数，故任意出现的 $n$ 都有相应的 $\zeta_n$。无需预先对所有计算中会出现的 $n$ 取一个有限界。

### 4.1　价格与支撑

- 每一行都非降，表中不同价类依次严格升高。同一类固定键上槽次序在使用范围内严格保留。$Q$ 的严格早键若数不同，用 $\zeta_n$ 的严格性，若数相同，依原 [CompLocalPrice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompLocalPrice.lean) 的首差或末行槽分离。这给出 private_lt。早符号调用、同键子式、真值位的费用均按表降低。
- 静态费用、保护价、单名费、两种预算之间的价差照表。保护价仍严格高于各自的公共标签，单名费仍高于全部标签和保护价。正槽适于当前位置推出该行名严格在当前位置以前。单名费的支持、搬运和低行的所有槽严格较低与 [CompFee](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFee.lean) 一样。故 Flow.all 和 Spawn.install 等用带号推出严格价差的步骤现在直接用表序。
- 将 $e_1,e_2,s_1,\ldots,s_4$ 在初始世界激活，在所有世界保留。取截段、嵌入、分配、未来与未来复合仍可保留它们，因为分隔点严格早于每个 Site。两列无限锚点只在使用时激活。把 [CompFit](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFit.lean) 的 extra 从下标改成一个低点。$Q$ 的查询用调用参数中的 $n$ 取 $\zeta_n$，其本地复合式用本地模式记录的 $n$ 取 $\zeta_n$。一般静态标签取所需的 $z_h$。$D$ 动态标签无须额外点，可任取 $z_0$。这个 extra 不因搬运而改变。spawn_static 的有限点集改取该点和所付静态费用的 $z_h$，spawn_fee 同样加该点。由 [CompSpawn](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompSpawn.lean) 可同时激活任意有限批低点。
- [CompFit.Physical.fits](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompFit.lean) 以该 extra 已在世界为前提。于是 $Q$ 动态价格的首点有支撑，其他点由活行及其槽给出。[CompMove.Physical.price](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompMove.lean) 已假设整价在世界中受支持，故 $\zeta_n$ 已出现，被嵌入固定。数 $n$ 不改，后 $d$ 坐标按活行搬运。由此重算价格等于搬运旧价格。原 dyn_fits 和 dyn_map 的其他直接用处在单名费上，不会要求任意未安装的 $Q$ 标签预先拥有 $\zeta_n$。对尚未安装的标签判断价差时只用线序中的比较。
- 初始边可支付所有序数预算。价格计算和支撑检查以外的挑战机步骤用 [CompCompiler](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompCompiler.lean) 的原构造。物理价格的键长是 $d+1$，语法和环境中序数名的槽数仍是 $d$。这两种长度在上表中已经分开。

### 4.2　数槽与守卫

[CompType](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompType.lean) 的 localAt 增加一个普通数。打开 $Q$ 调用时从 Input.num 的 0 号位读出。打开 $D$ 时固定为 0。模式的 map 保持该数。Tag.query 本来就带有完整 Input。故 [CompEquivalent](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompEquivalent.lean) 的 Same 保持费用。原子相同有相同参数，复合式相同有相同本地模式。换名固定数，保序并反映键比较。判定调用可用性的 Mode.ok 用第 1 节的合法和在先测试。对本地以上的符号仍一律不可用。

[CompGuardLogic](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompGuardLogic.lean) 的 here_write 现在还需本地 $Q$ 的全称绑定不改动 0 号数槽，这由第 1 节的变量约定保证。opened 还原的保留数槽恰来自调用参数，故 [CompQuery](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompQuery.lean) 的 body_agree、open_call、pack_call 所用本地模式与还原的环境一致。

为在 [CompGuardAtom](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompGuardAtom.lean) 和 [CompRecursion](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompRecursion.lean) 中实际使用展开后的检验，下面给出费用核对。任意只由上述测试位、假及蕴含组成的公共检验式，若有相应正负合同且有足够的 Lose 余额，则该式在该环境中具有所给符号的真值。所需余额仅依赖有限的式深。原子用 [CompConnect.Lose.bit](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompConnect.lean)。蕴含的正合同用 [CompLogical.Lose.posImp](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CompLogical.lean) 花两步得负前件或正后件，负合同用 negImp 花一步得正前件及负后件。余下分别用子式的判定，取两者的最大余额即可，因为此处由同一前提各推一次命题。经过 Shift 的环境保数和活名比较，故判断也在原环境成立。因此深度 $l$ 额外取 $2l$ 步足够。

据此，same_symbol 的“在先”及 wrap、unwrap 的“合法”检验可用实际的展开式。先用 posPair 或 negPair 分出相应正负检验合同，再按上段判读。正的本地非法查询仍立即给空位。合法而在先时本地查询与公共查询相同。不同符号的调用只检验被调用符号的合法性。取上述有限余额的最大值加到原先各个相关的固定步数，仍给出每条公理的有限预算。未改动其余公理及推理规则。

这样每个 $A.\mathrm{full}$ 都有同一载体上的挑战机。[Challenge.Machine.bound](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Challenge.lean) 给出
$$
 \operatorname{ot}(A)\le\operatorname{ot}(A.\mathrm{full})\le\mu(d+1,1).
$$
取上确界即为 (1) 首行。

## 5　直接在 ARD 中实现 $d=1$

第 4 节的所有实际价格均不含顶字母。这里需要的是给定低锚点的双名反射关系，且只用一次初始预算。按[正图下界](ARD-bands.md)第 3 节，取普通双字母键，并允许 0、1、2 三个在全部字母以前的常数。两项都仅在左端或左端以前用普通字母，不用顶。只取高于 $(0,1)$ 的价格。常数不计入支撑。

在 $A_2[24]$ 中取八个初始点
$$
 s_0,s_1,s_2,s_3,s_4,s_5,p,E
$$
依次用列号 $7,9,11,13,15,17,19,21$，保留各自的右邻及 $S=23,S+1=24$。初始要求为
$$
 R_{(0,2)}(s_0,p),\qquad R_{(0,2)}(s_5,p),\qquad R_{(s_5,s_5)}(p,E).
$$
由各列的相邻边均可满足。$s_0$ 的出边提供严格递增的 $\zeta_n<s_0$，$s_5$ 的出边提供严格递增的 $s_4<z_n<s_5$。令 $e_1,e_2$ 分别取价格中的常数 1、2。它们无需作为图点激活。其余锚点、分隔点和计价照 (5) 及第 4 节。初始 $(s_5,s_5)$ 高于所有 $(s_4,z_h)$，已足够支付所有序数预算。世界和反射证明只用这些实际费用，复制时常数均严格在切点以前。

正图反射及改标记的下降证明给出同一载体 $X$。逐个应用挑战机界，得
$$
 G_1\le \operatorname{otp}X
 \le \rho_{\rm ARD}(A_2[24])+1\le \rho_{\rm ARD}(A_2[25])<\rho_{\rm ARD}(A_2).
$$
再由 [GOne.seed_lt_G1](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/GOne.lean) 的 $b_2<G_1$，以及 [OneYExact.small_seeds](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/OneYExact.lean) 的 $R(02)=b_2$ 得 (1) 次行。这里没有把一份不含顶的反射关系断言为有全顶初始边的 Bands 模型。

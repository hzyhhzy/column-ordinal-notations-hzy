# 原版 iBLP 的 03011 严格低于普通 e0MN

**新推导，纸面证明。** 继续 [B 的幂](B-powers.md) 的记号 $B=02,\ X=03011$。令 $T_0=1,\ T_{j+1}=\omega^{T_j},\ Z_j=()(1:T_j)$。结论是
$$
 \boxed{R(03011)<\rho_{\rm e0MN}(Z_3)<\lim(\mathrm{e0MN})}.
$$
本文说明怎样把 [B 的幂](B-powers.md) 所用的一份可数备用秩和一份变长价格表放入[带串的辅助演算](e0-compiler.md)。该演算的估计又使用[直接反射](e0-fair.md)。三处新增证明均未形式化到 Lean。这里用到的集合解释取自 [WO-PTO-Lean 的 Gap 目录](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap)，并没有调用该库固定维数时钟的上界作为变长时钟的上界。

更细的结果见[短上界](e0-short.md)。取 $W=()(1:\omega^\omega)(2:\omega^\omega+\omega)$，有 $R(03011)<\rho_{\rm e0MN}(W[24])$。此处先给出通用论证。

## 1　两个符号和同一个旧模型

在带串辅助演算的任一模型中工作，普通序数名的域仍记 $O$。数和实数按原辅助演算理解。使用两个递归符号。第一个给实数编码的良序赋 $O$ 中的秩，第二个供第 4 节使用。

具体地，用键 $k(a)=(a,a,0,\varnothing,0)$ 定义
$$
 D(a,w,i)\ \longleftrightarrow\
  \forall j\,\big(j<_w i\ \to\ \exists b<a\ D(b,w,j)\big).
$$
$w$ 是实数，编码自然数子域上的关系，$i,j$ 是数。其他合法键置假。数字常量、空串可用唯一性公式写出，调用键不直接写项时先量化相应槽。$b<a$ 保证 $k(b)<k(a)$，守卫不改变定义。若 $w$ 是该模型所承认的良序码，则每个 $i$ 都有最小 $a$ 满足 $D(a,w,i)$。按 $w$ 归纳，对所有前驱的现有见证用数到序数名的界公理，非前驱可给任意值，再用 $O$ 归纳取最小。归纳中用到含 $D$ 的数集由概括得到。这个最小值严格保序，且同构的有顶初段在顶点给出同一值，后一点由对相应前驱的归纳和定义式得到。

取 [SetTree](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeBasic.lean) 的数码良基图商。下称此背景为 $H$，其可构类为 $L$，其中遗传可数的可构对象构成 $M$。这里“可数”要求在 $L$ 中有相应见证。这些对象都由实数码表示，等号、隶属和上述类均由数、实数公式读出。取商只作书写简化，量化按合法实数码展开。使用已有结果如下。

- [SetTreeHCModel](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeHCModel.lean) 的 head、head_hc、head_choice，以及 [SetTreeConstructible](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeConstructible.lean) 给出 $M$ 的全分离、替代、每个非空集可数、选择和可构性。$M$ 传递，含同一批自然数。自然数真算术因此相同。
- [SetTreeDichotomy](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeDichotomy.lean) 给出两种情况。Tall 时 $H$ 的所有序数都在 $M$，且 $M=L$。First 时最早的例外为某个序数 $\Omega$，$M=L_\Omega$，$M$ 和 $\Omega$ 都是 $L$ 中的集合，且 $L$ 中无从自然数到 $\Omega$ 的满射。见 [SetTreeSecond](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeSecond.lean)。
- [SetTreeRelative](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeRelative.lean) 的 exL、allL、Unary.separate 允许在 $L$ 内对已有集合使用含 $L$ 域量词及 $L$ 参数的分离。下文 First 情形只用这个范围的分离。

$\mathcal D$ 表 $M$ 的序数。Tall 时用 $\Omega$ 作 $\mathcal D$ 的形式上端。两种情况下 $\Omega$ 在有限记录中一律写作专用数标志，所以含它的记录仍是 $M$ 的元素。

**外层的秩。** 在整个辅助语言中，$\mathcal D$ 有可定义的严格保序映射 $j:\mathcal D\to O$。对 $d\in\mathcal D$，用表示它的良基图得到 $d+1$ 的实数良序码，取顶点的最小 $D$ 秩。说明如下。图的每个直接孩子代表一个元素，重复值按等价关系只取数码最小者。加上根，以所代表对象的隶属作序，仍由实数概括读出。如果有含辅助参数定义的非空序数子类无最小者，任取其中一个序数的图，取代表该类成员的各结点。这个数集由概括得到，每个被选结点都有一个同样被选的直接孩子，与图的良基性矛盾。因而上述实数序确实良序。不同图上对应值相等的匹配仍由实数概括得到，所以 $j$ 与代表无关，且 $d<e$ 时 $j(d)<j(e)$。不要求 $j$ 满到整个 $O$。这也是 [AuxRankTree](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxRankTree.lean) 的对角秩在这里所需的部分。

## 2　旧秩和依赖定义的范围

在 $M$ 中按 [B 的幂](B-powers.md)第 2 节取所有已良基的图 $G$，连同 $r:G\to\mathcal D$、列表价格 $\nu(F)$ 和严格覆盖全部列表价格的 $\Lambda\in\mathcal D$。这里取 $G$ 时只量化 $M$ 的实数。$r$ 的存在用 $M$ 内的全分离和替代，对数码良基关系按相容局部解取并。数域相同，故 $G$ 中每个图的每个一步结果仍在 $G$，$r$ 严格下降。将 $r$ 再接 $j$，在整个辅助模型里也不会从 $G$ 中的图出发有下降列。反向的“所有子项都在 $G$ 则父项在 $G$”只在 $M$ 中用。这里无须认定 $M$ 和外层有同一批实数。

Tall 时以下称“可定义”指任意带参数的辅助语言公式，包括两个递归符号。First 时进行图游戏的“可定义”限制为 $L$ 内带参数的公式，外层的 $j$ 只在最后移出良序性时使用。

在这两个约定下都有数归纳、$\mathcal D$ 的可定义归纳，以及内部有限表的打包。Tall 时前两项来自概括及第 1 节的注记。First 时在 $L$ 内对 $\omega$ 或 $\Omega$ 分离。打包时对长度归纳，在 $M$ 中给有限记录追加一个已给出的 $M$ 元素，仍是 $M$ 中的记录。这里只要求每一步可在 $M$ 中连接两个给定有限对象，即使指定这些对象的公式不属于 $M$ 也成立。串从 $M$ 变成 $V$ 时则使用串的追加公理和 $j$ 逐项打包。

## 3　闭合所需的正则性

两种情形下，每个可定义的总函数 $N\to\mathcal D$ 都有 $\mathcal D$ 中的严格上界。只需排除可定义的 $N\to\mathcal D$ 满射。若有无界函数，先把各值取后继。每项在 $M$ 中都有可数性见证，为各项统一选定一个这样的见证，便有从 $N^2$ 到 $\mathcal D$ 的可定义满射。这里的统一选择只用于已经在 $M$ 中有见证的单个可数性问题。可用 $M$ 的可构次序，或分别用 [SetTreeClassChoice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeClassChoice.lean) 的 Select 和 [SetTreeLChoice](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeLChoice.lean) 的 select。并未调用任意辅助公式的实数可数选择。

- Tall 时，若有这样的满射，取各值的最小数代表，以值的隶属次序在其上定义一个实数良序码。第 1 节的论证确保良序。直接给这张数码图添加一个根，每点的孩子取所有较小点。按该码归纳，每点的对象恰是其所代表的序数。事实上，当前点的全部孩子已代表对应的较小序数，满射及取最小代表保证一个不漏，用外延性即可。顶点的对象 $b$ 因而包含每个 $\mathcal D$ 中的序数，并且自身是 $H$ 中的序数。Tall 给出 $b\in\mathcal D$，这就推出 $b\in b$。这里归纳的例外点构成一个由辅助公式概括出的数集，未要求整张满射在 $M$ 中存在。这个论证是 [AuxNoEnum](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/AuxNoEnum.lean) 的无枚举步骤。
- First 时，满射图是 $L$ 内可定义的，且是 $M$ 的子集，因为每个有序对都在 $M$。在 $L$ 中分离得一份真实的满射，违反 First.no_surj。

同理，可定义的总关系若每个数都有某个 $\mathcal D$ 见证，则取每项的最小见证得到统一严格界。

## 4　时刻和满足递归式的表

取 [B 的幂](B-powers.md)第 3 节的同一时刻 $(u,b,A,i)$。段号 $u\le\Omega$，带和格为 $0,1,2$，$A$ 的各指数在 $\mathcal D$ 中且 $\le\Lambda$，其余合法性不变。所有这些时刻都能写成 $M$ 元素。

对时刻作可定义归纳是合法的。段号、带、格分别取最小，关键是正规字串。固定任意一条带参数的定义，允许一个已定前缀。对 $d\in\mathcal D$ 归纳，证明任意前缀后、第一项指数不超过 $d$ 的非空候选类都有最小元。可取空余串时已经结束。否则先取最小首指数，再取最小首系数，把这对加到前缀上。如果仍需非空尾部，任取一条这种尾部，它的首指数 $d'<d$。在余下候选中只保留首指数 $\le d'$ 的，于是可以应用归纳假设。全程归纳断言量化前缀，允许内部有限的长度。没有对所有公式统一量化。

对时刻 $U$ 和标记表 $s$，所需方程是
$$
 \Gamma_U(s)\quad\longleftrightarrow\quad
 \operatorname{Lawful}(s)\land\operatorname{Under}(U,s)
 \land\neg\operatorname{Failure}(s;\Gamma_{<U}). \tag{1}
$$
右式用 [B 的幂](B-powers.md)第 4 节的有限失败串。量化供应、应答和证书均只需 $M$ 中的记录。合法询问在切点时刻查表，$\operatorname{Under}$ 对合法应答保持，故一整份证书所查的时刻全部严格较早。将检查的每次调用显式限制在 $U$ 以前不会改变右式。未被任何步骤访问的候选资料不必先存在于一张大表中。

**Tall。** 用第二个递归符号 $Q$。固定一个 $a_0\in O$，把 $U$ 的普通字母逐个用 $j$ 代换，顶符号原样保留，在最前放 $a_0$，得辅助演算的键 $\widehat U$。这保持且反映严格顺序。也可以令首字母任意，在每一份递归内部保持它不变。定义
$$
 Q(\widehat U,z)\ \longleftrightarrow\
  z\text{ 是 }s\in M\text{ 的一个码，且 (1) 的右端成立}.
$$
右端先量化码，检查所读 $U$ 满足键的全部对应条件，并以 $z$ 所代表的对象做检查。对任何要查的 $V<U$ 和 $t\in M$，量化对应的键槽和 $t$ 的代表码 $w$，询问 $Q(\widehat V,w)$。第一个递归符号 $D$ 可不加同符号守卫而调用。$z$ 只在读出 $s$ 的步骤使用，故同对象的任意两个代表给出相同结果。无对应时刻或无合法对象时置假。由此 (1) 成为一条固定的有限递归公理，不必预先知道模型的 $\Lambda$ 或任何串长。$G,r,\Lambda$ 也可作为普通实数码参数传递，调用时重复同一批参数。

**First。** 这里不要求 $L$ 对含外部 $Q$ 的公式闭合。直接在 $L$ 内求解 (1)。编码后的 $(U,s)$ 全在 $M$。称一个 $L$ 集为截至某时刻的解，如果它是 $M$ 的子集且在相应初段每行都满足 (1)。两个解在公共初段一致，否则取最早的不同键。在 $L$ 中分离出恰好在某个解中得到肯定回答的那些对，只使用该解所覆盖的行。若存在尚无解的时刻，取最小的 $U$。刚才分出的表在 $U$ 前正确，按 (1) 添加第 $U$ 行又可用一次对 $M$ 的分离，矛盾。这给出全部 $\Gamma$ 的一份 $L$ 集。该拼合也可对照 [SetTreeSolution.Process](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/SetTreeSolution.lean)，这里使用的是变长的正规字串序。

## 5　闭合点、换价和应用

取任一给定的内部有限批参数和标记。要同时满足以下两个要求。

1. 低表有失败证书时可取低证书。
2. 对低时刻和低的指定字段，任意给定的数码表在相应 $\Gamma$ 行有见证时，可保留指定字段重取低见证。

这里低表示除顶标志外的所有序数小于某个待定的 $\delta\in\mathcal D$。对每个 $\eta\in\mathcal D$，暂只考虑输入低于 $\eta$ 的请求，包括任意大的数码。它们由数码和低于 $\eta$ 的内部有限字串组成。$\eta$ 在 $M$ 有可数性见证，因此用数可以覆盖所有请求。对有解的请求取能容纳某个见证的最小严格高度，无解者取 0。每个候选证书或见证的数据都只有内部有限多个序数，确有这样的高度。第 3 节给出全体所需高度的统一严格界。

取严格大于 $\eta$ 和上述所有高度的最小序数 $F(\eta)$。它可定义，无需让某一固定枚举出现在定义中。由一个超过参数及 $\Lambda$ 的起点开始，在数上逐次应用 $F$。第 2 节的内部有限打包和数归纳给出每一有限步的唯一结果，因而迭代的第 $n$ 项是可定义的。第 3 节再给出全部迭代值的最小严格上界 $\delta\in\mathcal D$。任一低于 $\delta$ 的内部有限请求有最大的实际序数，故已低于某个迭代项。下一步就给出所需的低见证。这个证明对 First 情形只使用 $L$ 内的公式。

于是 [B 的幂](B-powers.md) 用到的推理在此背景中都可进行。

- 第 3 节的降价比较是逐项字典序比较。第 4 节的换段与末对压缩用 (1)、时刻归纳及上述恰好两个闭合条件。对失败证书长度的归纳用第 2 节的数归纳。所有有限记录的连接、换名和截断可在 $M$ 完成。
- 第 5 节的附件复制和第 6 节的根切点、正切点处理仍只用固定的图算术，列表秩的严格下降在 $M$ 内成立。对列表秩作带参数归纳合法，因为它取值于 $\mathcal D$。各段上限用 $\Omega$ 的数标志表示。
- 第 7 节启动得到 $B^{[n]}\in G$ 对内部所有 $n$ 成立，继而 $X\in G$。First 情形的这个结论只涉及同一个 $M$ 和自然数，因而可以移到整个辅助模型中。

最后取 $X$ 的有限展开历史树的 Kleene–Brouwer 序 $P$，较长延伸在前。无效码按数序置于有效码以前。可直接使用本原递归验证的计算历史。对每个有效结点，所到的图在 $G$ 中，沿真延伸 $j(r(\cdot))$ 严格下降。因此整棵树在辅助模型内无分支。若有无最小元的非空实数子集，按与该集合相交的最左子树逐层下降，交集仍无最小元。用数归纳和概括就得到分支，矛盾。故 $P$ 的实数归纳句在任一上述模型中成立。这里辅助演算本身包括真算术，不需另作真算术守卫。

按[带串辅助演算的估计](e0-compiler.md)，$\operatorname{ot}(P)<\rho(Z_3)$。在外部，$P$ 中有效根的前段至少与 $R(X)$ 一样大，因为每个子项的全部展开位于父项之前，且基本项共尾。故
$$
 R(03011)\le\operatorname{rk}_P(\mathrm{root})<\operatorname{ot}(P)<\rho_{\rm e0MN}(Z_3).
$$

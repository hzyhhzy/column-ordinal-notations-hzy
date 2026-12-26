# ARD、ARD2 与弱岩浆 ω-Y 的比较

**结论。** 按标准生成域的序型计，外顶端不算在内。ARD、ARD2 用 hzyhhzy 仓库现行轮廓版，ω-Y 用无提取的 weak magma。记 $B=[][(0,0,1)]$，其 ARD2 计数是 $(1,3)$。则

$$
\boxed{
 \alpha_{\rm ARD}
 \ \le\ \rho_{\rm ARD2}(B)
 \ <\ \alpha_{\rm ARD2}
 \ <\ |G_2|_{\rm WO}
 \ \le\ \rho_{\omega\text{-Y}}(1,6)
 \ <\ \alpha_{\omega\text{-Y}}.}
$$

- 左边到 $\alpha_{\rm ARD2}$ 为[已有的标准域嵌入](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard-le-ard2-13.zh-CN.md)，需连同两端的新旧同构一起使用。
- 中间 $\alpha_{\rm ARD2}<|G_2|_{\rm WO}$ 是下文的**新纸面论证**。其中 $G_2$ 是带穷尽公理的二维薄 Gap 理论。
- 右边使用 Phyrion1343 的 [Gap 维数上界](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Conventions.lean#L63-L75)。该库的零基编号为 $i=1$，所以 $G_2$ 的 WO 上确界是 $\mathrm{pto}(1)$，上界是 $b(4)=\rho_{\omega\text{-Y}}([1,4+2])$。$[1,6]$ 本身在生成域内。
- [附录 A](SRD.md) 用同一种方法的局部版本推出 $\alpha_{\rm SRD}\le |O_2|_{\rm WO}$，须分别给每个固定的起始宽度取表。

**进一步的上下界。** [正图反射](ARD-bands.md)、[双键演算](ARD-two.md) 和[混合时钟](G-mixed.md)给出较紧的链。这里 $G_1$ 表示一维理论，$R$ 为原版 iBLP 严格初段秩，$A_2$ 是 ARD 的二列种子。
$$
\begin{aligned}
 R(02)=\rho_{\omega\text{-Y}}(1,4)
   &< |G_1|_{\rm WO}<\rho_{\rm ARD}(A_2)<\alpha_{\rm ARD}
    <\alpha_{\rm ARD2}<\rho_{\omega\text{-Y}}(1,5),\\
 \mu(2,1)&<\alpha_{\rm ARD2}<\mu(2,2)<R(030111[2][10]).
\end{aligned}
$$
参见 [iBLP 对应证明](IBLP.md)。这些式子也都是新纸面推导，后两篇演算均涉及上游辅助语言的改写。

**与第 5 问相接。** [共用首边的块](shared.md)给出更高的共同下界。取 $D''=030120000111111111112001$，即在 $030120000$ 后按 11 次 $[1]$、再依次按 $[2][0][0][1]$。令 $W=()(1:\omega^\omega)(2:\omega^\omega+\omega)$。则
$$
 R(03011)<R(D'')<\rho_{\rm e0MN}(W[24]),\qquad
 R(D'')<|\mathsf{KP}_\omega+\exists\omega_1|_{\rm WO}.
$$
这部分依赖[带附件的同父叶](B-powers.md)、[两种模型中的读表](B-axis.md)及[较短 e0MN 起点](e0-short.md)。

下文没有把新比较标成 Lean 结果。所需的跨记号推理集中在 G₂ 模型内如何取得 ARD2 的表示，尤其是顶端行表。计算复核只检查有限的列操作。本文没有求最佳 ω-Y 上界，也没有主张两个系统的某种逐指标翻译。

## 1　为何只需二维格

[ARD2 旧版良序证明](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard2-legacy-well-ordering.zh-CN.md)的反射关系可按三项 $(b,K,T)$ 排序，依次为右端点、行锚、根。行锚和根都可能是当前列自身。把三项全部放进外层时钟会多花一维。本文把 $b<a$ 的实端点行全部放进旧部的同一个**可定义类**。只有 $b=a$ 的虚端点行需要在旧部外递归。$a$ 是旧部的序数高度。虚端点只需 $(K,T)\in(a+1)^2$。

这里不能直接套用 [Bands.lean](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/OmegaPTO/Bands.lean) 的现成反射公理。它要求键非降，且非顶坐标至多等于父。ARD2 可有 $T<K$，也可有 $x<K<b$，其中 $x$ 是父。下面重新构造允许这两种情形的表。拼接则直接验证[现行 ARD2 规则](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/ARD2/definition.zh-CN.md)。

### 模型内的资源

固定 $G_2$ 的任意模型 $M$。头部记作 $A$，$a=\operatorname{Ord}^A$。以下的序数、自然数、有限串和函数均按这个模型理解。既允许非标准数，也允许内部序数从外部看不良基。使用以下几条已在上游分离出来的性质。

1. $A$ 是 $M$ 的传递集合，二者共用 $\omega$。头部有纯成员语言的全分离、替换、基础，以及配对、并集、无穷、选择、遗传可数性和内部可构性。外层只取有界分离、基础、配对、并集等基本公理。参见 [Outer](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Outer.lean) 和 [Universe](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Theory.lean)。把一个固定的纯集合公式的量词相对化到 $A$ 后，就得到外层有界公式。$A$ 内部按集合序数的递归由替换和分离给出，无需幂集。
2. $M$ 中没有从 $\omega$ 到 $a$ 的集合满射。对每个 $\omega<y<a$，有可一致选取的旧满射 $e_y:\omega\to y$，其选取关系在外层有界可定义。这里直接使用 [HullCatalog.listings](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/HullListings.lean)，其中选择的是旧可构描述最小的满射。只需要逐点的可定义性。
3. [GridFormula](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/GridFormula.lean)、[Layout](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Layout.lean) 和 [PacketTower.Data](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/PacketTower.lean) 提供下节所用时钟和实际层图。层上的 Def 包含用固定公式和本层参数定义出的子集。我们只用标准长度公式的正确性，公式里的量词可遍及所有内部对象。

反复用到下述有限性事实。给定外层有界判定 $P$ 和一份旧有限串，可以在 $M$ 中对其内部长度归纳。若需一份满足 $P$ 的新有限串，起点在 $A$ 中，且每个已得到的前缀都可在 $A$ 中再接一项，则对“存在这样的旧前缀”作外层有界归纳即可。这里只量化 $A$、$\omega$ 等已给集合。内部长度即使非标准也不需外部逐项选择。

## 2　反射表和 SELF 的解释

图 $D$ 有宽 $m$，每条内部关系为 $(h,t,p,j)$，表示第 $j$ 列有行锚 $h$、根 $t$、父 $p$，其中 $h,t\le j,\ p<j<m$。端点模板 $N$ 由三元组 $(h,t,p)$ 组成，$h,t\le m,\ p<m$。这些是有限自然数数据，取旧部的内部编码。允许任意这类有限关系集，因此列中多余记录不妨保留或删除。

给定严格递增标签 $\omega<f(0)<\cdots<f(m-1)<b$，设 $\widehat f_b(m)=b$，其余 $\widehat f_b(i)=f(i)$。定义

$$
\begin{aligned}
 \operatorname{Rep}(D,f)&\iff
  \bigwedge_{(h,t,p,j)\in D}R_{f(j)}(f(h),f(t),f(p)),\\
 \operatorname{End}_b(N,f)&\iff
  \bigwedge_{(h,t,p)\in N}R_b(\widehat f_b(h),\widehat f_b(t),f(p)),\\
 \operatorname{Low}_{b,P}(N,f)&\iff
  \bigwedge_{(h,t,p)\in N}(\widehat f_b(h),\widehat f_b(t))<_{\rm lex}P .
\end{aligned}
$$

内层的 SELF 是当前实际标签 $f(j)$。模板中只有下标 $m$ 表示虚端点。普通下标即使恰好读到控制父 $x$，反射后仍须读新的普通标签。

对 $P=(K,T)\in(b+1)^2$，规定 $R_b(P,x)$ 成立当且仅当 $\omega<x<b$，并且满足以下条件。

> 任取旧码 $D,N,c,f$，$c<m,\ f(c)=x$，标签严格递增且在 $(\omega,b)$，并满足 $\operatorname{Rep}(D,f)$、$\operatorname{Low}_{b,P}(N,f)$、$\operatorname{End}_b(N,f)$。则有旧码 $g$，严格递增且在 $(\omega,x)$，保持 $g|c=f|c$，并满足 $\operatorname{Rep}(D,g)$ 与 $\operatorname{End}_x(N,g)$。

允许性检查只用于输入。对相同 $x,b$，若 $Q\le_{\rm lex}P$，则 $R_b(P,x)\Rightarrow R_b(Q,x)$。在固定行降低根，或降低行后将根一直重置到 $b$，均由这一性质得到。

输入内部关系和所有输出关系只读右端点严格小于 $b$ 的表。输入端点关系只在通过 $\operatorname{Low}$ 检查后读取，即只读同端点的严格早行。这个求值次序保证以下递归是因果的。

### 2.1　实端点在 $A$ 内按需计算

固定 $b<a$。在 $A$ 内按字典序枚举 $z\le b,\ k,t\le z$，每行用分离在 $z$ 中取所有满足前述定义的 $x$。指数集是旧集合良序，行算子是一个固定的纯一阶公式。由头部递归定理，每个 $b$ 的相应表存在于 $A$，且两张表在共同部分相同。具体地，两个正确前缀若有分歧，就取首个分歧行，因果性马上排除。对每个位置汇合此前的唯一前缀，只用头部替换。此处的标签元组和请求都在 $A$ 内取，程序和自然数的编码也可在其中处理。

因此 $R_{<a}$ 由一个固定的纯公式在 $A$ 上一致定义，外层只须将该公式相对化到 $A$。不需从外层收集一族长度 $a$ 的历史。即便 $k=z$ 或 $t=z$，相同的头部定义也仍适用。

### 2.2　虚端点恰用二维格

计算 $R_a(P,x)$ 时，所有普通标签都在 $a$ 以下。坐标 $a$ 用旧部可编码的特殊标记 $\star$，普通 $z<a$ 与之用不同的标签区分，例如编码成 $\langle 1,z\rangle$ 与 $\langle0,0\rangle$。于是所有候选 $(P,x)$ 串均可编码为 $A$ 的元素。虚端点请求中，公式 $\operatorname{Rep}$ 和输出 $\operatorname{End}_x$ 直接用 2.1。输入 $\operatorname{End}_a$ 只问严格较早的 $(P',x')$。所得一行的判定记作 $F(P,x,H)$，$H$ 表示先前的真位。它是以 $A,a,\omega$ 和给定前表为参数的外层有界公式。真假均可查询，且不依赖于不早于 $P$ 的任何位。

**时钟安排。** 固定供给公理的内部数 $N=1$。格长和截止高度按原定义分别是
$$
 d=(a+1)^2\cdot2,\qquad C=a^2\cdot44 .
$$
取格图上顶点 $(0,K,T)$ 的序号 $i(P)<d$，标记 $\star$ 在格坐标读成 $a$。这里高位是 $K$。另有 $j_*=i_{\rm grid}(1,0,0)$，故即使 $(K,T)=(a,a)$，仍有 $i(P)<j_*<d$。对任意 $i<d$，层图给出
$$
 s_i=(a+\omega)+\omega\cdot i<C,\qquad s_i+\omega<C .
$$
$s_i$ 严格递增，且都是大于 $a$ 的极限位置。正式时钟由模型中的运算图读出，见 [PacketClock](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/PacketClock.lean)。写 $L_i$ 表示模型中位置 $i$ 的载体，$L_a=A$。在 $s_{i(P)}$ 处取候选表所在的层，记作 $U_P=L_{s_{i(P)}}$。这一层是传递的，包含 $A,a,\omega$ 作为元素。其头两个后继均在每个稍晚格位的起点以前，包括最后一行之后预留的格位。这里的 $i(P)$ 只用来保证预算，无须放进 $F$ 的参数。

**写入正确前缀。** 对 $P$ 的一个候选前表 $H$，$\operatorname{Valid}(P,H)$ 要求对每个 $Q\le P$ 及 $x<a$，
$$
 (Q,x)\in H\quad\Longleftrightarrow\quad F(Q,x,H).
$$
只查询合法码，忽略其余对象。这个检查是外层有界的，且每个真位的码都属于 $A$。任意两个正确前缀在重叠部分一致，因为可用有界分离逐坐标最小化首个分歧键，或在每个坐标没有普通候选时取最大标记。这里不依赖于格序在模型外部良基。

若每个 $Q<P$ 都有一份正确前缀在 $L_{s_{i(Q)}+2}$ 中，则这些表逐一属于 $U_P$。对严格较早的位，令
$$
 E_P(Q,x)\quad\Longleftrightarrow\quad
 Q<P\ \land\ \exists H\in U_P\
   [\operatorname{Valid}(Q,H)\land (Q,x)\in H].
$$
每个旧位由其对应行的一份正确表保证有来源，所有此类来源又彼此相容。把 $E_P$ 直接代入 $F(P,x,-)$，用所得真位补上当前行。连同 $E_P$ 表示的旧位一起，这是 $A$ 的一个可定义子集。$U_P$ 作为参数已在 $L_{s_{i(P)}+1}$ 中，所用有界公式对该传递层绝对。用一次 Def 即得 $L_{s_{i(P)}+2}$ 中的正确前缀。若本行是最小行，$E_P$ 为空，构造同样有效。

在一份固定层图上，“$L_{s_{i(P)}+2}$ 中有正确前缀”是有界测试。读格位、时钟和层载体时只查已给图，相关量词由这些图、截止高度及其有限次并集界住。因此若有失败行，可逐坐标最小化取最早失败行，上段构造排除之。这与 [RowRecStages](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/RowRecStages.lean) 和 [RowRecBuild](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/RowRecBuild.lean) 的两后继做法一致。本文的行算子使用 2.1 和两个全上下文坐标，无额外带号。取 $(\star,\star)$ 行的前缀，便得到完整的 $R_a$。

## 3　共同的反射点如何取得

本节也适用于附录的一维局部表。只用上节的外层有界读法、头部有限对象、旧序数的统一枚举和 NoEnum。避开对一个非标准长模板逐项书写外部公式的做法。

### 3.1　可数个有界可定义的要求可以一起限高

设 $P(n,v)$ 为有界公式，对每个内部自然数 $n$ 在 $\omega<v<a$ 有解，且对 $v$ 向上封闭。则有 $v<a$ 同时满足全部 $P(n,v)$。

事实上每个 $n$ 都可取最小解 $v_n$，这个关系仍有界。如若无公共解，则这些旧序数在 $a$ 中无界。用 1 节的 $e_{v_n}$，在 $A$ 中有界分离出所有
$\langle\langle n,i\rangle_{\mathbb N},e_{v_n}(i)\rangle$。
这里 $\langle n,i\rangle_{\mathbb N}$ 是内部自然数配对。每个候选有序对都是旧对象，所得整个图是**外层**集合，给出 $\omega\twoheadrightarrow a$，矛盾。这个论证允许公式参数含 $R_a$，不要求把 $R_a$ 收回头部。

### 3.2　两类要求

对 $\omega<u<a$，要求 $v$ 满足 $u<v<a$ 且完成下列两类任务。

- 对一份有限 $D,N,c$ 及一个长度 $c$、值在 $u$ 以下的固定标签前缀，若存在严格递增 $f$ 在 $(\omega,a)$ 内延长它，满足 $\operatorname{Rep}(D,f)$ 与 $\operatorname{End}_a(N,f)$，则有这样一份 $f$ 全在 $v$ 以下。这里不指定 $f(c)$ 或控制键。
- 对 $x<u$ 和坐标各为 $\star$ 或小于 $u$ 的 $P$，若 $R_a(P,x)$ 的反射要求失败，即存在合格输入 $D,N,c,f$ 满足 $f(c)=x$ 却没有所需输出，必须能取到一份 $f$ 全在 $v$ 以下的失败见证。

任务的输入能由内部自然数穷尽。图形是有限自然数数据，至于作为参数的有限旧标签串，可在 $A$ 内用某个旧枚举 $e_u$ 逐项取最小原像再编码。无需把未来的见证预先编进输入。每个任务单独有界，因为见证里只有一份旧有限串。空串取任意低界。任务向上封闭，故 3.1 给出共同的 $v$。令 $h(u)$ 为最小的这类 $v$，它的图有界可定义。

给定任意 $\gamma<a$，从 $u_0>\max(\omega,\gamma)$ 迭代 $u_{n+1}=h(u_n)$。每个内部有限前缀存在于 $A$，由外层有界归纳证明其存在性和唯一性。任意 $u_n$ 都用“有一份长度 $n+1$ 的旧轨道”读取，故仍有界可定义。如 3.1，序列有旧上界。取 $\delta<a$ 为最小上界。严格增长给出 $u_n<\delta$，且每个 $z<\delta$ 都小于某个 $u_n$。即便参数是非标准长度的旧有限串，只要全低于 $\delta$，其最大项也低于 $\delta$，因此全低于同一个 $u_n$。于是两类任务把输入界和输出界都改成 $\delta$ 依然成立。

称满足这两项闭合的 $\delta>\omega$ 为好点。好点有界可定义，且在 $a$ 中共尾。

### 3.3　两种 SELF 分别搬运

把 $\delta$ 以下的普通坐标保持，将端点坐标 $\delta$ 替换为 $\star$，记这个保序代换为 $\iota$，在两个坐标上分别作用。对任意好点 $\delta$，有

$$
 R_\delta(P,x)\quad\Longleftrightarrow\quad R_a(\iota P,x),
 \qquad x<\delta,\quad P\in(\delta+1)^2. \tag{1}
$$

假设失败，用有界分离取字典序最小的分歧 $P$。所有严格早键都满足结论。$\omega<x$ 的守卫在两边相同。

- 若右边成立，给定 $\delta$ 处的合格输入。模板各端点需求都严格早于 $P$，故可改读 $a$。所有普通标签都低于 $\delta$，所以严格早于控制键的条件也保留。反射输出在 $x$ 以下，只读共同的实端点表。它就是左边所需的输出。
- 若左边成立而右边失败，第二类任务取出一份失败见证，所有标签都低于 $\delta$。对其端点模板逐条用早键一致性，得到 $\delta$ 处的合格输入，左边产生的实端点输出排除了失败。

这证明 (1)。控制可为 $(\delta,t)$、$(k,\delta)$ 或 $(\delta,\delta)$，也可完全没有 SELF。没有先假设整张普通表与顶端对齐。

进而
$$
 \forall P\in(a+1)^2\quad R_a(P,\delta). \tag{2}
$$
任意测试输入有 $f(c)=\delta$。第一类任务给出一份保持 $f|c$ 的证书 $g$，全低于 $\delta$，保有内部关系和指向 $a$ 的端点模板。此时用 (1) 把端点读成 $\delta$ 即为所求。这里**不需要** $g(c)=\delta$，也不要求输出重新满足原允许性。

故任意两个好点 $u<v$ 都满足 $R_v(v,v,u)$，先用 (2) 于 $u$，再在 $v$ 处用 (1)。任意内部自然数 $m$ 都有一份 $m$ 项的递增好点串在 $A$ 中，用 1 节的有界归纳即可。这些好点给出了 ARD2 的每个种子 $A_m$ 的表示。更一般地，任意合法宽 $m$ 图都有表示，因为最大键 $(v,v)$ 可弱化到该列任一合法键。

## 4　直接验证新版 ARD2 一步下降

对轮廓每个记录 $(k,p,q)$，只要求
$R_{f(j)}(f(k),f(q),f(p))$。
这就是 2 节的内部关系 $(k,q,p,j)$。不需要在计算中补回被删除的边。下面证明任意给定末标签 $\beta$ 的表示都能给每个孩子找到末标签严格低于 $\beta$ 的表示。

删末列显然。否则设原末列号 $x$，控制为末记录 $(K,c,T)$，宽差 $L=x-c$。对整数 $r\ge0$ 令
$$
 \phi_r(i)=\begin{cases}i&i<c,\\ i+rL&i\ge c,\end{cases}
 \qquad c_r=\phi_r(c),\qquad N_r=\phi_r(x).
$$
展开保留前 $x$ 列，再追加 $n$ 块。已完成 $r$ 块时，前 $N_r$ 列具有标签 $f<\beta$。在 $i<x$ 读 $v(i)=f(\phi_r(i))$，令 $v(x)=\beta$。保持两个不变量。

1. 在 $v$ 下原前 $x$ 列的所有关系都成立。
2. 原末列在虚端点 $\beta$ 下的所有关系都成立，两个 SELF 同时读 $\beta$。

初始取原表示的前缀，二者成立。设 $u=f(c_r)$，控制给出
$R_\beta((v(K),v(T)),u)$。
在宽 $N_r$ 的模板中放入原末列非控制记录的 $\phi_r$ 像，再加入控制在**搬运以后**的实际前驱。

- 旧非控制记录的键严格低于原控制，地址搬运和虚标签读取保持严格性，故其模板关系满足。
- 若 $\phi_r(T)>0$，新根取 $\phi_r(T)-1$，行取 $\phi_r(K)$。新根取值严格小于 $v(T)$。即便它落入刚插入的地址空隙，此结论仍成立。
- 若 $\phi_r(T)=0<\phi_r(K)$，取 $\phi_r(K)-1$ 和根 $N_r$，即新接缝自身。其行值严格降低，所以根可以读 $\beta$。若两者都为零则无前驱。

两种前驱的父都是 $c_r$，故由控制关系弱化即可。以上全是允许需求。用反射取得 $g$，仍表示前 $N_r$ 列，全部标签小于 $u$，并保持 $g|c_r=f|c_r$。接缝模板此时指向实端点 $u$。

令
$$
 f'=g\mathbin{\frown} f[c_r,N_r).
$$
这是严格递增且全在 $\beta$ 以下的串，$f'(N_r)=u$。对每个 $i<x$ 有
$$f'(\phi_{r+1}(i))=f(\phi_r(i)). \tag{3}$$
左侧若 $i<c$ 使用固定前缀，其余使用刚接回的尾部。于是新接缝上，模板两种 SELF 都已重绑到 $u$。原 $C_c$ 的来源记录取 $\phi_{r+1}$ 搬运，其行或根若为 $c$，由 (3) 也准确读成 $u$，与模板相容。取轮廓只删边。所有内部来源列由 (3) 搬运。保留的原末列虚关系下轮仍读 $\beta$，所以两个不变量都恢复。归纳至 $r=n$ 就有整份孩子的表示。该归纳只涉及旧码和给定关系的有界查询，适用于非标准 $n$。

特别要区分两个端点。实际接缝的 SELF 由 $\beta$ 降到 $u$，下一轮尚未使用的原末列模板的 SELF 仍读 $\beta$。将它们混为一处会破坏第二个不变量。

## 5　从下降到一个 $G_2$ 可证的递归良序

先把有限图之间的比较和量词范围说明清楚。零图取 $\mu(0)=0$，非空图取
$$
 \mu(D)=\min\{\beta<a:\exists f\in A\
  [f\text{ 表示 }D,\ f(m-1)=\beta]\}.
$$
只需有表示的图。第 3 节保证其中包含全部种子。$\mu$ 由 2.1 中的实端点关系给出，在外层有界可读。第 4 节说明每次非零图的实际展开都严格降低 $\mu$。等式 $0[n]=0$ 不算一步。

**可比性。** 同一图 $H$ 的两个内部有限后代按有限展开可达性可比。若不然，在有表示而含反例的 $H$ 中最小化 $\mu(H)$。内部路径为自然数码，故这是外层有界分离。两条路径都必须非空。头一步分别走到 $H[i]$ 与 $H[j]$，它们都是 $H[\max(i,j)]$ 的完整列前缀，故可通过删列取得。这个严格较小的孩子又含同一对反例，矛盾。列序在实际一步严格降低，可从原末列最先减少的控制父处直接看出。因而同一锥中列序严格较小蕴含 $\mu$ 严格较小。任意两种子都有共同种子祖先，即取较大列长的种子。该论证也适用于固定种子的一整个锥。

**呈示程序。** 在全数域上令 $0$ 为单独添加的最大点。正码 $z+1$ 解出一个种子编号和一份有限展开下标串，按实际规则执行后得到图 $D_z$。可用自然数配对、长度及逐项解对来使每份脚本都有代码。把正码按 $(D_z,z)$ 字典序排列，第一项比较的是正式列序。合法性、有限层的字典比较、一次展开、按脚本迭代全部本原递归。程序可直接由零、后继、投影、配对、复合、本原递归拼出，不使用无界搜索。特别地，无须判定任意输入图是否标准。

这里选择的是把这些具体运算逐一编入上游程序语法的程序号。在旧部中，对每个固定的语法构造用其定义方程，遇本原递归就在旧部对内部自然数做归纳。于是程序对任意内部数的读法与上述操作一致，严格线性也在那里成立。参见 [BareRun](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/BareRun.lean)、[Eliminate](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Eliminate.lean) 和 [Original.valid_wo](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Original.lean#L43)。仅在标准数上碰巧算对的另一个程序号不够用。

在 $M$ 中给定任一非空的已有数集 $X$。若它含正码，在 $a$ 中分离出 $\{\mu(D_z):z+1\in X\}$，取其中最小者，再在取这个值的码中取最小自然数。不同标准生成图的 $\mu$ 值不同，因此所得正是原呈示下的最小元。若无正码，最大点 $0$ 是唯一元素。相同论证应用到任意内部实数所编码的假想严格降列的值域即得矛盾。无需假定所有外层实数都属于旧部。由上游良序句读法和一阶完备性，这个全数域呈示的 WO 在 $G_2$ 中可证。

在通常自然数上，正码的序是实际标准良序上的非空自然数子序列之和。这里可直接引用 [ARD2 的既有 Lean 良序结果](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/lean/ARD2/README.zh-CN.md)。每个标准图任选其最小脚本码，就得到整个标准域的严格序嵌入。加上的最大点严格在像上方，于是由 [Original.rank_le](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/CofinalRows.lean#L62) 得
$$
 \alpha_{\rm ARD2}+1\ \le\ \operatorname{otp}(\text{呈示})
 \ \le\ |G_2|_{\rm WO}.
$$
这证明开头链条中需要的新严格不等式。

## 6　复核与范围

- [有限核验程序](check.py) 只读调用原始 ARD2 与隐根 SRPD 展开器，独立记录每一块的源列、虚端点、模板、借位与新端点，核对第 4 节及附录的组合恒等式。运行方式为在工作区根目录执行 `python -B papers/ard/check.py`。结果见[运行记录](check-results.json)。
- 可在 [R5WEquality.endpoint](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/Proof/R5WEquality.lean#L10) 处把 $\alpha_{\omega\text{-Y}}$ 换成 BTBMS 的 $3211$ 严格前段秩，从而得到 ARD、ARD2 都在该点之下。没有借用 BTBMS 全局良序。
- 参考快照为 [hzyhhzy/column](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/7dfb848bd0f30da536f13da895e47091f45ef433)、[Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8) 及 [zball-bz/IBLP-PTO-Lean](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102)。上游 Lean 定理按源码引用。本文没有重构建整套上游 Lean 工程，也没有生成新的跨系统 Lean 证书。

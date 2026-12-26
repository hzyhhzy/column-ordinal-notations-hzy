# 两个弱递归理论的可证良序序型

**结论（本文的纸面推导）。** 用 $W_0$ 指 zball-bz 的 `GapNext.Weak.W`，$W^-$ 指 Phyrion1343 的 `WeakTR.Source.theory false`，$O_2$ 指两块的开放截断 `Reglue.loose 0`。则

$$
 |O_2|_{\rm WO}=|W_0|_{\rm WO}=|W^-|_{\rm WO}
 =\rho_Y(1,3,4,2,5,8,10,4,9,14,17,10).
$$
第一个等号见 [WeakExact.exact_pto](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/WeakExact.lean)，最后一个等号见 [WeakTR.theta_exact](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR.lean)。这里补中间一步。两个工程的 WO 句、程序域与证明演算有差异，需要分别处理。下文只比较上确界。

## 1　相同的低型语义

两边的数与实数使用同一组程序关系、数公理和自然数序上的集合归纳。两边都允许两类低型概括，即按只量化数和实数的公式取数集、取实数族，允许三类自由参数。[zball 的模型接口](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/WeakTheory.lean)采用三类外延对象。[Phyrion 的公理表](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR/Source.lean#L100)和[模型化简](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR/Normal.lean)允许名字重复。取数相等的商，实数按有相同成员取商，类按有相同的“数、实数”成员对取商。公理 `ext` 保证实数代表的选取不影响成员关系，低型公式在商上保真。对同一外延类的不同名字也一样，因为低型公式只查询成员对。反向可直接使用外延域。可用 [Base.lean 的 comp、classes、tr](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR/Base.lean) 读出这些语义公理。

从 $W_0$ 模型构造 $W^-$ 模型时，以每个已有族 $A$ 在下列地址的取值为一个二元类

$$
 C_A(i,X)\iff t(i,X)\in A,\qquad
 t(i,X)=\{\langle0,i\rangle\}\cup\{\langle1,n\rangle:n\in X\}.
$$
这是 [WeakCodes.address_body](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/WeakCodes.lean) 的实际单射。类概括翻译成只在合法地址上取值的族概括。反向将每个已有二元类 $C$ 的第零截面 $\{X:C(0,X)\}$ 作为族域中的元素。任意用到其他数截面或打包地址的族，均可通过一次二元类概括放进第零截面。两种翻译都保持数集，允许低型公式对编码作存在量化，且不增加类量词。

两边时钟都由实数 $I,E$ 给出，域是数的子集。良序测试都只检查模型已有实数所给的非空子集，先后由 $\langle j,i\rangle\in E$ 判定。若 $W_0$ 给出解 $F$，取 $C(i,X)\iff i\in I\land t(i,X)\in F$。则第 $i$ 行以前的二元历史恰为编码历史在合法地址上的限制。域外行取空，其历史按 $j\in I\land j E i$ 用低型概括取得。这也满足 $W^-$ 对域外行的要求。反向，将二元解 $C$ 打包为仅含 $t(i,X)$ 的一元族。把步进式中 $z\in G$ 逐项改成“存在 $j,X$，$t(j,X)=z$ 且二元历史在 $(j,X)$ 为真”。新历史就是 [WeakAxiom.Restricts](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/WeakAxiom.lean) 所规定的精确限制。用新变量避开输出和参数槽即可。对步进式作结构归纳得解方程。全程不用选择，也不假定模型的自然数对外标准。

由各自完备性，关于指定程序的同一数集归纳句在两边等价。若在两边临时加入相同的真一阶算术句，此论证照旧成立。

## 2　为什么 WO 句的差异不改变上确界

$W^-$ 以全自然数域上的 `Presentation` 为输入，只要求内部证明数集归纳，外部保证该程序给出实际递归良序。$W_0$ 的 [Declared.Order](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/DomainCode.lean) 允许递归子域，内部还要求线性。不能直接沿用同一程序并声称另一边也证明线性。

对任意一边已证的实际递归良序，临时加入真的一阶算术。子域版先把非法码按自然数序放在所有合法码前面，得一个全域程序 $P$，序型不减。由 [Descent.declared_real](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/Gap/Descent.lean#L274) 和填充，得到 $P$ 的归纳。全域版已有归纳。

接着在两种情形都使用 [Recode.full_domain、padded](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/Recode/Presentation.lean)。为 $x$ 附上程序计算至 $\langle x,x\rangle$ 所有输入都结束的最小时间证书，只认正确证书，比较时用两份时间之和。再把无效码按自然数序放在前面。所得无搜索全域程序 $A$ 满足 ${\rm ot}(P)\le {\rm ot}(A)$。在加了真算术的任一模型中，证书边投影为原边，把“原点的所有有效名字均已通过”用作原归纳中的集合即可得到 $A$ 上的归纳。详见 [Recode.transfer](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/Recode/Transport.lean)。因此在另一边加真算术也可证这份归纳。

最后在目标理论内删除临时真算术。目标为 $W^-$ 时，[guarded](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR/Guard.lean#L14) 给出全域程序 $B$，有强 WO 证明且 ${\rm ot}(A)\le {\rm ot}(B)$。目标为 $W_0$ 时，[from_induction](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/Recode/Equivalence.lean#L46) 给出原始递归呈示及严格更大的序型。两处假设均只需无搜索指标、归纳证明和各自的底座。由此两个方向逐份得到不小的可证良序，取上确界即得结论。

这一步使用两套已有 Lean 引理作为输入，桥接论证没有作联合 Lean 编译。它把题中末位为 10 的 Y 词与 $O_2$ 对齐，还需独立证明某个记号系统恰好达到这个理论的序型。

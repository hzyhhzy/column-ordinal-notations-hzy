# BTBMS 与 BLBMS v2 的 iBLP 上下界 · [English](interval.md)

[Lean 总定理](lean/Interval/Bounds.lean) · [运行复验](lean/README.zh-CN.md) · [对照表](../ordinal-comparisons-20261226/ORDINALS.md)

记 $R(s)$ 为原版 iBLP 沿操作串 $s$ 到达的图的严格初段序型。每一个数字都是一步，开头的零也执行。下表中的不等式均已在 Lean 4.33.1 中证明。

| 左端 | 关系 | 右端 | Lean 定理 |
| --- | :---: | --- | --- |
| $R(030111)$ | $<$ | $R(030112000111111111120001)$ | `Interval.strict_gain` |
| $R(030112000111111111120001)$ | $<$ | $R(03011)$ | `Interval.below03011` |
| $R(030112000111111111120001)$ | $<$ | $\lim(\mathrm{BTBMS})$ | `Interval.lower_bt` |
| $\lim(\mathrm{BTBMS})$ | $<$ | $\lim(\mathrm{BLBMS\ v2})$ | [`Comparison.bt_lt_bl`](lean/Compare/Strict.lean) |
| $\lim(\mathrm{BLBMS\ v2})$ | $<$ | $R(0302)=\mathrm{PTO}(\Pi^2_1\text{-}\mathrm{CA}_0)$ | [`Placement.upper` 和 `Placement.calibration`](lean/Bound/Placement.lean) |

表中定理名省略 `BLBMS.` 前缀。第二行和第三行从同一点出发。仅凭这些结果，无法比较 $R(03011)$ 与两个极限，也无法比较两个极限与 $\mathrm{PTO}(\mathsf{KP}_\omega+\exists\omega_1)$。两个极限自身的 iBLP 操作串仍待求出。

## 1. 端点和指标

$\rho(X)$ 表示普通 BTBMS 的标准式 $X$ 的严格初段序型。下文按一基打印父列，`()` 与 `(0)` 都表示一列空列，和零列的空矩阵有别。

| 系统 | 从顶元出发的操作串 | 得到的式子 |
| --- | --- | --- |
| BTBMS | `3211` | `()(1^(2,2)(3))` |
| BTBMS | `3212011010010001110101101001000100200101100002100` | `()(1^(2,2)(3))(1,1)(3)` |
| BLBMS v2 | `31101001111110100` | `()(1^(2)())` |

[Marker](lean/Interval/Marker.lean) 核对第一行，[Witness](lean/Interval/Witness.lean) 从第 3 个种子起核对其后 48 步，[SeedRoom](lean/Compare/SeedRoom.lean) 核对最后一行。三处都使用实际展开定义。

设 $P$ 为第一行。由 [cw-ggg 的 3211 等式](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/tree/af781a53d4b69c981321c2ca445356931ba1903e) 及 [zball-bz 的单向比较](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean)，

$$
 R(030111)\le \lim(\text{无提取弱岩浆 }\omega\text{-Y})=\rho(P).
$$

以下只用这个方向。把左侧不等式改成等式还须另用[有限树读入的纸面证明](../ordinal-comparisons-20261226/papers/ard/IBLP.md)。

## 2. 两种前缀操作

取非空列串 $A$ 和后缀 $X$。把 $X$ 中每个父号加上 $A$ 的列数，包括所有附高内部。第一种操作在 $A$ 后直接接上所得后缀。第二种操作再把后缀的每个空列换成指向整个串第一列的单头 `(1)`。用 $A+_0 X$ 和 $A+_1 X$ 表示这两种有限操作。

以下每处都要求参与取秩的项标准。第二式还要求 $A$ 的第一列为空。

$$
 \rho(A+_0 X)\ \ge\ \rho(A)+\rho(X),\qquad
 \rho(A+_1 X)\ \ge\ \rho(A)\cdot\omega^{\rho(X)}.
$$

**展开的相容性。** [Transfer](lean/Interval/Transfer.lean) 证明第一种操作保留非空后缀的每个展开，第二种保留末列非空时的每个展开。停止位置、父列解析和直接所有者都随平移对应。由条件 I，附高内部没有空列，故扫描的键通过同一个严格递增变换传送。源列原为空时，新增的 `(1)` 遇到非空查询必被消耗，遇到空查询则保留，刚好给原来的空输出列作标记。见 [Height](lean/Interval/Height.lean)、[Suffix](lean/Interval/Suffix.lean) 和 [Loop](lean/Interval/Loop.lean)。特殊步中，去掉末头以后若前缀也空，原有的额外一份仍保留，见 [Special](lean/Interval/Special.lean)。

**取初段序型。** 利用 [BTBMS 的共尾性](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Plan/U2.lean) 和第 4 节得到的良序，对后缀的秩归纳。任一前驱都不超过某个展开项，这给出[第一式](lean/Interval/Sum.lean)。在末列非空时还能选严格超过该前驱的展开项，因而可应用序数正规函数的连续性。

若 $X$ 的末列为空，删去它得到 $Y$，则 $\rho(X)=\rho(Y)+1$。第二种操作的结果等于在 $A+_1Y$ 后接 `(1)`。对任一首列为空的 $W$，在其后接 `(1)` 所得标准式的第 $n$ 项是 $n+1$ 份按第一种操作拼接的 $W$。逐项应用第一式后取上确界，至少得到 $\rho(W)\cdot\omega$。这正好处理第二式的后继步。[Product](lean/Interval/Product.lean) 和 [Power](lean/Interval/Power.lean) 给出细节。

## 3. 连续取下一个 ε 数

设 $\varepsilon^+(\alpha)$ 是严格大于 $\alpha$ 的第一个 $\omega^\xi=\xi$ 的解。对首列为空、其余外列非空的 $W$，在其后接 `(1,1)`。若所得项标准，则其第 0 项为 $W$，第 $n+1$ 项等于在 $W$ 后用第二种操作接上第 $n$ 项。这个复制公式由 [Copy](lean/Interval/Copy.lean) 和 [Guard](lean/Interval/Guard.lean) 验证。

记各项的秩为 $\alpha_n$，原来带 `(1,1)` 的式子的秩为 $\beta$。已知 $\rho(W)>0$，故

$$
 \omega^{\alpha_n}\le \rho(W)\cdot\omega^{\alpha_n}\le\alpha_{n+1}<\beta.
$$

由共尾性和连续性，$\omega^\beta\le\beta$。反向由序数幂的正规性得到。因 $\rho(W)<\beta$，有 $\varepsilon^+(\rho(W))\le\beta$。见 [Epsilon](lean/Interval/Epsilon.lean)。

端点表第二行的第 $n$ 项恰为 $P$ 后接 $n+1$ 列 `(1,1)`。因此由 [Chain](lean/Interval/Chain.lean) 与 [Limit](lean/Interval/Limit.lean)，

$$
 \sup_{n<\omega}(\varepsilon^+)^n(\rho(P))
 \ \le\ \rho\bigl(\text{BTBMS }()(1^{(2,2)(3)})(1,1)(3)\bigr)
 \ <\ \lim(\mathrm{BTBMS}).
$$

另一方面，[Digits](lean/Interval/Digits.lean) 按原操作核出 `030112000111111111120001` 是在 `030111` 的六行后接 $(0,1,7)/1$ 与 $(7,8)/1$。两行均无星，点按递增序写。由 [iBLP 的迭代公式](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Tower.lean)，

$$
 R(030112000111111111120001)=
 \sup_{n<\omega}(\varepsilon^+)^n(R(030111)).
$$

这就给出了新的严格下界。端点表第二行的秩是否恰好等于它，本文保留为问题。

## 4. 两个系统的交接

[Compare](lean/Compare/Strict.lean) 采用[切口论文](btbms-cut.zh-CN.md)甲篇的读入方法。给定标准 BTBMS 式，取能读出不小于它的合法式的最小 BLBMS 标准图。列栈控制可见位置，允许的读法能跳过一些头。[种子界](lean/Compare/RoomSeeds.lean) 保证有候选图严格小于 `()(1^(2)())`。最小性来自[全域直接证明](lean/Bound/Strict.lean)给出的良序。

若最小图能读到严格更大的合法式，[对读法的分类](lean/Compare/Reduce.lean)就给出一个仍大于目标且可作普通展开的读法。再由共尾性选取仍高于目标的正下标展开项。[展开模拟](lean/Compare/Simulation.lean) 把它放入更小的候选图，矛盾。由此得到[严格保序嵌入](lean/Compare/Embedding.lean)，从而

$$
 \lim(\mathrm{BTBMS})
 \le \rho_{\mathrm{BLBMS}}\bigl(\text{BLBMS }()(1^{(2)()})\bigr)
 < \lim(\mathrm{BLBMS\ v2}).
$$

切口论文还给出 $\lim(\mathrm{BTBMS})$ 等于 `()(1^(2))(2)` 的严格初段序型。这是另一个更小的式子。该精确等号保留为纸面结果。上述 Lean 嵌入足以推出本页的严格比较。

[直接上界](proof.zh-CN.md)先在三阶理论中处理整个 BLBMS。最后用 [Placement](lean/Bound/Placement.lean) 换成 $R(0302)$，用 [Bounds](lean/Interval/Bounds.lean) 合并上下界。`keys_interval` 还比较了两个极限对应的唯一标准图在 iBLP 键序中的位置，所用的图由存在性选取。

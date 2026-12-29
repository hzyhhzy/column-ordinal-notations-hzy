# 序数记号对照与证明索引 · [English](README.md)

[按大小查 62 个序数位置](ORDINALS.md) · [可筛选的 HTML](ORDINALS.html) · [Excel 工作簿](ORDINALS.xlsx) · [固定版本](sources.json)

表中各列直接给出精确式或上下界。HTML 下载后可以离线按记号选列、搜索序列或 iBLP 地址。要从本地 HTML 跳转到证明，请保留本目录的文件结构。

| 所查序数 | 这批文稿给出的结论 |
|---|---|
| lim(ARD)、lim(ARD2) | lim(Y) < lim(ARD) < lim(ARD2) < ω-Y(1,5) < lim(ω-Y) |
| Y(1,4) | BTBMS `()(1^(2,2),1^(2))` |
| BTBMS `()(1^(2,2))` | 严格介于 Y(1,3,8,9,2,5,13,21,23) 和 Y(1,4) 之间 |
| lim(SRD) | Y(1,3,4,2,5,8,10,4,9,14,17,10) |
| SRD(1,2,4,8,4,2) | 严格大于 Y(1,3,4,2,5,8,10,4,9,14,17,8)，小于等于 Y(1,3,4,2,5,8,10,4,9,14,17,9) |
| Y(1,3,4,3) | 大于 BTBMS `()(1^(2,1))(1,1,1)`，小于等于 BTBMS `()(1^(2,1),1)(2^(3))` |
| lim(TBMS)、lim(Y)、lim(ω-Y) | iBLP 地址依次为 `0221`、`02`、`030111` |
| lim(Y) | BTBMS `()(1^(2,2)(2))` |
| lim(BTBMS)、lim(BLBMS v2) | iBLP `030112000111111111120001` < lim(BTBMS) < lim(BLBMS v2) < iBLP `0302` |

**证据范围。** [BTBMS 和 BLBMS 的严格比较及 iBLP 上下界](../blbms/interval.zh-CN.md)已有 [Lean 证明](../blbms/lean/Interval/Bounds.lean)。其余新纸面论证仍待独立审读。表中引用的上游 Lean 定理只覆盖其各自陈述。特别地，末位 9 的等号、上述两个反查区间内的精确值以及高段两条链的相对排序仍留空。下文给出依赖、限制和论证路线。

这里比较的是**可达标准域的严格初段序型**。记号本身作为自变量时用其严格位置，$\lim$ 取全部标准有限项的序型，不含外顶。一个等式不自动意味着两边逐项取相同下标仍相等，尤其是第 3 节。

本文把上游的 Lean 定理、仓库作者的纸面定理和本次新的纸面推导分开。表中带“新”的结论目前均有本地文稿，未经 Lean 检查，需要连同证明依赖审读。程序只用于发现错误和复核例子。

## 约定

* $Y$ 是带提升的 1-Y。$\omega Y$ 是 cw-ggg 和 zball-bz 使用的**无提取弱岩浆**版本，与 NER 中其他带 weak 字样的选项要区分。
* SRD 用 [hzyhhzy 的隐根 SRPD](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/srpd.py)。BTBMS 取普通版，按 [NER](https://smilelee-lyx.github.io/ne-rewritten/) 一基打印。首空列 `()` 和 `(0)` 同义。BLBMS 取 v2。e0MN 取普通版，均用默认基本列。
* $R(s)$ 从 [原版 iBLP](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/code/iblp_original.py) 的 `initial` 按 $s$ **逐个下标**取项。如 $R(0220)$ 是 `[0][2][2][0]` 后的秩，$[1]$ 是特殊的保长操作。多位下标加方括号。$R(022213)$ 与 $R(02221[3])$ 相同。
* $K=\mathsf{KP}_\omega+\exists\omega_1$ 含无穷、全公式集合归纳，$\omega_1$ 为无从 $\omega$ 满射的首个大于 $\omega$ 的序数。PTO 依指定递归呈示的良序谱取上确界。下文 $T_j=\Pi^2_j\text{-}\mathrm{CA}_0$，注意上标为 2。

## 1. ARD、ARD2、ω-Y

$$
 \boxed{\lim(\mathrm{ARD})<\lim(\mathrm{ARD2})<\lim(\omega Y)}.
$$

更细的夹点是
$$
 \lim(Y)< |G_1|_{\rm WO}< \rho_{\rm ARD}(A_2)<\lim(\mathrm{ARD})\le \rho_{\rm ARD2}(1,3)
 <\lim(\mathrm{ARD2})< \rho_{\omega Y}(1,5)<\lim(\omega Y).
$$

其中 $A_2$ 是 ARD 的两列种子。左端的两步严格号见 [自然数和序数名的读入](papers/ard/G-mixed.md)。中间一步用 [column 仓库的嵌入](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard-le-ard2-13.zh-CN.md)。两端用 [ARD 正图下界](papers/ard/ARD-bands.md) 和 [ARD2 的双名两带上界](papers/ard/ARD-two.md)，后一篇还给出 $\mu(2,1)<\lim(\mathrm{ARD2})<\mu(2,2)<R(030111[2][10])$。另一路 [ARD2 的严格上界](papers/ard/README.md) 用二维薄 Gap 理论和穷尽公理得 $\lim(\mathrm{ARD2})<|G_2|_{\rm WO}\le \rho_{\omega Y}(1,6)$。见 [有限树读入](papers/ard/IBLP.md)。

## 2. 两个不同的 BTBMS 点

| 问法 | 结论 | 依据 |
|---|---|---|
| $Y(1,4)$ 的普通 BTBMS 式 | **`()(1^(2,2),1^(2))`** | 新 [上界](papers/y_btbms/upper.zh.md) 及 [反向证明](papers/y_btbms/reverse.zh.md) |
| `()(1^(2,2))` 的 Y 式 | **严格介于 $Y(1,3,8,9,2,5,13,21,23)$ 和 $Y(1,4)$ 之间**，精确值待定 | 新 [原下界](papers/iblp/tips.md)、[允许底行重入](papers/iblp/arms.md)、[带封闭段的叶子](papers/iblp/leaf.md) 及同一反向证明 |

记 $U=$ `()(1^(2,2))`，$V=$ `()(1^(2,2),1^(2))`。关键关系是 $V[0]=U$，而且每个 $V[m]$ 都严格小于 $Y(1,4)$。另有
$$
 Y(1,3,8,9)<Y(1,3,8,9,2,5,13,21,23)
 \le \rho_{\rm BTBMS}\bigl(()(1^{(2,1)},1^{(2,1)},1)\bigr)<U<V=R(022).
$$
当前的下界已排除了 $Y(1,3,8)$ 和 $Y(1,3,8,9)$。另一条 $Y(1,3,9)\le\rho_{\rm BTBMS}(()(1^{(2,2)},1))$ 的右端比 $U$ 多一个裸头，不能据此把 $U$ 放到 $Y(1,3,9)$ 上下任一侧。

## 3. SRD 与 Y 末位 9

令
$$
 a=(1,3,4,2,5,8,10),\quad
 \theta_j=Y(a,4,9,14,17,j),\qquad
 E=\rho_{\rm SRD}(1,2,4,8,4,2).
$$

新的纸面推导得到
$$
 \boxed{ \theta_8\le \rho_{\rm SRD}((1,2,4,8,4,2)[1])< E\le\theta_9<\theta_{10}=\lim(\mathrm{SRD}). }
$$
**$E=\theta_9$ 仍未判定。** 把 $\theta_{10}$ 的末位减一确实得到 $\theta_9$，但减一操作的相容性需要额外证明。

若 $E$ 确实写成 $(a,4,9,14,17)$ 后接一个数字，则只剩下 9。先由[保留所有正行返回的首项上界](papers/srd/first.md)得到首项的界，再由[两行保留根的递减编号](papers/srd/two.md)扩大到 $\theta_8$ 全部基本列。因此
$$
 \theta_9[0]<\theta_8\le\sup_s J(T_{2,s})\le\rho_{\rm SRD}\big((1,2,4,8,4,2)[1]\big)<E.
$$
这里每个 $T_{2,s}$ 都可执行任意有限次内部准备，$[0]$ 之后的 Y 历史没有限制。$[1]$ 之后可能跨出第 2 行并保留第 1 行指向旧区的边，尚须单独处理。

新 [高于 1 的越界归约](papers/srd/escape.md) 允许任意初始下标、任意前史及所有返回高 1 根的步。若从此只禁止普通正切从已开第二尖端下穿出并落到高度至少 2 的根，剩余秩严格低于 $\sup_s J(T_{2,s})$。只数这些越界事件的宏步秩仍等于 $\theta_9$。这也给出一个跨区归属的真实反例。

进一步的 [保留正行外引的复制段](papers/srd/packets.md) 已包括 $A[1][1]$ 在列 14 付第 2 行给列 7 后任意多份复制，以及随后沿第 1 行逐份返回。对文中指定的外引条件，每次局部建段可选任意有限层数，受限秩仍不超过 $\rho(E[1])$。层数还可取固定 $\omega^d N$ 以下的序数，受限界相应换成 $E$ 的另一真子项。只有剩下的越界计作宏步时，宏步秩仍为 $\theta_9$。

[任意高度与外部归属](papers/srd/layered.md) 去掉了切点高度和外引行数限制，也允许段外高步在里面插行。尚有两处必须提前选择的标数，一处在跨段复制时下降，一处在外部第二尖端给段内插入归属时下降。

新的[共用祖先链与稳定性判据](papers/srd/anchors.md) 把两类标数的范围扩到任意固定的 $L<E$。记 $A$ 为末位 9 的词，$\beta_d=\sup_s J(T_{d+2,s})$。从任意 $A[n]$ 的后代 $W$ 开始，若 $\widehat D_L(W)$ 表示符合标数规则的下降秩，则
$$
 \widehat D_{\beta_d}(W)<\beta_{d+2}<E,\qquad
 \sup_d\widehat D_{\beta_d}(W)=\min(\rho(W),E).
$$
所以 $E=\theta_9$ 当且仅当对每个 $n$，$\widehat D_{\beta_d}(A[n])$ 随 $d$ 最终稳定。各个 $n$ 所用的档位可以不同。

还可直接[跟踪一条继承链](papers/srd/traces.md)，分别记跨段和外部归属的继承秩为 $\Lambda,K$。问题等价于对每个 $n$ 两个秩都小于 $E$。此处 $K(W)$ 表示外部归属秩，与理论 $K$ 分开。[矮一行的供体](papers/srd/guards.md) 给出单独下界 $\Lambda(A[n])\ge\beta_{n-3}$（$n\ge3$），故跨段秩所需的界必随 $n$ 趋近或超过 $E$。即使只取 $n=3$，任何固定的 $\omega^dN$ 都已不足。

[多取一份再向回切](papers/srd/cover.md) 证明了 $K(W)\le\Lambda_=(W)\le\Lambda(W)$，其中 $\Lambda_{=}$ 只保留付款行等于切点高度且下标为 1 的跨段边。这就把 $E=\theta_9$ 化为一个条件，即对每个 $n$ 有 $\Lambda(A[n])<E$。

[逐行追溯到段外](papers/srd/fronts.md) 又给出一个有限向量。在跨段继承图中，只保留这个向量没有严格下降的边作计数，压缩其余部分，所得秩与原秩至多相差左乘 $\omega$。未使向量增大的搬运后，第 1 行穿出可以消去，较高行仍有反例。

反向构造也有一个必要条件。按[共同下界的同一供体模板](papers/srd/birth.md)在 $A[n]$ 中初始化 $T_{b,s}$，$s\ge2$ 时最小的首下标恰为 $n=b$。证明追踪价根的原始高度，还给出同层第二尖端外调的行号上界 $n+1$。这条下界只约束该模板。

* 对应极限的论证依次见 [SRD 与动态价格表](papers/srd/reflection.md)、[把 WeakTR 解释在该表上](papers/srd/compiler.md)、[两种理论的 WO 桥接](papers/iblp/weak-bridge.md)，以及上游 [Phyrion1343 的 `theta_exact`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR.lean)。
* $E\le\theta_9$ 单独用 [原生两端的模拟](papers/srd/lower-E-to-A.md)。两侧的共同下界与反向证明的障碍见 [不动点下界](papers/srd/diagonal.md)、[可重复分裂](papers/srd/renewal.md)、[有限分裂深度的局限](papers/srd/bounded.md)。
* 另得 $\theta_{10}\le\rho_{\rm BTBMS}(()(1^{(2,1)})(2))$，见 [SRD 到普通 BTBMS](papers/y_btbms/strict.zh.md)。对反方向，新证的 [同父标记与外引](papers/y_btbms/siblings.zh.md) 给出每列累计价格严格低于末父标记的结论，唯一例外是没有外部入边的完整标记。还缺整个嵌套价格序到严格表的实现。

## 4. $Y(1,3,4,3)$

当前的普通 BTBMS 区间如下。两行都是一基地址，左端严格、右端可取等。

| 边界 | 普通 BTBMS |
|---|---|
| 下界 | `()(1^(2,1))(1,1,1)` |
| 上界 | `()(1^(2,1),1)(2^(3))` |

新纸面推导把下界推进到 $\theta_8$。记 $H=$ `()(1^(2,1))(1,1,1)`，有
$$
 B(H)=Y(1,3,4,2,5,8,10,4,9,14,17,8)<\theta_9<\theta_{10}<Y(1,3,4,3).
$$
更细地，$B(H[n+1])=Y((M,8)[n])$，$M=(a,4,9,14,17)$。分别见 [同父根与可用附高](papers/y_btbms/frozen.zh.md)、[Y 第一份内的重放](papers/y_btbms/replay.zh.md)、[上界](papers/y_btbms/eight-upper.zh.md) 和 [下界](papers/y_btbms/eight-lower.zh.md)。下界中暂存路径、内层逼近和较早副本的降价为新的论证，尚无形式化检查。结合第 3 节另有 $B(H)<E$。

前一个下界 $B(H[1])=Y(M)=\theta_9[0]$ 另由 [任意有限层的附高](papers/y_btbms/chain.zh.md) 和 [把每个第二尖端区放进一枚附高](papers/y_btbms/first-equal.zh.md) 得到。由第 3 节，它严格小于 $E$。更早的结果见 [共同前缀与私有段](papers/y_btbms/pricing.zh.md)、[重复双列](papers/y_btbms/open.zh.md) 和 [树形附高](papers/y_btbms/forest.zh.md)。中间定位见 [局部秩](papers/y_btbms/lower.zh.md)、[序数行](papers/y_btbms/extended.zh.md) 和 [附高后缀对照表](papers/y_btbms/marked.zh.md)。上界见 [上层父指针的分组](papers/y_btbms/owner.zh.md)。尚缺下界和上界的闭合。

## 5. 八个目标在原版 iBLP 的位置

记 $d=030120000\,1^{11},\ D=d\,20030$，其中 $1^{11}$ 指连按 11 次 $[1]$。依次用 [共用第 1 点的拼接](papers/ard/shared.md)、[冻结三点后的缩行](papers/ard/frozen_rows.md)、[任意复制带星行](papers/ard/star_lists.md) 和[第二层带星行](papers/ard/star_closure.md)，有 $R(03011)<R(d\,2001)<R(d\,2002)<R(d\,200300)<R(D)$。

| 目标 | 确认或推出的位置 | 所用结果 |
|---|---|---|
| $\lim(\mathrm{TBMS})$ | **$Y(a)=R(0221)$** | [上游互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2)，新上下界 |
| $\lim(\mathrm{SRD})$ | $R(022200\,1^{11})<\theta_{10}\le R(022200\,1^8\,2\,1^7)<R(02220)$ | 新 [五个相邻点](papers/iblp/fixed-joins.md)、第 3 节及 [可移动行号](papers/iblp/0222-lower.md)、[在付款列内切入](papers/iblp/own.md) |
| $\lim(Y)$ | **$R(02)$** | [上游 `YNext.two`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/OneYExact.lean) |
| $\lim(\omega Y)$ | **$R(030111)$** | [上游单向界](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/Location.lean)，新 [反向界](papers/ard/IBLP.md) |
| $\lim(\mathrm{e0MN})$ | $R(D)<\lim(\mathrm{e0MN})<\mathrm{PTO}(K)<R(0302)$ | 新 [下界](papers/ard/e0-short.md)、[上界](papers/iblp/e0mn.md) |
| $\lim(\mathrm{BTBMS})$ | $R(030112000111111111120001)<\lim(\mathrm{BTBMS})<R(0302)$ | [具体端点](../blbms/interval.zh-CN.md)、[迭代下界](../blbms/lean/Interval/Bounds.lean) 和 [严格嵌入](../blbms/lean/Compare/Strict.lean) |
| $\lim(\mathrm{BLBMS})$ | $R(030112000111111111120001)<\lim(\mathrm{BTBMS})<\lim(\mathrm{BLBMS})<R(0302)$ | [Lean 比较](../blbms/lean/Interval/Bounds.lean) 及 [Lean 全域上界](../blbms/lean/Bound/Strict.lean)、[iBLP 换算](../blbms/lean/Bound/Placement.lean) |
| $\mathrm{PTO}(K)$ | $R(D)<\mathrm{PTO}(K)<R(0302)$ | 新 [拼接下界](papers/ard/B-powers.md)、[三阶严格上界](papers/iblp/kp-strict.md) |

**低段的细节。** 新 [0220 上界](papers/iblp/0220.md) 逐步用到了 [021](papers/iblp/021.md) 和 [02200](papers/iblp/02200.md)。新 [0221 下界](papers/iblp/0221-lower.md) 将一个局部图的秩读作行高，再用 [0221 上界](papers/iblp/0221-upper.md) 的附图定价法得 $\lim(\mathrm{TBMS})=R(0221)$。另一端用 [紧凑读图](papers/iblp/narrow.md) 及 [两带读图](papers/iblp/022.md)。合起来有
$$
 R(0220)\le B(\omega^2+1)<\lim(\mathrm{TBMS})=R(0221)<B_2(0)=R(022200\,1^{11})<E
 \le\theta_9<\lim(\mathrm{SRD})<Y(1,3,4,3)<Y(1,3,5)
 \le R(0222132\,0^4\,2\,0^9)<R(022213)<R(022).
$$
SRD 的上界经 [两条闭口链](papers/iblp/double.md)、[先增宽一次](papers/iblp/raised.md) 和 [从辅助段切入](papers/iblp/own.md) 可降到 $R(022200\,1^8\,2\,1^7)$。这里 $1^8$ 指连按 8 次 $[1]$。另一种 [逐列启用的读法](papers/iblp/chain-0222.md) 给出 $Y(1,3,9)\le R(0222)<Y(1,4)$。其中 $B$ 为行高函数。$\lim(\mathrm{TBMS})<E$ 也可直接查 [column 的 SRPD–TBMS 对照](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)。$R(022)=Y(1,4)$ 是 [已形式化的整数点等式](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/JointNext/Integer.lean)。

**两条链共有的下界。** 从 $R(030111)$ 起，反复取严格更大的第一个 ε 数，取所有有限次迭代的上确界，恰好得到 $R(030112000111111111120001)$。它严格低于 $R(03011)$，也不超过普通 BTBMS 式 `()(1^(2,2)(3))(1,1)(3)` 的秩。见 [操作串与证明](../blbms/interval.zh-CN.md)。

**高段的前提。** $R(0302),R(0303),R(030)$ 依次为 $|T_1|,|T_2|,|Z_3|$，见 [三阶校准](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ZThree/Equality.lean)。[全域证明](../blbms/proof.zh-CN.md)先得到 BLBMS 严格低于 $|T_1|$。[严格嵌入](../blbms/lean/Compare/Strict.lean) 把整个 BTBMS 放入 BLBMS 标准式 `()(1^(2)())` 的严格初段，因而 BTBMS 也严格低于 $R(0302)$。[切口论文](../blbms/btbms-cut.zh-CN.md) 对更小的式子 `()(1^(2))(2)` 还有精确等号，等号仍属纸面证明。这一路不需要 [cw-ggg 另一条路线](https://github.com/cw-ggg/BTBMS-KP-Upper-Bound/blob/c514b99776dbfcf88fad915546e3c97d6f75bcf8/README.md) 中的外部上界。它仍不足以确定 BTBMS 或 BLBMS 与 $\mathrm{PTO}(K)$ 的先后。

## 6. $\lim(Y)$ 在普通 BTBMS 中的定位

新的[有限整数点和极限证明](papers/y_btbms/integers.zh.md)给出 **`()(1^(2,2)(2))`**。从 [cw-ggg 已形式化的 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) 再按 `[1][1][0][1][0][0]` 即到。

| 1-Y | 普通 BTBMS |
|---|---|
| $Y(1,4)$ | `()(1^(2,2),1^(2))` |
| $Y(1,5)$ | `()(1^(2,2),1^(2,2),1^(2))` |
| $Y(1,6)$ | `()(1^(2,2),1^(2,2),1^(2,2),1^(2))` |
| $\lim(Y)$ | `()(1^(2,2)(2))` |
| $\lim(\omega Y)$ | `()(1^(2,2)(3))` |

一般地 $Y(1,m+3)$ 的第二列为 $m$ 个 `1^(2,2)` 后接一个 `1^(2)`，$m\ge1$。它被只有 $m$ 个和只有 $m+1$ 个 `1^(2,2)` 的两项严格夹住。上下两列随 $m$ 都在所得极限处共尾。这一推广用到了第 2 节反向证明中的模型论移植，尚无本地 Lean 证书。

## 资料与复核

[版本清单](sources.json)记录参考仓库及提交号。[原稿清单](manuscripts.txt)逐项给出 78 篇中文文稿在本目录的路径及 LF 内容的 SHA-256。各目录中的辅助程序和有限结果用于复核具体构造。部分早期文稿保留了后来收紧的上下界，最新定位以[对照表](ORDINALS.md)为准。

在本目录下用 Python 3.10+、Git 和 Node.js 24 运行。头两条只需本仓库，第三条把检查表格所用的两个固定版本放进 `tmp/refs`。已有目录只核对版本和受跟踪文件的改动。

```sh
python -B table/rows.py
python -B papers/srd/cover.py 360
python -B prepare.py --fetch table
node table/view.cjs
node table/check-interval.cjs
python -B table/check_xlsx.py
node papers/y_btbms/integers.cjs
```

[低段路径](table/rows.json)由 Python 生成。生成 Markdown 和 HTML 时，[同一份数据源](table/ordinal-data.cjs)会核对低段的 1,171 个步骤及 TBMS、Y、BTBMS 的往返转换。Excel 是相同数据的静态导出。

其余复核依赖可由 `python -B prepare.py --fetch all` 准备。省去 `--fetch` 只检查现有副本。以下举出三项检查。

```sh
python -B papers/ard/star_lists.py --batch 420
python -B papers/iblp/check_fixed_joins.py 200
python -B audit_sources.py
```

[来源审计](audit_sources.py)核对上游模块闭包的 Git 对象、工作区和换行规范化摘要。IBLP-PTO-Lean 的 2,356 个模块与上游快照相符。该来源审计只核对文件。BTBMS 与 BLBMS 的全链编译及内核重放另见 [Lean 复验说明](../blbms/lean/README.zh-CN.md)。

# 从映射列到回传矩阵 · [English](history.md)

[总览](README.zh-CN.md) · [按现象查反例](cases.zh-CN.md) · [所有分支](browse.zh-CN.md) · [来源](sources.zh-CN.md)

这些版本分几条路同时推进。下文按问题组织，同一字母在不同系列中的含义以所在目录为准。

## 1　怎样让有限的父表携带高阶信息

[映射列 MCS](01-matrices/MCS/README.zh-CN.md) 让一个父指针附带有限的地址对应。复制时，和父地址一起出现的一批地址也跟着改名。曾试过[限制生成范围](01-matrices/MCS/fixed-domain.zh-CN.md)、[共享目标](01-matrices/MCS/mcs-fan.zh-CN.md)和[分组](01-matrices/MCS/grouped-e0-bound.zh-CN.md)。[MCSω](01-matrices/MCS-omega/README.zh-CN.md) 又让本次对齐的结果在较低一阶控制下一次复制。这里分别留下了[良序稿](01-matrices/MCS-omega/well-order.zh-CN.md)、[分层比较](01-matrices/MCS-omega/layers.zh-CN.md)和[三阶模拟的困难](01-matrices/MCS-omega/third-order-game.zh-CN.md)。目标强度不能直接算作已得结论。

[WCSω](01-matrices/WCS-omega/definition.zh-CN.md) 把列分成高度、层号、两个引用和配对表，比较时只看高度计数。参看[上界](01-matrices/WCS-omega/upper.zh-CN.md)与[下界](01-matrices/WCS-omega/lower.zh-CN.md)。后续 WBM、WBM-C 已有仓库专页。[WBM-C 的设计稿](01-matrices/WBM-CNF/README.zh-CN.md)让每个 1 开始一个独立加数，于是可以把尾段单独拿出来算。问题随之集中到一个加数内部。[步幅稿](01-matrices/WBM-C-steps/README.zh-CN.md)与[定位表](01-matrices/locations/README.zh-CN.md)记录了等待多项才起步和一步跨过多个区间的两种现象。

## 2　让每一份真正接上前一份

[GWC](02-gwc/GWC/README.zh-CN.md) 用分级连线传递参数。其[序型](02-gwc/GWC/序型.zh-CN.md)、[有限片段下界](02-gwc/GWC/片段下界.zh-CN.md)、[相邻级比较](02-gwc/GWC/相邻级.zh-CN.md)后来成为多条支线共用的纸面论据。

| 改动 | 当时得到什么 | 剩下什么 |
|---|---|---|
| [L](02-gwc/GWC-L/README.zh-CN.md) 只连相邻两份 | 与原版从种子下取一、两次的序位相同 | 继续向下会遇到第一份承担几乎全部提升 |
| [B](02-gwc/GWC-B/README.zh-CN.md) 每次返回一整块 | 每步等宽 | 同值 BMS 中持续走双步 |
| [R](02-gwc/GWC-R/README.zh-CN.md) 分开记录前驱和复制单位 | 局部能接上 | 更深的参数里持续走三步 |
| [I](02-gwc/GWC-I/README.zh-CN.md)、[J](02-gwc/GWC-J/README.zh-CN.md)、[M](02-gwc/GWC-M/README.zh-CN.md) | 分别试过沿首线返回、按包内位置接续、用局部矩阵恢复父项 | 有限后续的稳定性与同值序数的步幅需分别核查 |
| [D](02-gwc/GWC-D/README.zh-CN.md)、[P](02-gwc/GWC-P/README.zh-CN.md) | 保留低段矩阵的复制规律，再让高层参与传参 | P 在三列式的第八项突然跨层 |
| [Φ](02-gwc/GWC-Phi/README.zh-CN.md)、[ΦR](02-gwc/GWC-Phi-Return/README.zh-CN.md) | 把返回的来源和增长函数一起检查，ΦR 用父链长度决定回传 | Φ 的 SGH 与 FGH 失配。ΦR 的修订有[独立的适用范围](02-gwc/GWC-Phi-Return/回传与增长.zh-CN.md) |

更多替代方案见[连线实验](02-gwc/experiments/README.zh-CN.md)。尚未定标的代码也保留在各自目录。

## 3　规则能短到什么程度

[ZW](03-compact/ZW-simple/README.zh-CN.md) → [ZW-s](03-compact/ZW-s/README.zh-CN.md) → [ZW-h](03-compact/ZW-h/README.zh-CN.md) → [ZW-r](03-compact/ZW-h/regular/README.zh-CN.md)。后三个短核心依次为 19、16、17 行。计数串按字典序比较，只取从外顶端有限展开可达的串。h 到 r 只改生长时怎样选切口。r 稿给出

$$
S_H=(1,2,\ldots,H),\qquad \rho(S_H)=\mathrm{PTO}(Z_{H-3})\quad(H\ge5).
$$

[Lean 源码](03-compact/ZW-h/regular/lean/README.zh-CN.md)覆盖良序性。[上界](03-compact/ZW-h/regular/upper.zh-CN.md)和[下界](03-compact/ZW-h/regular/lower.zh-CN.md)承担定标。即使两版打印出完全相同的数字，也要逐版解释其内部返回，见[第四个种子](03-compact/ZW-h/S4.zh-CN.md)。

另一种简化是直接枚举调用树。这里允许向任意可用的先前原位返回。[11 行规则](07-related/free-return/children.py)的树有自己的高度编号，和上面的 $H-3$ 不同。[数值递归](07-related/free-return/free.py)与 [BB 稿](07-related/bb-zw/FGH.zh-CN.md)使用同一类返回。详见[高度与路径次序](README.zh-CN.md)。

## 4　怎样发现藏在下一层的不整齐

- [ZW-Δ 系列](04-variants/ZW-Delta/README.zh-CN.md)坚持纯计数和删尾。Δ1 用相邻有限倍的长度检验第三份怎样接上第二份。[内部检验](04-variants/ZW-Delta/internal.zh-CN.md)给出无需借用另一套记号的比较方法。
- [ZW-V](04-variants/ZW-V/README.zh-CN.md)把 Veblen 参数写进树形标准式，便于[互译](04-variants/ZW-V/gwc.zh-CN.md)。代价是递归比较，难点仍会落在控制下标里。
- [ZW-Ψ](04-variants/ZW-Psi/README.zh-CN.md)回到计数串。它能传递真正改变的参数，同时要管理冻结线。[七列式](04-variants/ZW-Psi/interval.zh-CN.md)已经出现复杂的多行合成。[ZW-Θ](04-variants/ZW-Theta/README.zh-CN.md)把同步取大改为末行取项，修复一族可移动的切换点。[ZW-Γ](04-variants/ZW-Gamma/ZW-Gamma.ne-rewritten.js)留下了后续试验，未附完整定标稿。

## 5　另一个试验场，Π-BMS 与 Π-U

这一路先以 $\Pi^2_1\text{-}\mathrm{CA}_0$ 为比较目标。强度稿有各自的 GWC 前提，不能把整条支线都标为 $Z_\omega$。

- [I](05-pibms/PiBMS/README.zh-CN.md) 显示外层计数好看时，内层行树的零链仍会停止增长。[II](05-pibms/PiBMS2/README.zh-CN.md) 把两列换成星型。[III](05-pibms/PiBMS3/README.zh-CN.md) 对单来源保持内部单列截法。
- [IV](05-pibms/PiBMS4/README.zh-CN.md) 区分普通型和星型矩阵。[V](05-pibms/PiBMS5/README.zh-CN.md) 内部极限行一律只写一列。[VI](05-pibms/PiBMS6/README.zh-CN.md) 让多条记录在相邻两批之间配对前进，仍出现[表示一个小目标要 28 列](05-pibms/PiBMS6/bands.zh-CN.md)的例子。
- [VII](05-pibms/PiBMS7/short.zh-CN.md) 把下标单列为树，另有[各次反馈的赋值](05-pibms/PiBMS7/feedback.zh-CN.md)。[Π-U](05-pibms/PiU/short.zh-CN.md) 继续试着只用表、括号、生长和返回。两者均按当时留下的稿件收录。
- [Π-U II](05-pibms/PiU2/short.zh-CN.md) 传参时删去本次用过的线，使 `3[2]` 至 `3[5]` 的内层幂次从 2、9、41、152 改为 1、2、3、4。[Π-U III](05-pibms/PiU3/README.zh-CN.md) 把一轮返回按原顺序合成，取消按强弱分两端插入的规则。两版分开保存。低层系数仍有依赖母式长度的固定偏移。

## 6　先写复制规则，再判断强度

[Fold-BM](06-fold/Fold-BM/README.md) 先让后续复制块接入越来越多的行，已经接入的行逐份重新提升。纸面换算在 [BTBMS](06-fold/Fold-BM/BTBMS.md) 中给出具体位置 `()(1^(2,1))(1,1)(3^(4,1))(3)`，在 [SRD](06-fold/Fold-BM/SRD.md) 中给出上界 `1,2,4,8,15,17`。这些结果没有使用“反复取行标不动点恰为 SRD”的猜测。

[Fold-P](06-fold/Fold-P/README.md) 在普通矩阵之上加入高阶参数回传，让记录能认出出生以后出现的低层实参。[P2](06-fold/Fold-P2/normalization.md) 消去逐层积累的有限偏移。[P3](06-fold/Fold-P3/witness.md) 保存前一整份，去掉八位式子每项的无限小尾巴。[P4](06-fold/Fold-P4/README.zh-CN.md) 限制零高度记录再次调用的位置。它把一个五位例子的幂指数从二次增长改为逐项加一，同时改变了另一母式的序位。

最后停在 [P4 的长重复](06-fold/Fold-P4/repetition.zh-CN.md)。已观察到很长的相似后代，首次失效位置和量级仍未确定。

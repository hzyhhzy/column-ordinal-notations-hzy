# BLBMS v2 的良序与 BTBMS 极限 · [English](README.md)

**iBLP 定位。** 采用不平移的原操作串，现有

$$
R(030112000111111111120001)<\lim(\mathrm{BTBMS})<\lim(\mathrm{BLBMS\ v2})<R(0302)=\mathrm{PTO}(\Pi^2_1\text{-CA}_0).
$$

[Lean 证明](lean/README.zh-CN.md)先直接比较整个 BLBMS 与一块三阶概括，再[换成 iBLP 上界](lean/Bound/Placement.lean)。[严格嵌入](lean/Compare/Strict.lean)把整个 BTBMS 放进 BLBMS 的一个真初段。[具体下界](interval.zh-CN.md)从 `030111` 开始反复取下一个 ε 数，[Lean 总定理](lean/Interval/Bounds.lean)合并了三段比较。两个极限的具体 iBLP 操作串及其与 PTO(KP + ω₁) 的先后尚未确定。

**BLBMS 由 @142857cs 提出。本文使用了 @Asheep233 的 BTBMS 良序证明中的方法。** [原版 NER 脚本](../../external/BLBMS/BLBMS-v2.ne-rewritten.js)按原文件字节保存，来源和所引用的外部证明见[来源说明](../../SOURCES.zh-CN.md)。

| 要查的结论 | 中文证明 | 关键位置 |
| --- | --- | --- |
| BTBMS 严格小于 BLBMS v2，二者有共同的 iBLP 上下界 | [端点与推导](interval.zh-CN.md) · [Lean](lean/Interval/Bounds.lean) | 第 2、3 节证明 ε 数迭代下界。第 4 节区分 Lean 嵌入和切口的纸面等号 |
| 整个标准序的序型严格小于 $\mathrm{PTO}(\Pi^2_1\text{-CA}_0)$ | [正文](proof.zh-CN.md) · [PDF](proof.zh-CN.pdf) · [Lean](lean/Bound/Strict.lean) | §8.3 证明补全终止，§11 讨论全域、呈示和 iBLP 界。[精确呈示](lean/Certificate/Exact.lean)给出与全域同构的理论可证良序 |
| 默认 `FS` 生成的整个归一化标准域在 $\Pi^2_2\text{-CA}_0$ 中可证良序 | [正文](well-ordering.zh-CN.md) · [PDF](well-ordering.zh-CN.pdf) | 甲篇第 11 节证明严格下降和初段性质。乙篇第 3 节给出初始链，第 5 至 8 节核算公理 |
| `J = ()(1^(2))(2)` 的严格前段序型等于 BTBMS 极限 | [正文](btbms-cut.zh-CN.md) · [PDF](btbms-cut.zh-CN.pdf) | 正向见甲至丙篇。反向见丁、戊篇，等号在戊篇第 9 节，逐级界在己篇 |

旧良序卷和切口论文保留其纸面论证。新证明改用两种前缀接合，绕开了旧良序卷乙篇第 4 节的额外有界性要求。这里没有确定可用的最弱理论。对固定最小历史码程序与存在某种同构呈示的区别，见[复验说明](lean/README.zh-CN.md)。

## 用展开器核对端点

从 `Limit` 按 `31101001111110100102010` 逐位取项。指标从 0 起算，式中显示的列号从 1 起算。NER 把首空列写作 `(0)`。

| 式子 | 标记列标 | 标记层级 |
| --- | --- | --- |
| $J$ | `(0)(1^(2))(2)` | `(0)(1^(2))(2)` |
| $J[0]$ | `(0)(1^(2))` | `(0)(1^(2))` |
| $J[1]$ | `(0)(1^(2))(1^(3))` | `(0)(1^(2))(1^(2))` |

取 $T_h$ 为 BTBMS 顶元的第 $h$ 项。用 $|X|_L$、$|X|_T$ 表示两个系统里严格小于 $X$ 的标准式的序型。对每个 $m\ge0$，比较卷给出

$$
|T_{m+2}|_T<|J[m]|_L<|T_{m+4}[4]|_T<|T_{m+4}|_T.
$$

所以每个 $J[m]$ 都严格小于 BTBMS 极限。对 $m$ 取上确界才得到 $|J|_L=\lim(T)$。$J$ 自身仍是一个有限标准式，故 $\lim(T)<\lim(L)$。这里不主张两个系统的展开逐项相同，也没有将 $J[0]$ 定位为某个具体的 BTBMS 式。

在仓库根目录运行 `node tests/blbms.cjs`，可复现端点、两种显示、$J[0]$ 至 $J[8]$ 以及良序卷中的跨列补星例。此检查只覆盖所列有限样例。

# 序数记号对照表

[证明索引](README.zh-CN.md) · [可筛选的 HTML](ORDINALS.html)（下载后打开） · [Excel](ORDINALS.xlsx)

纵轴按已知大小递增，横轴每列一种记号。原式表示相等。遇见 `<`、`≤`、`>`、`≥`，把本行序数放在左侧读。空白表示未给出换算。行名前的 `≤` 表示上一行可能与本行相等。iBLP 从原版 initial 逐位取项，方括号内的多位下标算一步。

**lim(ω-Y) 以上分成两条各自递增的链。不同链之间的先后未定。** 新推导是未经 Lean 检查的纸面结果。既有定理、版本与外部前提见证明索引。

## 普通 TBMS 极限以下

| 序数 | Y 序列 | TBMS | BTBMS | SRD | iBLP | 弱岩浆 ω-Y | 证明 |
|---|---|---|---|---|---|---|---|
| **`lim(BMS)`** | `1,3` | `()(1^ω)` | `()(1^(2))` |   | `01` | `1,3` | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[首个整数点](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/y-next/01.md) |
| **`Y(1,3,4)`** | `1,3,4` | `()(1^ω)(2)` | `()(1^(2))(2)` |   |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y) |
| **`B(ω+1)`** | `1,3,4,2,5,7,11` | `()(1^ω,1)` | `()(1^(2),1)` |   | `≥ 02200` |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[02200 的上界](papers/iblp/02200.md) |
| **`B(ω²)`** | `1,3,4,2,5,8` | `()(1^()(1)(1))` | `()(1^(2)(2))` | `1,2,4,8,4` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`B(ω²)^ω`** | `1,3,4,2,5,8,3` | `()(1^()(1)(1))(1)(2,1^()(1)(1))(2)` | `()(1^(2)(2))(1)(3^(4)(4))(3)` | `1,2,4,8,4,1,2,9,38,4,3` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`ε⁺(B(ω²))`** | `1,3,4,2,5,8,4` | `()(1^()(1)(1))(1,1)` | `()(1^(2)(2))(1,1)` | `1,2,4,8,4,1,2,9,38,4,4` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`TBMS 平行叶极限`** | `1,3,4,2,5,8,6` | `()(1^()(1)(1))(2)` | `()(1^(2)(2))(2)` | `1,2,4,8,4,1,2,9,38,4,5,12,41,42` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`B(ω²+1)`** | `1,3,4,2,5,8,7,11` | `()(1^()(1)(1),1)` | `()(1^(2)(2),1)` | `1,2,4,8,4,1,2,9,38,4,5,12,42` | `≥ 0220` |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md)、[0220 的上界](papers/iblp/0220.md) |
| **`B(ω²+2)`** | `1,3,4,2,5,8,7,11,19` | `()(1^()(1)(1),1,1)` | `()(1^(2)(2),1,1)` | `1,2,4,8,4,1,2,9,38,4,5,12,43` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`B(ω²+3)`** | `1,3,4,2,5,8,7,11,19,35` | `()(1^()(1)(1),1,1,1)` | `()(1^(2)(2),1,1,1)` | `1,2,4,8,4,1,2,9,38,4,5,12,44` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`B(ω²+ω+1)`** | `1,3,4,2,5,8,7,12,16,24` | `()(1^()(1)(1),1^ω,1)` | `()(1^(2)(2),1^(2),1)` | `1,2,4,8,4,1,2,9,38,4,5,12,45` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`B(ω²×2)`** | `1,3,4,2,5,8,7,12,17` | `()(1^()(1)(1),1^()(1)(1))` | `()(1^(2)(2),1^(2)(2))` | `1,2,4,8,4,1,2,9,38,4,5,12,45,7` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |
| **`B(ω³)`** | `1,3,4,2,5,8,8` | `()(1^()(1)(1)(1))` | `()(1^(2)(2)(2))` | `1,2,4,8,4,1,2,9,38,4,6` |   |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md) |

## 从 lim(TBMS) 到 lim(SRD)

| 序数 | Y 序列 | BTBMS | iBLP | SRD | Fold-BM | PTO | 证明 |
|---|---|---|---|---|---|---|---|
| **`lim(TBMS)`** | `1,3,4,2,5,8,10` | `()(1^(2,1))` | `0221` | `≤ 1,2,4,8,4,1,2,9,38,4,12,42,44` | `1,4` |   | [Y、TBMS、BTBMS 互译](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y)、[SRPD 与 TBMS 逐点比较](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/srpd-tbms/continuation/README.zh-CN.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md)、[Fold-BM 的位置](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/zw-design/06-fold/Fold-BM/BTBMS.md)、[0221 的精确位置](papers/iblp/0221-upper.md) |
| **`lim(TBMS)+1`** | `1,3,4,2,5,8,10,1` | `()(1^(2,1))()` | `022200111111111111111` |   |   |   | [低段的五个 iBLP 等式](papers/iblp/fixed-joins.md)、[Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md) |
| **`lim(TBMS)×ω`** | `1,3,4,2,5,8,10,2` | `()(1^(2,1))(1)` | `02220011111111111111` |   |   |   | [低段的五个 iBLP 等式](papers/iblp/fixed-joins.md)、[Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md) |
| **`lim(TBMS)^ω`** | `1,3,4,2,5,8,10,3` | `()(1^(2,1))(1)(3^(4,3))(3)` | `> 02220011111111111111`<br>`< 0222001111111111111` |   |   |   | [Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`ε⁺(lim(TBMS))`** | `1,3,4,2,5,8,10,4` | `()(1^(2,1))(1,1)` | `0222001111111111111` |   |   |   | [低段的五个 iBLP 等式](papers/iblp/fixed-joins.md)、[Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md) |
| **`Y(1,3,4,2,5,8,10,4,8)`** | `1,3,4,2,5,8,10,4,8` | `()(1^(2,1))(1,1)(3,3,3)` | `> 0222001111111111111`<br>`< 022200111111111111` |   |   |   | [Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md)、[行标与不动点](papers/y_btbms/extended.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,3,4,2,5,8,10,4,9)`** | `1,3,4,2,5,8,10,4,9` | `()(1^(2,1))(1,1)(3^(4))` | `> 0222001111111111111`<br>`< 022200111111111111` |   |   |   | [Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md)、[行标与不动点](papers/y_btbms/extended.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,3,4,2,5,8,10,4,9,14)`** | `1,3,4,2,5,8,10,4,9,14` | `()(1^(2,1))(1,1)(3^(4)(4))` | `> 0222001111111111111`<br>`< 022200111111111111` |   |   |   | [Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md)、[行标与不动点](papers/y_btbms/extended.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,3,4,2,5,8,10,4,9,14,15,18,21,23)`** | `1,3,4,2,5,8,10,4,9,14,15,18,21,23` | `()(1^(2,1))(1,1)(3^(4)(5^(6,5)))` | `> 0222001111111111111`<br>`< 022200111111111111` |   |   |   | [Y 与 BTBMS 的局部互译](papers/y_btbms/lower.zh.md)、[行标与不动点](papers/y_btbms/extended.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`B₁(1)`** | `1,3,4,2,5,8,10,4,9,14,16` | `()(1^(2,1))(1,1)(3^(4,1))` | `> 0222001111111111111`<br>`< 022200111111111111` |   | `1,5` |   | [行标与不动点](papers/y_btbms/extended.zh.md)、[Fold-BM 的位置](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/zw-design/06-fold/Fold-BM/BTBMS.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`lim(Fold-BM)`** | `1,3,4,2,5,8,10,4,9,14,16,5` | `()(1^(2,1))(1,1)(3^(4,1))(3)` | `022200111111111111` |   | 极限 |   | [附高后缀](papers/y_btbms/marked.zh.md)、[Fold-BM 的位置](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/zw-design/06-fold/Fold-BM/BTBMS.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`B₁(ω^ω)`** | `1,3,4,2,5,8,10,4,9,14,16,5,6` | `()(1^(2,1))(1,1)(3^(4,1))(3)(5)` | `> 022200111111111111`<br>`< 02220011111111111` |   |   |   | [附高后缀](papers/y_btbms/marked.zh.md)、[Fold-BM 的位置](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/zw-design/06-fold/Fold-BM/BTBMS.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,3,4,2,5,8,10,4,9,14,17)`** | `1,3,4,2,5,8,10,4,9,14,17` | `()(1^(2,1))(1,1)(3^(4,3))` | `> 022200111111111111`<br>`< 0222001111111121111111` |   |   |   | [末位 17 的位置](papers/y_btbms/first-equal.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md)、[SRD 极限的 iBLP 上界](papers/iblp/own.md) |
| **`Y(1,3,4,2,5,8,10,4,9,14,17,8)`** | `1,3,4,2,5,8,10,4,9,14,17,8` | `()(1^(2,1))(1,1,1)` | `> 022200111111111111`<br>`< 0222001111111121111111` | `≤ 1,2,4,8,4,1,2,9,38,9` |   |   | [末位 8 的反向比较](papers/y_btbms/eight-lower.zh.md)、[SRD 基本项的下界](papers/srd/two.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md)、[SRD 极限的 iBLP 上界](papers/iblp/own.md) |
| **`≤ SRD(1,2,4,8,4,2)[1]`** | `≥ 1,3,4,2,5,8,10,4,9,14,17,8`<br>`< 1,3,4,2,5,8,10,4,9,14,17,9` | `≥ ()(1^(2,1))(1,1,1)` | `> 02220011111111111`<br>`< 0222001111111121111111` | `1,2,4,8,4,1,2,9,38,9` |   |   | [SRD 基本项的下界](papers/srd/two.md)、[SRD 不动点下界](papers/srd/diagonal.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`SRD(1,2,4,8,4,2)`** | `> 1,3,4,2,5,8,10,4,9,14,17,8`<br>`≤ 1,3,4,2,5,8,10,4,9,14,17,9` | `> ()(1^(2,1))(1,1,1)`<br>`< ()(1^(2,1))(2)` | `> 02220011111111111`<br>`< 0222001111111121111111` | `1,2,4,8,4,2` |   |   | [SRD(1,2,4,8,4,2) 的 Y 上界](papers/srd/lower-E-to-A.md)、[SRD 基本项的下界](papers/srd/two.md)、[SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md)、[SRD 极限的 iBLP 上界](papers/iblp/own.md)、[SRD 与 BTBMS 的单向界](papers/y_btbms/strict.zh.md) |
| **`≤ Y(1,3,4,2,5,8,10,4,9,14,17,9)`** | `1,3,4,2,5,8,10,4,9,14,17,9` | `> ()(1^(2,1))(1,1,1)`<br>`< ()(1^(2,1))(2)` | `> 02220011111111111`<br>`< 0222001111111121111111` | `≥ 1,2,4,8,4,2`<br>`< 极限` |   |   | [SRD(1,2,4,8,4,2) 的 Y 上界](papers/srd/lower-E-to-A.md)、[SRD 与 BTBMS 的单向界](papers/y_btbms/strict.zh.md)、[SRD 极限的 iBLP 上界](papers/iblp/own.md)、[末位 9 等号的单秩判据](papers/srd/cover.md) |
| **`lim(SRD)`** | `1,3,4,2,5,8,10,4,9,14,17,10` | `> ()(1^(2,1))(1,1,1)`<br>`≤ ()(1^(2,1))(2)` | `> 02220011111111111`<br>`≤ 0222001111111121111111` | 极限 |   | `WeakTR⁻` | [SRPD 的公共初段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md)、[六题的推导与证明状态](README.zh-CN.md)、[SRD 极限的对应理论](papers/iblp/weak-bridge.md)、[SRD 与 BTBMS 的单向界](papers/y_btbms/strict.zh.md)、[SRD 极限的 iBLP 上界](papers/iblp/own.md)、[SRD 不动点下界](papers/srd/diagonal.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |

B₂(0) = iBLP `02220011111111111` < SRD(1,2,4,8,4,2)[1]，与 Y(1,3,4,2,5,8,10,4,9,14,17,8) 的相对位置此处不作假定。lim(SRD) 还对应 ARD、ARD2 的 `1,1,3` 和普通 e0MN 的 `()(1:ω)`。

## 从 Y(1,3,4,3) 到 lim(Y)

| 序数 | Y 序列 | BTBMS | iBLP | 弱岩浆 ω-Y | 证明 |
|---|---|---|---|---|---|
| **`Y(1,3,4,3)`** | `1,3,4,3` | `> ()(1^(2,1))(1,1,1)`<br>`≤ ()(1^(2,1),1)(2^(3))` | `> 02220011111111111`<br>`< 022213200002000000000` |   | [Y(1,3,4,3) 的上界](papers/y_btbms/owner.zh.md)、[Y(1,3,5) 至 Y(1,3,8)](papers/iblp/narrow.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md)、[末位 8 的反向比较](papers/y_btbms/eight-lower.zh.md) |
| **`Y(1,3,5)`** | `1,3,5` | `> ()(1^(2,1))(1,1,1)`<br>`≤ ()(1^(2,1),1)(2^(3,1),1)` | `> 02220011111111111`<br>`≤ 022213200002000000000` |   | [Y 和 BTBMS 的两层比较](papers/y_btbms/upper.zh.md)、[Y(1,3,5) 至 Y(1,3,8)](papers/iblp/narrow.md)、[末位 8 的反向比较](papers/y_btbms/eight-lower.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,3,7)`** | `1,3,7` | `> ()(1^(2,1))(1,1,1)`<br>`≤ ()(1^(2,1),1,1)` | `> 02220011111111111`<br>`≤ 0222142000002000000000000` |   | [Y 和 BTBMS 的两层比较](papers/y_btbms/upper.zh.md)、[Y(1,3,5) 至 Y(1,3,8)](papers/iblp/narrow.md)、[末位 8 的反向比较](papers/y_btbms/eight-lower.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,3,8)`** | `1,3,8` | `> ()(1^(2,1))(1,1,1)`<br>`≤ ()(1^(2,1),1^(2))` | `> 02220011111111111`<br>`< 0222` |   | [Y 和 BTBMS 的两层比较](papers/y_btbms/upper.zh.md)、[Y(1,3,9) 的上界](papers/iblp/chain-0222.md)、[末位 8 的反向比较](papers/y_btbms/eight-lower.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,3,8,9,2,5,13,21,23)`** | `1,3,8,9,2,5,13,21,23` | `> ()(1^(2,1))(1,1,1)`<br>`≤ ()(1^(2,1),1^(2,1),1)` | `> 02220011111111111`<br>`< 0222` |   | [BTBMS 反查 Y 的下界](papers/iblp/leaf.md)、[Y(1,3,9) 的上界](papers/iblp/chain-0222.md)、[末位 8 的反向比较](papers/y_btbms/eight-lower.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`BTBMS ()(1^(2,2))`** | `> 1,3,8,9,2,5,13,21,23`<br>`< 1,4` | `()(1^(2,2))` | `> 02220011111111111`<br>`< 022` |   | [BTBMS 反查 Y 的下界](papers/iblp/leaf.md)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[低段的五个 iBLP 等式](papers/iblp/fixed-joins.md) |
| **`Y(1,4)`** | `1,4` | `()(1^(2,2),1^(2))` | `022` |   | [iBLP 与 Y 的整数点](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/JointNext/Integer.lean)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md) |
| **`Y(1,5)`** | `1,5` | `()(1^(2,2),1^(2,2),1^(2))` | `023` |   | [iBLP 与 Y 的整数点](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/JointNext/Integer.lean)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md) |
| **`Y(1,6)`** | `1,6` | `()(1^(2,2),1^(2,2),1^(2,2),1^(2))` | `024` |   | [iBLP 与 Y 的整数点](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/JointNext/Integer.lean)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md) |
| **`Y(1,7)`** | `1,7` | `()(1^(2,2),1^(2,2),1^(2,2),1^(2,2),1^(2))` | `025` |   | [iBLP 与 Y 的整数点](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/JointNext/Integer.lean)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md) |
| **`lim(Y)`** | 极限 | `()(1^(2,2)(2))` | `02` | `1,4` | [整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[iBLP 的 01 与 02](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/OneYExact.lean)、[单名下界](papers/ard/G-mixed.md)、[ARD 嵌入 ARD2](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard-le-ard2-13.zh-CN.md) |

Y(1,3,9) ≤ iBLP `0222`。当前没有判定它与 BTBMS `()(1^(2,2))` 的相对位置。

## 从 lim(Y) 以上到 lim(ω-Y)

| 序数 | ARD | ARD2 | 弱岩浆 ω-Y | BTBMS | iBLP | e0MN | PTO | 证明 |
|---|---|---|---|---|---|---|---|---|
| **`PTO(G₁)`** | `< 1,2` | `< 1,3` | `> 1,4`<br>`< 1,5` | `> ()(1^(2,2)(2))`<br>`< ()(1^(2,2)(3))` | `> 02`<br>`< 030111[2][10]` |   | `G₁` | [单名下界](papers/ard/G-mixed.md)、[ARD 嵌入 ARD2](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard-le-ard2-13.zh-CN.md)、[ARD 与 ARD2 的界](papers/ard/ARD-two.md)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) |
| **`ARD(1,2)`** | `1,2` | `< 1,3` | `> 1,4`<br>`< 1,5` | `> ()(1^(2,2)(2))`<br>`< ()(1^(2,2)(3))` | `> 02`<br>`< 030111[2][10]` |   |   | [单名下界](papers/ard/G-mixed.md)、[ARD 嵌入 ARD2](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard-le-ard2-13.zh-CN.md)、[ARD 与 ARD2 的界](papers/ard/ARD-two.md)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) |
| **`lim(ARD)`** | 极限 | `≤ 1,3` | `> 1,4`<br>`< 1,5` | `> ()(1^(2,2)(2))`<br>`< ()(1^(2,2)(3))` | `> 02`<br>`< 030111[2][10]` | `≤ 1,3,14,1,6,54` |   | [ARD 嵌入 ARD2](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard-le-ard2-13.zh-CN.md)、[ARD 与 ARD2 的界](papers/ard/ARD-two.md)、[e0MN 的三个覆盖界](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/order-comparisons/README.zh-CN.md)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) |
| **`≤ ARD2(1,3)`** |   | `1,3` | `> 1,4`<br>`< 1,5` | `> ()(1^(2,2)(2))`<br>`< ()(1^(2,2)(3))` | `> 02`<br>`< 030111[2][10]` |   |   | [ARD 嵌入 ARD2](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/proofs/paper/ard-le-ard2-13.zh-CN.md)、[ARD 与 ARD2 的界](papers/ard/ARD-two.md)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) |
| **`lim(ARD2)`** |   | 极限 | `> 1,4`<br>`< 1,5` | `> ()(1^(2,2)(2))`<br>`< ()(1^(2,2)(3))` | `> 02`<br>`< 030111[2][10]` | `≤ 1,3,14,1,6,185` |   | [ARD 与 ARD2 的界](papers/ard/ARD-two.md)、[e0MN 的三个覆盖界](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/order-comparisons/README.zh-CN.md)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) |
| **`弱岩浆 ω-Y(1,5)`** |   |   | `1,5` | `> ()(1^(2,2)(2))`<br>`< ()(1^(2,2)(3))` | `> 02`<br>`≤ 030111[2]` |   |   | [ARD 与 ARD2 的界](papers/ard/ARD-two.md)、[弱岩浆 ω-Y 的地址](papers/ard/IBLP.md)、[整数点与 lim(Y)](papers/y_btbms/integers.zh.md)、[弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) |
| **`lim(ω-Y)`** |   |   | 极限 | `()(1^(2,2)(3))` | `030111` | `≤ 1,3,14,2 †` |   | [弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md)、[弱岩浆 ω-Y 的地址](papers/ard/IBLP.md)、[e0MN 的三个覆盖界](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/order-comparisons/README.zh-CN.md) |

† 弱岩浆 ω-Y 到普通 e0MN 的界保留原稿所列有限山脉引理。

## A 链，从 lim(ω-Y) 到三阶 Π²₁ 的校准点

| 序数 | iBLP | e0MN | PTO | 证明 |
|---|---|---|---|---|
| **`A　iBLP 03011`** | `03011` | `< ()(1:ω^ω)(2:ω^ω+ω)[24]` |   | [高段共同下界](papers/ard/star_closure.md) |
| **`A　iBLP 030120000111111111112002`** | `030120000111111111112002` | `< ()(1:ω^ω)(2:ω^ω+ω)[24]` |   | [高段共同下界](papers/ard/star_closure.md) |
| **`A　iBLP 03012000011111111111200300`** | `03012000011111111111200300` | `< ()(1:ω^ω)(2:ω^ω+ω)[24]` |   | [高段共同下界](papers/ard/star_closure.md) |
| **`A　iBLP 0301200001111111111120030`** | `0301200001111111111120030` | `< ()(1:ω^ω)(2:ω^ω+ω)[24]` |   | [高段共同下界](papers/ard/star_closure.md) |
| **`A　e0MN ()(1:ω^ω)(2:ω^ω+ω)[24]`** | `> 0301200001111111111120030`<br>`< 0302` | `()(1:ω^ω)(2:ω^ω+ω)[24]` |   | [高段共同下界](papers/ard/star_closure.md)、[e0MN 的上界](papers/iblp/e0mn.md) |
| **`A　lim(e0MN)`** | `> 0301200001111111111120030`<br>`< 0302` | 极限 |   | [e0MN 的上界](papers/iblp/e0mn.md)、[高段共同下界](papers/ard/star_closure.md) |
| **`A　PTO(KP+ω₁)`** | `> 0301200001111111111120030`<br>`< 0302` |   | `KPω + ∃ω₁` | [KP 的上界](papers/iblp/kp-strict.md)、[e0MN 的上界](papers/iblp/e0mn.md)、[高段共同下界](papers/ard/star_closure.md) |
| **`A　PTO(Π²₁-CA₀)`** | `0302` |   | `Π²₁-CA₀` | [三阶校准](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ZThree/Equality.lean)、[KP 的上界](papers/iblp/kp-strict.md) |

## B 链，也从 lim(ω-Y) 出发

| 序数 | BTBMS | BLBMS v2 | iBLP | 证明 |
|---|---|---|---|---|
| **`B　lim(BTBMS)`** | 极限 | `()(1^(2))(2)` | `> 030111`<br>`< 0303` | [BLBMS 的切口](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/blbms/btbms-cut.zh-CN.md)、[BLBMS 的全域上界](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/blbms/well-ordering.zh-CN.md)、[三阶校准](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ZThree/Equality.lean)、[BTBMS 的有条件上界](https://github.com/cw-ggg/BTBMS-KP-Upper-Bound/blob/c514b99776dbfcf88fad915546e3c97d6f75bcf8/README.md)、[弱岩浆 ω-Y 与 3211](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/blob/af781a53d4b69c981321c2ca445356931ba1903e/README.md) |
| **`B　lim(BLBMS)`** |   | 极限 | `> 030111`<br>`< 0303` | [BLBMS 的切口](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/blbms/btbms-cut.zh-CN.md)、[BLBMS 的全域上界](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/blbms/well-ordering.zh-CN.md)、[三阶校准](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ZThree/Equality.lean) |

另采用 cw-ggg 引用的外部定理时，lim(BTBMS) 的 iBLP 上界可降至 `0302`。

## 高于两条链的已知序数

| 序数 | iBLP | PTO | 证明 |
|---|---|---|---|
| **`合流　PTO(Π²₂-CA₀)`** | `0303` | `Π²₂-CA₀` | [三阶校准](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ZThree/Equality.lean)、[BLBMS 的全域上界](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/research/blbms/well-ordering.zh-CN.md) |
| **`合流　PTO(Z₃)`** | `030` | `Z₃` | [三阶校准](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ZThree/Equality.lean) |

## 低段原式

这些行的 e0MN 计数与 SRD 相同。除去极限行，对应的 ARD 和 ARD2 计数在最前面多一个 1。四套程序重放 1171 个步骤，见[标准路径](table/rows.json)和[同构依据](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md)。

| 序数 | SRD 计数 | SRD 父表 | 普通 e0MN | ARD 与 ARD2 的共同父表 |
|---|---|---|---|---|
| **`B(ω²)`** | `1,2,4,8,4` | `[][1][2,2][3,3,3][2,2]` | `()(1:1)(2:2)(3:3)(2:2)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)]` |
| **`B(ω²)^ω`** | `1,2,4,8,4,1,2,9,38,4,3` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][7]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(7:1)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,7,0)]` |
| **`ε⁺(B(ω²))`** | `1,2,4,8,4,1,2,9,38,4,4` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][7,7]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(7:2)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,7,1)]` |
| **`TBMS 平行叶极限`** | `1,2,4,8,4,1,2,9,38,4,5,12,41,42` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][10][11,11,11,11,11,11,11][12,12,12,12,12,12,12,12][13]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(10:1)(11:7)(12:8)(13:1)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,10,0)][(0,11,6)][(0,12,7)][(0,13,0)]` |
| **`B(ω²+1)`** | `1,2,4,8,4,1,2,9,38,4,5,12,42` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][10][11,11,11,11,11,11,11][12,12,12,12,12,12,12,12,12]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(10:1)(11:7)(12:9)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,10,0)][(0,11,6)][(0,12,8)]` |
| **`B(ω²+2)`** | `1,2,4,8,4,1,2,9,38,4,5,12,43` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][10][11,11,11,11,11,11,11][12,12,12,12,12,12,12,12,12,12]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(10:1)(11:7)(12:10)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,10,0)][(0,11,6)][(0,12,9)]` |
| **`B(ω²+3)`** | `1,2,4,8,4,1,2,9,38,4,5,12,44` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][10][11,11,11,11,11,11,11][12,12,12,12,12,12,12,12,12,12,12]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(10:1)(11:7)(12:11)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,10,0)][(0,11,6)][(0,12,10)]` |
| **`B(ω²+ω+1)`** | `1,2,4,8,4,1,2,9,38,4,5,12,45` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][10][11,11,11,11,11,11,11][12,12,12,12,12,12,12,12,12,12,12,12]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(10:1)(11:7)(12:12)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,10,0)][(0,11,6)][(0,12,11)]` |
| **`B(ω²×2)`** | `1,2,4,8,4,1,2,9,38,4,5,12,45,7` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][10][11,11,11,11,11,11,11][12,12,12,12,12,12,12,12,12,12,12,12][11,11]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(10:1)(11:7)(12:12)(11:2)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,10,0)][(0,11,6)][(0,12,11)][(0,11,1)]` |
| **`B(ω³)`** | `1,2,4,8,4,1,2,9,38,4,6` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7][10,7]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:2)(10:1;7:2)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,1)][(0,10,0),(0,7,1)]` |
| **`SRD(1,2,4,8,4,2)[1]`** | `1,2,4,8,4,1,2,9,38,9` | `[][1][2,2][3,3,3][2,2][][6][7,7,7,7,7,7,7][8,8,8,8,8,8,8,8][7,7,7,7,7,7,7]` | `()(1:1)(2:2)(3:3)(2:2)()(6:1)(7:7)(8:8)(7:7)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][][(0,6,0)][(0,7,6)][(0,8,7)][(0,7,6)]` |
| **`SRD(1,2,4,8,4,2)`** | `1,2,4,8,4,2` | `[][1][2,2][3,3,3][2,2][1]` | `()(1:1)(2:2)(3:3)(2:2)(1:1)` | `[][][(0,1,0)][(0,2,1)][(0,3,2)][(0,2,1)][(0,1,0)]` |
| **`lim(SRD)`** | 极限 | `[0]` | `()(1:ω)` | `[][][(0,1,1)]` |

## 读表说明

| 记号 | 约定 |
|---|---|
| 比较方向 | 按严格初段序型从小到大排列。行名前有 ≤ 表示上一行可能与本行相等。 |
| 高段分支 | 主链到 lim(ω-Y) 分开。A、B 各自递增，跨链不按行号判断大小。两条链都低于 0303。 |
| 同一行 | 直接写表达式表示等号。带 <、≤、>、≥ 时，把本行序数放在左边读。两条界同时成立。空白表示本表未给出换算。 |
| 极限 | 各记号标准有限项的序型，不计外顶。极限所在行可以和另一列的有限项相等。 |
| 证据 | 新推导尚未经 Lean 形式化。原版程序核对有限路径，无法替代全称证明。各条依据见配套的 Markdown 表。 |
| Y 序列与 SRD | Y 用带提升的 1-Y。弱岩浆 ω-Y 取无提取版。SRD 用隐根 SRPD。计数显示按原生列分隔，10 是一个数。 |
| 低段计数 | SRD、ARD、ARD2 和 e0MN 的逗号数字是计数显示。通过给有限行图前置一空列，ARD、ARD2 各多一个首 1。 |
| iBLP | 从原版 initial 开始逐个取项。多位下标用方括号，030111[2][10] 末尾的 10 是一次操作。所有前导零均保留。 |
| TBMS 和 BTBMS | 父列按一基打印，() 等于 (0)。指数中的子图可含多列。BLBMS v2 也按列标显示。 |
| B、B₁、B₂ | B(h) 是行高 h 的普通恒父列的秩。B₁ 枚举 B 的不动点，B₂ 枚举 B₁ 的不动点，均从 0 起。ε⁺(γ) 是严格超过 γ 的第一个 ε 数。 |
| SRD 与 Y | SRD(1,2,4,8,4,2) 是否等于 Y(1,3,4,2,5,8,10,4,9,14,17,9) 仍未确定。 |
| iBLP 的两个中间点 | B₂(0) = iBLP 02220011111111111 < SRD(1,2,4,8,4,2)[1]。Y(1,3,9) ≤ iBLP 0222。这两个点与相邻部分序数的先后尚未排定。 |
| 高段下界 | 普通 e0MN 的 ()(1:ω^ω)(2:ω^ω+ω)[24] 严格介于 iBLP 0301200001111111111120030 与 lim(e0MN) 之间。 |
| 无穷与不可数序数 | KP+ω₁ 指含无穷及全公式集合归纳的 KPω 加上存在 ω₁。 |
| 理论 | PTO 取指定程序呈示的可证良序谱上确界。Π²₁ 与 Π²₂ 的上标均为 2。 |
| 整数点 | 每个 m ≥ 1，Y(1,m+3) = iBLP 02[m+1]。普通 BTBMS 第二列将 m 个 1^(2,2) 与末尾一个 1^(2) 用逗号连接。 |

# 按版本找规则、手稿和 NER · [English](browse.md)

[总览](README.zh-CN.md) · [设计路线](history.zh-CN.md) · [反例](cases.zh-CN.md) · [会话索引](sources.zh-CN.md) · [规则草稿](08-drafts/README.zh-CN.md)

下表列各版的入口。每节标题链接到该组的详细目录。NER 栏提供可读的 JavaScript 源码，空白栏以横线表示。

## [01　映射列、连线与 WBM-C](01-matrices/README.zh-CN.md)

| 版本 | 文稿 | 核心 | NER |
|---|---|---|---|
| MCS | [原稿](01-matrices/MCS/README.zh-CN.md) · [界](01-matrices/MCS/bounds.zh-CN.md) | [mcs.py](01-matrices/MCS/mcs.py) | [MCS-fan-grouped](01-matrices/MCS/MCS-fan-grouped.ne-rewritten.js) · [MCS-fan](01-matrices/MCS/MCS-fan.ne-rewritten.js) · [MCS-grouped](01-matrices/MCS/MCS-grouped.ne-rewritten.js) · [MCS](01-matrices/MCS/MCS.ne-rewritten.js) |
| MCS-omega | [原稿](01-matrices/MCS-omega/README.zh-CN.md) · [界](01-matrices/MCS-omega/bounds.zh-CN.md) | [mcs_omega.py](01-matrices/MCS-omega/mcs_omega.py) | [MCS-omega](01-matrices/MCS-omega/MCS-omega.ne-rewritten.js) |
| WCS-omega | [导读](01-matrices/WCS-omega/README.zh-CN.md) · [定义](01-matrices/WCS-omega/definition.zh-CN.md) | [wcs.py](01-matrices/WCS-omega/wcs.py) | [WCS-omega](01-matrices/WCS-omega/WCS-omega.ne-rewritten.js) |
| WBM-CNF | [原稿](01-matrices/WBM-CNF/README.zh-CN.md) · [证明](01-matrices/WBM-CNF/proof.zh-CN.md) | [wbm_c.py](01-matrices/WBM-CNF/wbm_c.py) | [WBM-C](01-matrices/WBM-CNF/WBM-C.ne-rewritten.js) |
| WBM-C-steps | [原稿](01-matrices/WBM-C-steps/README.zh-CN.md) | [check_steps.py](01-matrices/WBM-C-steps/check_steps.py) | — |
| WBM 各点定位 | [原稿](01-matrices/locations/README.zh-CN.md) · [第五项](01-matrices/locations/fifth-square.zh-CN.md) | — | — |

## [02　GWC 分级连线列](02-gwc/README.zh-CN.md)

| 版本 | 文稿 | 核心 | NER |
|---|---|---|---|
| GWC | [原稿](02-gwc/GWC/README.zh-CN.md) · [余量增长](02-gwc/GWC/余量增长.zh-CN.md) | [gwc.py](02-gwc/GWC/gwc.py) · [gwc_pairs.py](02-gwc/GWC/gwc_pairs.py) | [GWC](02-gwc/GWC/GWC.ne-rewritten.js) |
| GWC-L | [原稿](02-gwc/GWC-L/README.zh-CN.md) · [比较](02-gwc/GWC-L/比较.zh-CN.md) | [gwc_local.py](02-gwc/GWC-L/gwc_local.py) · [gwc_local_signed.py](02-gwc/GWC-L/gwc_local_signed.py) | [GWC-L](02-gwc/GWC-L/GWC-L.ne-rewritten.js) |
| GWC-B | [原稿](02-gwc/GWC-B/README.zh-CN.md) · [二行对照](02-gwc/GWC-B/二行对照.zh-CN.md) | [gwc_block.py](02-gwc/GWC-B/gwc_block.py) · [gwc_block_signed.py](02-gwc/GWC-B/gwc_block_signed.py) | [GWC-B](02-gwc/GWC-B/GWC-B.ne-rewritten.js) |
| GWC-R | [原稿](02-gwc/GWC-R/README.zh-CN.md) · [二行对照](02-gwc/GWC-R/二行对照.zh-CN.md) | [gwc_r.py](02-gwc/GWC-R/gwc_r.py) | [GWC-R](02-gwc/GWC-R/GWC-R.ne-rewritten.js) |
| GWC-I | [原稿](02-gwc/GWC-I/README.zh-CN.md) · [二行对照](02-gwc/GWC-I/二行对照.zh-CN.md) | [gwc_i.py](02-gwc/GWC-I/gwc_i.py) | [GWC-I](02-gwc/GWC-I/GWC-I.ne-rewritten.js) |
| GWC-J | [原稿](02-gwc/GWC-J/README.zh-CN.md) · [二行对照](02-gwc/GWC-J/二行对照.zh-CN.md) | [gwc_j.py](02-gwc/GWC-J/gwc_j.py) | [GWC-J](02-gwc/GWC-J/GWC-J.ne-rewritten.js) |
| GWC-M | [原稿](02-gwc/GWC-M/README.zh-CN.md) · [二行对照](02-gwc/GWC-M/二行对照.zh-CN.md) | [gwc_matrix.py](02-gwc/GWC-M/gwc_matrix.py) | [GWC-M](02-gwc/GWC-M/GWC-M.ne-rewritten.js) |
| GWC-S | — | [gwc_s.py](02-gwc/GWC-S/gwc_s.py) | [GWC-S](02-gwc/GWC-S/GWC-S.ne-rewritten.js) |
| GWC-D | [原稿](02-gwc/GWC-D/README.zh-CN.md) · [系数](02-gwc/GWC-D/系数.zh-CN.md) | [rule.py](02-gwc/GWC-D/rule.py) · [gwc_d.py](02-gwc/GWC-D/gwc_d.py) | [GWC-D](02-gwc/GWC-D/GWC-D.ne-rewritten.js) |
| GWC-E | — | [rule.py](02-gwc/GWC-E/rule.py) · [gwc_e.py](02-gwc/GWC-E/gwc_e.py) | [GWC-E](02-gwc/GWC-E/GWC-E.ne-rewritten.js) |
| GWC-P | [原稿](02-gwc/GWC-P/README.zh-CN.md) · [前九项](02-gwc/GWC-P/前九项.zh-CN.md) | [rule.py](02-gwc/GWC-P/rule.py) · [gwc_p.py](02-gwc/GWC-P/gwc_p.py) | [GWC-P](02-gwc/GWC-P/GWC-P.ne-rewritten.js) |
| GWC-Phi | [原稿](02-gwc/GWC-Phi/README.zh-CN.md) · [SGH](02-gwc/GWC-Phi/SGH.zh-CN.md) | [gwc_phi.py](02-gwc/GWC-Phi/gwc_phi.py) | [GWC-Phi](02-gwc/GWC-Phi/GWC-Phi.ne-rewritten.js) |
| GWC-Phi-Return | [原稿](02-gwc/GWC-Phi-Return/README.zh-CN.md) · [从返回读出序型](02-gwc/GWC-Phi-Return/从返回读出序型.zh-CN.md) | [gwc_phi.py](02-gwc/GWC-Phi-Return/gwc_phi.py) | [GWC-Phi](02-gwc/GWC-Phi-Return/GWC-Phi.ne-rewritten.js) |
| GWC 试验索引 | [导读](02-gwc/experiments/README.zh-CN.md) | — | — |

## [03　ZW 的压缩](03-compact/README.zh-CN.md)

| 版本 | 文稿 | 核心 | NER |
|---|---|---|---|
| ZW-simple | [原稿](03-compact/ZW-simple/README.zh-CN.md) · [上界](03-compact/ZW-simple/upper.zh-CN.md) | [zw.py](03-compact/ZW-simple/zw.py) | [ZW](03-compact/ZW-simple/ZW.ne-rewritten.js) |
| ZW-s | [原稿](03-compact/ZW-s/README.zh-CN.md) · [上界](03-compact/ZW-s/upper.zh-CN.md) | [zws.py](03-compact/ZW-s/zws.py) | [ZW-s](03-compact/ZW-s/ZW-s.ne-rewritten.js) |
| ZW-h | [原稿](03-compact/ZW-h/README.zh-CN.md) · [定义](03-compact/ZW-h/definition.zh-CN.md) | [mini.py](03-compact/ZW-h/mini.py) · [zwh.py](03-compact/ZW-h/zwh.py) | [ZW-h](03-compact/ZW-h/ZW-h.ne-rewritten.js) |
| ZW-r | [原稿](03-compact/ZW-h/regular/README.zh-CN.md) · [上界](03-compact/ZW-h/regular/upper.zh-CN.md) | [mini.py](03-compact/ZW-h/regular/mini.py) · [zwr.py](03-compact/ZW-h/regular/zwr.py) | [ZW-r](03-compact/ZW-h/regular/ZW-r.ne-rewritten.js) |
| 版本对照 | [ZW-r-short](03-compact/ZW-r-short.zh-CN.md) · [ZW-r-vs-PhiR](03-compact/ZW-r-vs-PhiR.zh-CN.md) · [ZW-study](03-compact/ZW-study.zh-CN.md) | — | — |
| ZW-r 良序（Lean） | [原稿](03-compact/ZW-h/regular/lean/README.zh-CN.md) | [Regular.lean](03-compact/ZW-h/regular/lean/Regular.lean) | — |

## [04　Δ、V、Ψ、Θ 与 Γ](04-variants/README.zh-CN.md)

| 版本 | 文稿 | 核心 | NER |
|---|---|---|---|
| ZW-Delta | [原稿](04-variants/ZW-Delta/README.zh-CN.md) · [证明](04-variants/ZW-Delta/proof.zh-CN.md) | [zw_delta1.py](04-variants/ZW-Delta/zw_delta1.py) · [zw_delta0.py](04-variants/ZW-Delta/zw_delta0.py) | [ZW-Delta0](04-variants/ZW-Delta/ZW-Delta0.ne-rewritten.js) · [ZW-Delta1](04-variants/ZW-Delta/ZW-Delta1.ne-rewritten.js) · [ZW-Delta](04-variants/ZW-Delta/ZW-Delta.ne-rewritten.js) |
| ZW-V | [原稿](04-variants/ZW-V/README.zh-CN.md) · [证明](04-variants/ZW-V/proof.zh-CN.md) | [zw_v.py](04-variants/ZW-V/zw_v.py) · [gwc_bridge.py](04-variants/ZW-V/gwc_bridge.py) | [ZW-V](04-variants/ZW-V/ZW-V.ne-rewritten.js) |
| ZW-Psi | [原稿](04-variants/ZW-Psi/README.zh-CN.md) · [规则](04-variants/ZW-Psi/rule.zh-CN.md) | [zpsi.py](04-variants/ZW-Psi/zpsi.py) | [ZW-Psi](04-variants/ZW-Psi/ZW-Psi.ne-rewritten.js) |
| ZW-Theta | [原稿](04-variants/ZW-Theta/README.zh-CN.md) · [界](04-variants/ZW-Theta/bounds.zh-CN.md) | [zw_theta.py](04-variants/ZW-Theta/zw_theta.py) | [ZW-Theta](04-variants/ZW-Theta/ZW-Theta.ne-rewritten.js) |
| ZW-Gamma | — | [zpsi.py](04-variants/ZW-Gamma/zpsi.py) | [ZW-Gamma](04-variants/ZW-Gamma/ZW-Gamma.ne-rewritten.js) |
| ZW-Δ（Lean） | — | [Regular.lean](04-variants/ZW-Delta/lean/Regular.lean) · [Delta.lean](04-variants/ZW-Delta/lean/Delta.lean) | — |

## [05　Π-BMS 与 Π-U](05-pibms/README.zh-CN.md)

| 版本 | 文稿 | 核心 | NER |
|---|---|---|---|
| PiBMS | [原稿](05-pibms/PiBMS/README.zh-CN.md) · [规则](05-pibms/PiBMS/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS/rule.py) | [PiBMS](05-pibms/PiBMS/PiBMS.ne-rewritten.js) |
| PiBMS2 | [原稿](05-pibms/PiBMS2/README.zh-CN.md) · [规则](05-pibms/PiBMS2/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS2/rule.py) | [PiBMS](05-pibms/PiBMS2/PiBMS.ne-rewritten.js) |
| PiBMS3 | [原稿](05-pibms/PiBMS3/README.zh-CN.md) · [规则](05-pibms/PiBMS3/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS3/rule.py) | [PiBMS](05-pibms/PiBMS3/PiBMS.ne-rewritten.js) |
| PiBMS4 | [原稿](05-pibms/PiBMS4/README.zh-CN.md) · [简明规则](05-pibms/PiBMS4/short.zh-CN.md) | [rule.py](05-pibms/PiBMS4/rule.py) | [PiBMS](05-pibms/PiBMS4/PiBMS.ne-rewritten.js) |
| PiBMS5 | [原稿](05-pibms/PiBMS5/README.zh-CN.md) · [简明规则](05-pibms/PiBMS5/short.zh-CN.md) | [rule.py](05-pibms/PiBMS5/rule.py) | [PiBMS](05-pibms/PiBMS5/PiBMS.ne-rewritten.js) |
| PiBMS6 | [原稿](05-pibms/PiBMS6/README.zh-CN.md) · [简明规则](05-pibms/PiBMS6/short.zh-CN.md) | [rule.py](05-pibms/PiBMS6/rule.py) | [PiBMS](05-pibms/PiBMS6/PiBMS.ne-rewritten.js) |
| PiBMS7 | [简明规则](05-pibms/PiBMS7/short.zh-CN.md) · [规则](05-pibms/PiBMS7/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS7/rule.py) | [PiBMS](05-pibms/PiBMS7/PiBMS.ne-rewritten.js) |
| Π-U I | [简明规则](05-pibms/PiU/short.zh-CN.md) | [rule.py](05-pibms/PiU/rule.py) | — |
| Π-U II | [简明规则](05-pibms/PiU2/short.zh-CN.md) | [rule.py](05-pibms/PiU2/rule.py) | [Π-U II](05-pibms/PiU2/PiU2.ne-rewritten.js) |
| Π-U III | [三版对照与核查](05-pibms/PiU3/README.zh-CN.md) | [rule.py](05-pibms/PiU3/rule.py) | [Π-U III](05-pibms/PiU3/PiU3.ne-rewritten.js) |

## [06　Fold-BM 与回传矩阵](06-fold/README.zh-CN.md)

| 版本 | 文稿 | 核心 | NER |
|---|---|---|---|
| Fold-BM | [导读](06-fold/Fold-BM/README.md) · [BTBMS 对照](06-fold/Fold-BM/BTBMS.md) | [fold_bm.py](06-fold/Fold-BM/fold_bm.py) | [Fold-BM](06-fold/Fold-BM/Fold-BM.ne-rewritten.js) |
| Fold-P | [导读](06-fold/Fold-P/README.md) · [强度](06-fold/Fold-P/strength.md) | [fold_p.py](06-fold/Fold-P/fold_p.py) | [Fold-P](06-fold/Fold-P/Fold-P.ne-rewritten.js) |
| Fold-P2 | [导读](06-fold/Fold-P2/README.md) · [normalization](06-fold/Fold-P2/normalization.md) | [fold_p2.py](06-fold/Fold-P2/fold_p2.py) | [Fold-P2](06-fold/Fold-P2/Fold-P2.ne-rewritten.js) |
| Fold-P3 | [导读](06-fold/Fold-P3/README.md) · [规则](06-fold/Fold-P3/rule.md) | [fold_p3.py](06-fold/Fold-P3/fold_p3.py) | — |
| Fold-P4 | [导读](06-fold/Fold-P4/README.zh-CN.md) · [规则](06-fold/Fold-P4/rule.md) | [fold_p4.py](06-fold/Fold-P4/fold_p4.py) | [Fold-P4](06-fold/Fold-P4/Fold-P4.ne-rewritten.js) |
| 版本对照 | — | — | — |

## [07　自由返回树与 BB](07-related/README.zh-CN.md)

| 版本 | 文稿 | 核心 | NER |
|---|---|---|---|
| 自由返回树 | [原稿](07-related/free-return/README.zh-CN.md) · [上界](07-related/free-return/upper.zh-CN.md) | [children.py](07-related/free-return/children.py) · [free.py](07-related/free-return/free.py) | — |
| Zw-BB | [导读](07-related/bb-zw/README.zh-CN.md) · [上界](07-related/bb-zw/upper.zh-CN.md) | — | — |

## [08　规则草稿与成稿的对应](08-drafts/README.zh-CN.md)

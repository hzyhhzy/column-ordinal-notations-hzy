# Rules, manuscripts and NER by version · [中文版](browse.zh-CN.md)

[Overview](README.md) · [History](history.md) · [Cases](cases.md) · [Sources](sources.md) · [Rule drafts](08-drafts/README.md)

Each section heading links to a full file inventory. NER entries are JavaScript source files. A dash means no corresponding file was retained.

## [01 Column maps, wires and WBM-C](01-matrices/README.md)

| Version | Manuscripts | Core | NER |
|---|---|---|---|
| MCS | [Manuscript](01-matrices/MCS/README.zh-CN.md) · [Bounds](01-matrices/MCS/bounds.zh-CN.md) | [mcs.py](01-matrices/MCS/mcs.py) | [MCS-fan-grouped](01-matrices/MCS/MCS-fan-grouped.ne-rewritten.js) · [MCS-fan](01-matrices/MCS/MCS-fan.ne-rewritten.js) · [MCS-grouped](01-matrices/MCS/MCS-grouped.ne-rewritten.js) · [MCS](01-matrices/MCS/MCS.ne-rewritten.js) |
| MCS-omega | [Manuscript](01-matrices/MCS-omega/README.zh-CN.md) · [Bounds](01-matrices/MCS-omega/bounds.zh-CN.md) | [mcs_omega.py](01-matrices/MCS-omega/mcs_omega.py) | [MCS-omega](01-matrices/MCS-omega/MCS-omega.ne-rewritten.js) |
| WCS-omega | [Guide](01-matrices/WCS-omega/README.md) · [Definition](01-matrices/WCS-omega/definition.zh-CN.md) | [wcs.py](01-matrices/WCS-omega/wcs.py) | [WCS-omega](01-matrices/WCS-omega/WCS-omega.ne-rewritten.js) |
| WBM-CNF | [Manuscript](01-matrices/WBM-CNF/README.zh-CN.md) · [Proof](01-matrices/WBM-CNF/proof.zh-CN.md) | [wbm_c.py](01-matrices/WBM-CNF/wbm_c.py) | [WBM-C](01-matrices/WBM-CNF/WBM-C.ne-rewritten.js) |
| WBM-C-steps | [Manuscript](01-matrices/WBM-C-steps/README.zh-CN.md) | [check_steps.py](01-matrices/WBM-C-steps/check_steps.py) | — |
| WBM landmarks | [Manuscript](01-matrices/locations/README.zh-CN.md) · [Fifth term](01-matrices/locations/fifth-square.zh-CN.md) | — | — |

## [02 GWC and graded wires](02-gwc/README.md)

| Version | Manuscripts | Core | NER |
|---|---|---|---|
| GWC | [Manuscript](02-gwc/GWC/README.zh-CN.md) · [Growth of residual levels](02-gwc/GWC/余量增长.zh-CN.md) | [gwc.py](02-gwc/GWC/gwc.py) · [gwc_pairs.py](02-gwc/GWC/gwc_pairs.py) | [GWC](02-gwc/GWC/GWC.ne-rewritten.js) |
| GWC-L | [Manuscript](02-gwc/GWC-L/README.zh-CN.md) · [Comparison](02-gwc/GWC-L/比较.zh-CN.md) | [gwc_local.py](02-gwc/GWC-L/gwc_local.py) · [gwc_local_signed.py](02-gwc/GWC-L/gwc_local_signed.py) | [GWC-L](02-gwc/GWC-L/GWC-L.ne-rewritten.js) |
| GWC-B | [Manuscript](02-gwc/GWC-B/README.zh-CN.md) · [Two-row comparison](02-gwc/GWC-B/二行对照.zh-CN.md) | [gwc_block.py](02-gwc/GWC-B/gwc_block.py) · [gwc_block_signed.py](02-gwc/GWC-B/gwc_block_signed.py) | [GWC-B](02-gwc/GWC-B/GWC-B.ne-rewritten.js) |
| GWC-R | [Manuscript](02-gwc/GWC-R/README.zh-CN.md) · [Two-row comparison](02-gwc/GWC-R/二行对照.zh-CN.md) | [gwc_r.py](02-gwc/GWC-R/gwc_r.py) | [GWC-R](02-gwc/GWC-R/GWC-R.ne-rewritten.js) |
| GWC-I | [Manuscript](02-gwc/GWC-I/README.zh-CN.md) · [Two-row comparison](02-gwc/GWC-I/二行对照.zh-CN.md) | [gwc_i.py](02-gwc/GWC-I/gwc_i.py) | [GWC-I](02-gwc/GWC-I/GWC-I.ne-rewritten.js) |
| GWC-J | [Manuscript](02-gwc/GWC-J/README.zh-CN.md) · [Two-row comparison](02-gwc/GWC-J/二行对照.zh-CN.md) | [gwc_j.py](02-gwc/GWC-J/gwc_j.py) | [GWC-J](02-gwc/GWC-J/GWC-J.ne-rewritten.js) |
| GWC-M | [Manuscript](02-gwc/GWC-M/README.zh-CN.md) · [Two-row comparison](02-gwc/GWC-M/二行对照.zh-CN.md) | [gwc_matrix.py](02-gwc/GWC-M/gwc_matrix.py) | [GWC-M](02-gwc/GWC-M/GWC-M.ne-rewritten.js) |
| GWC-S | — | [gwc_s.py](02-gwc/GWC-S/gwc_s.py) | [GWC-S](02-gwc/GWC-S/GWC-S.ne-rewritten.js) |
| GWC-D | [Manuscript](02-gwc/GWC-D/README.zh-CN.md) · [Coefficients](02-gwc/GWC-D/系数.zh-CN.md) | [rule.py](02-gwc/GWC-D/rule.py) · [gwc_d.py](02-gwc/GWC-D/gwc_d.py) | [GWC-D](02-gwc/GWC-D/GWC-D.ne-rewritten.js) |
| GWC-E | — | [rule.py](02-gwc/GWC-E/rule.py) · [gwc_e.py](02-gwc/GWC-E/gwc_e.py) | [GWC-E](02-gwc/GWC-E/GWC-E.ne-rewritten.js) |
| GWC-P | [Manuscript](02-gwc/GWC-P/README.zh-CN.md) · [First nine terms](02-gwc/GWC-P/前九项.zh-CN.md) | [rule.py](02-gwc/GWC-P/rule.py) · [gwc_p.py](02-gwc/GWC-P/gwc_p.py) | [GWC-P](02-gwc/GWC-P/GWC-P.ne-rewritten.js) |
| GWC-Phi | [Manuscript](02-gwc/GWC-Phi/README.zh-CN.md) · [SGH](02-gwc/GWC-Phi/SGH.zh-CN.md) | [gwc_phi.py](02-gwc/GWC-Phi/gwc_phi.py) | [GWC-Phi](02-gwc/GWC-Phi/GWC-Phi.ne-rewritten.js) |
| GWC-Phi-Return | [Manuscript](02-gwc/GWC-Phi-Return/README.zh-CN.md) · [Reading order types from returns](02-gwc/GWC-Phi-Return/从返回读出序型.zh-CN.md) | [gwc_phi.py](02-gwc/GWC-Phi-Return/gwc_phi.py) | [GWC-Phi](02-gwc/GWC-Phi-Return/GWC-Phi.ne-rewritten.js) |
| GWC trials | [Guide](02-gwc/experiments/README.md) | — | — |

## [03 Shorter ZW rules](03-compact/README.md)

| Version | Manuscripts | Core | NER |
|---|---|---|---|
| ZW-simple | [Manuscript](03-compact/ZW-simple/README.zh-CN.md) · [Upper bound](03-compact/ZW-simple/upper.zh-CN.md) | [zw.py](03-compact/ZW-simple/zw.py) | [ZW](03-compact/ZW-simple/ZW.ne-rewritten.js) |
| ZW-s | [Manuscript](03-compact/ZW-s/README.zh-CN.md) · [Upper bound](03-compact/ZW-s/upper.zh-CN.md) | [zws.py](03-compact/ZW-s/zws.py) | [ZW-s](03-compact/ZW-s/ZW-s.ne-rewritten.js) |
| ZW-h | [Manuscript](03-compact/ZW-h/README.zh-CN.md) · [Definition](03-compact/ZW-h/definition.zh-CN.md) | [mini.py](03-compact/ZW-h/mini.py) · [zwh.py](03-compact/ZW-h/zwh.py) | [ZW-h](03-compact/ZW-h/ZW-h.ne-rewritten.js) |
| ZW-r | [Manuscript](03-compact/ZW-h/regular/README.zh-CN.md) · [Upper bound](03-compact/ZW-h/regular/upper.zh-CN.md) | [mini.py](03-compact/ZW-h/regular/mini.py) · [zwr.py](03-compact/ZW-h/regular/zwr.py) | [ZW-r](03-compact/ZW-h/regular/ZW-r.ne-rewritten.js) |
| Cross-version comparisons | [ZW-r-short](03-compact/ZW-r-short.zh-CN.md) · [ZW-r-vs-PhiR](03-compact/ZW-r-vs-PhiR.zh-CN.md) · [ZW-study](03-compact/ZW-study.zh-CN.md) | — | — |
| ZW-r well-ordering (Lean) | [Manuscript](03-compact/ZW-h/regular/lean/README.zh-CN.md) | [Regular.lean](03-compact/ZW-h/regular/lean/Regular.lean) | — |

## [04 Δ, V, Ψ, Θ and Γ](04-variants/README.md)

| Version | Manuscripts | Core | NER |
|---|---|---|---|
| ZW-Delta | [Manuscript](04-variants/ZW-Delta/README.zh-CN.md) · [Proof](04-variants/ZW-Delta/proof.zh-CN.md) | [zw_delta1.py](04-variants/ZW-Delta/zw_delta1.py) · [zw_delta0.py](04-variants/ZW-Delta/zw_delta0.py) | [ZW-Delta0](04-variants/ZW-Delta/ZW-Delta0.ne-rewritten.js) · [ZW-Delta1](04-variants/ZW-Delta/ZW-Delta1.ne-rewritten.js) · [ZW-Delta](04-variants/ZW-Delta/ZW-Delta.ne-rewritten.js) |
| ZW-V | [Manuscript](04-variants/ZW-V/README.zh-CN.md) · [Proof](04-variants/ZW-V/proof.zh-CN.md) | [zw_v.py](04-variants/ZW-V/zw_v.py) · [gwc_bridge.py](04-variants/ZW-V/gwc_bridge.py) | [ZW-V](04-variants/ZW-V/ZW-V.ne-rewritten.js) |
| ZW-Psi | [Manuscript](04-variants/ZW-Psi/README.zh-CN.md) · [Rules](04-variants/ZW-Psi/rule.zh-CN.md) | [zpsi.py](04-variants/ZW-Psi/zpsi.py) | [ZW-Psi](04-variants/ZW-Psi/ZW-Psi.ne-rewritten.js) |
| ZW-Theta | [Manuscript](04-variants/ZW-Theta/README.zh-CN.md) · [Bounds](04-variants/ZW-Theta/bounds.zh-CN.md) | [zw_theta.py](04-variants/ZW-Theta/zw_theta.py) | [ZW-Theta](04-variants/ZW-Theta/ZW-Theta.ne-rewritten.js) |
| ZW-Gamma | — | [zpsi.py](04-variants/ZW-Gamma/zpsi.py) | [ZW-Gamma](04-variants/ZW-Gamma/ZW-Gamma.ne-rewritten.js) |
| ZW-Δ（Lean） | — | [Regular.lean](04-variants/ZW-Delta/lean/Regular.lean) · [Delta.lean](04-variants/ZW-Delta/lean/Delta.lean) | — |

## [05 Π-BMS and Π-U](05-pibms/README.md)

| Version | Manuscripts | Core | NER |
|---|---|---|---|
| PiBMS | [Manuscript](05-pibms/PiBMS/README.zh-CN.md) · [Rules](05-pibms/PiBMS/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS/rule.py) | [PiBMS](05-pibms/PiBMS/PiBMS.ne-rewritten.js) |
| PiBMS2 | [Manuscript](05-pibms/PiBMS2/README.zh-CN.md) · [Rules](05-pibms/PiBMS2/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS2/rule.py) | [PiBMS](05-pibms/PiBMS2/PiBMS.ne-rewritten.js) |
| PiBMS3 | [Manuscript](05-pibms/PiBMS3/README.zh-CN.md) · [Rules](05-pibms/PiBMS3/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS3/rule.py) | [PiBMS](05-pibms/PiBMS3/PiBMS.ne-rewritten.js) |
| PiBMS4 | [Manuscript](05-pibms/PiBMS4/README.zh-CN.md) · [Short rules](05-pibms/PiBMS4/short.zh-CN.md) | [rule.py](05-pibms/PiBMS4/rule.py) | [PiBMS](05-pibms/PiBMS4/PiBMS.ne-rewritten.js) |
| PiBMS5 | [Manuscript](05-pibms/PiBMS5/README.zh-CN.md) · [Short rules](05-pibms/PiBMS5/short.zh-CN.md) | [rule.py](05-pibms/PiBMS5/rule.py) | [PiBMS](05-pibms/PiBMS5/PiBMS.ne-rewritten.js) |
| PiBMS6 | [Manuscript](05-pibms/PiBMS6/README.zh-CN.md) · [Short rules](05-pibms/PiBMS6/short.zh-CN.md) | [rule.py](05-pibms/PiBMS6/rule.py) | [PiBMS](05-pibms/PiBMS6/PiBMS.ne-rewritten.js) |
| PiBMS7 | [Short rules](05-pibms/PiBMS7/short.zh-CN.md) · [Rules](05-pibms/PiBMS7/rule.zh-CN.md) | [rule.py](05-pibms/PiBMS7/rule.py) | [PiBMS](05-pibms/PiBMS7/PiBMS.ne-rewritten.js) |
| Π-U I | [Short rules](05-pibms/PiU/short.zh-CN.md) | [rule.py](05-pibms/PiU/rule.py) | — |
| Π-U II | [Short rules](05-pibms/PiU2/short.zh-CN.md) | [rule.py](05-pibms/PiU2/rule.py) | [Π-U II](05-pibms/PiU2/PiU2.ne-rewritten.js) |
| Π-U III | [Comparison of all three versions](05-pibms/PiU3/README.md) | [rule.py](05-pibms/PiU3/rule.py) | [Π-U III](05-pibms/PiU3/PiU3.ne-rewritten.js) |

## [06 Fold-BM and parameter returns](06-fold/README.md)

| Version | Manuscripts | Core | NER |
|---|---|---|---|
| Fold-BM | [Guide](06-fold/Fold-BM/README.md) · [BTBMS comparison](06-fold/Fold-BM/BTBMS.md) | [fold_bm.py](06-fold/Fold-BM/fold_bm.py) | [Fold-BM](06-fold/Fold-BM/Fold-BM.ne-rewritten.js) |
| Fold-P | [Guide](06-fold/Fold-P/README.md) · [Strength](06-fold/Fold-P/strength.md) | [fold_p.py](06-fold/Fold-P/fold_p.py) | [Fold-P](06-fold/Fold-P/Fold-P.ne-rewritten.js) |
| Fold-P2 | [Guide](06-fold/Fold-P2/README.md) · [normalization](06-fold/Fold-P2/normalization.md) | [fold_p2.py](06-fold/Fold-P2/fold_p2.py) | [Fold-P2](06-fold/Fold-P2/Fold-P2.ne-rewritten.js) |
| Fold-P3 | [Guide](06-fold/Fold-P3/README.md) · [Rules](06-fold/Fold-P3/rule.md) | [fold_p3.py](06-fold/Fold-P3/fold_p3.py) | — |
| Fold-P4 | [Guide](06-fold/Fold-P4/README.md) · [Rules](06-fold/Fold-P4/rule.md) | [fold_p4.py](06-fold/Fold-P4/fold_p4.py) | [Fold-P4](06-fold/Fold-P4/Fold-P4.ne-rewritten.js) |
| Cross-version comparisons | — | — | — |

## [07 Free returns and the Busy Beaver application](07-related/README.md)

| Version | Manuscripts | Core | NER |
|---|---|---|---|
| Free-return tree | [Manuscript](07-related/free-return/README.zh-CN.md) · [Upper bound](07-related/free-return/upper.zh-CN.md) | [children.py](07-related/free-return/children.py) · [free.py](07-related/free-return/free.py) | — |
| Zw-BB | [Guide](07-related/bb-zw/README.md) · [Upper bound](07-related/bb-zw/upper.zh-CN.md) | — | — |

## [08 Rule drafts and their later versions](08-drafts/README.md)

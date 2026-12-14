# Fold-P4 and parameter returns · [中文版](README.zh-CN.md)

[History](../../history.md) · [Definition and valuation](rule.md) · [60-line core](fold_p4.py) · [Reader](reader.py) · [NER](Fold-P4.ne-rewritten.js)

A zero-height record may be invoked only to the left of its former rightmost usable position. Positive-height records are saved as before. Restricting reuse prevents whole groups of old arguments from returning through the same cut. The [eight-digit example](witness.md) shows the cost. The last open case concerns [very long repetitions](repetition.md).

## Reading the NER views

Load the [NER script](Fold-P4.ne-rewritten.js). Try `Z` and `A`, then `MIX`, `REP` and `REP[2]^11`. The equivalent displays give the generating path, copy batches, base and parent numbers, levels and cuts, and the last return. Diagram modes 0–3 show the column structure, last return or copy, generating path and fundamental sequence.

| Input | Counts | What to look for |
|---|---|---|
| `J` | `4,3,3,3` | Common origin of the next two examples |
| `Z` | `4,3,3,1,2` | Exponents 2, 3, 5, 8, 12 become 2, 3, 4, 5, 6. The first coefficient remains 2 |
| `A` | `4,3,3,2,1,1,1,2` | The same word changes value from P3 to P4 |
| `MIX` | `5,4,4,1,3,1,2` | Returns across levels |
| `REP` | `5,5,4,4,3,3,3,2,1,2,2,2` | Nearly identical descendants under repeated `[2]` |

[One level](single.md) · [Two levels](witness.md) · [Fixed suffixes](stability.md)

## Landmarks

The [low part](../Fold-P/low.md), [single-level computation](single.md) and [strength argument](strength.md) use $\lambda=\lim(\mathrm{BMS})$ and $U$ for the enumeration of positive fixed points of the row function, with $U_0=0$.

| Position | Counts |
|---|---|
| $\omega$, $\varepsilon_0$, $\zeta_0$ | `1,2`, `1,2,4`, `1,2,4,6` |
| $\varphi(\omega,0)$, $\Gamma_0$ | `1,2,4,6,7`, `1,2,4,6,8` |
| BHO, BO, three-row BMS limit | `1,2,4,7`, `1,2,4,8`, `1,2,4,8,16` |
| $\lambda$, $\varepsilon_{\lambda+1}$ | `1,3`, `1,3,2,4,4` |
| TBMS and Fold-BM limits | `2`, `3` |
| $U_{\varepsilon_0}$, $U_\lambda$ | `4`, `5` |
| $\mathrm{PTO}(Z_3)$ | `6` |

The paper reduction places $\mathrm{PTO}(Z_m)$ at $m+3$ for $m\ge3$ and gives
$$
\lvert6[3]\rvert\le\lvert\Pi^2_1\text{-}\mathrm{CA}_0\rvert_{\rm WO}\le\lvert6[8]\rvert.
$$
The side on which `6[5]` lies remains unknown. The compilation of finite derivations, repeated higher-order declarations and the closure argument without choice still need independent review.

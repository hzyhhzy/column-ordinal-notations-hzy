# BLBMS v2 and the BTBMS limit · [中文版](README.zh-CN.md)

**iBLP bounds.** Combining the two paper results below with the [cross-system comparisons](../ordinal-comparisons-20261226/README.md) gives iBLP `030111` < lim(BTBMS) < lim(BLBMS v2) < iBLP `0303`. The sharper bound `0302` for lim(BTBMS) uses an additional external theorem. The position of lim(BLBMS v2) relative to `0302` remains open.

**@142857cs introduced BLBMS. The well-ordering argument uses ideas from @Asheep233's BTBMS well-ordering proof.** The [original NER script](../../external/BLBMS/BLBMS-v2.ne-rewritten.js) is preserved byte for byte. The [source notes](../../SOURCES.md) distinguish the notation, the proof method and the external Lean results.

| Paper result | English guide | Full proof in Chinese |
| --- | --- | --- |
| Well-ordering of the full normalized standard domain in $\Pi^2_2\text{-CA}_0$ | [Axioms and proof outline](well-ordering.md) | [Markdown](well-ordering.zh-CN.md) · [PDF](well-ordering.zh-CN.pdf) |
| The strict BLBMS segment below `J = ()(1^(2))(2)` has order type $\lim(\mathrm{BTBMS})$ | [Two embeddings and bounds](btbms-cut.md) | [Markdown](btbms-cut.zh-CN.md) · [PDF](btbms-cut.zh-CN.pdf) |

The first paper uses default `FS`. Part A, Section 11 establishes descent and the initial-segment property. Part B replaces the initialization argument and verifies the third-order axiom bound. This is an upper bound. The proof leaves open whether $\Pi^2_1\text{-CA}_0$ suffices for the whole domain.

The second paper derives the lower bound in Parts A–C and the reverse inequality in Parts D–E. Part E, Section 9 takes the supremum. Part F sharpens the bounds on the individual children. Neither paper is Lean-certified.

## Reproduce the endpoint

From `Limit`, follow the zero-based indices `31101001111110100102010`, one digit per step. NER prints the endpoint as `(0)(1^(2))(2)`. Its child `J[0]` is `(0)(1^(2))`, strictly below the BTBMS limit. The [comparison guide](btbms-cut.md) lists both displays and the bounds on all children.

Run `node tests/blbms.cjs` at the repository root. The [test](../../tests/blbms.cjs) checks the endpoint, the first nine children and a star-completion example. These finite checks verify the convention used by the papers.

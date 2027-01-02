# BLBMS v2 and the BTBMS limit · [中文版](README.zh-CN.md)

**iBLP bounds.** In the original convention, iBLP `030112000111111111120001` < lim(BTBMS) < lim(BLBMS v2) < iBLP `0302` = PTO(Π²₁-CA₀). The [Lean proof](lean/README.md) bounds the whole BLBMS order directly, then [converts that bound to iBLP](lean/Bound/Placement.lean). The [order embedding](lean/Compare/Strict.lean) places BTBMS below a fixed BLBMS term. The [lower bound](lean/Interval/Bounds.lean) is the supremum of the finite iterations of the next epsilon number, starting at iBLP `030111`. Explicit iBLP addresses for the two limits and their comparisons with PTO(KP + ω₁) remain open here.

**@142857cs introduced BLBMS. The well-ordering argument uses ideas from @Asheep233's BTBMS well-ordering proof.** The [original NER script](../../external/BLBMS/BLBMS-v2.ne-rewritten.js) is preserved byte for byte. The [source notes](../../SOURCES.md) distinguish the notation, the proof method and the external Lean results.

| Result | Main argument | Full proof in Chinese |
| --- | --- | --- |
| Both iBLP bounds and the strict comparison | [Argument](interval.md) · [Combined theorem](lean/Interval/Bounds.lean) · [Embedding](lean/Compare/Strict.lean) | [Endpoints and argument](interval.zh-CN.md) |
| Strict upper bound for the whole standard order by PTO(Π²₁-CA₀) | [Overview](proof.md) · [Lean theorem](lean/Bound/Strict.lean) · [Exact presentation](lean/Certificate/Exact.lean) | [Markdown](proof.zh-CN.md) · [PDF](proof.zh-CN.pdf) |
| Well-ordering of the full normalized standard domain in $\Pi^2_2\text{-CA}_0$ | [Axioms and proof outline](well-ordering.md) | [Markdown](well-ordering.zh-CN.md) · [PDF](well-ordering.zh-CN.pdf) |
| The strict BLBMS segment below `J = ()(1^(2))(2)` has order type $\lim(\mathrm{BTBMS})$ | [Two embeddings and bounds](btbms-cut.md) | [Markdown](btbms-cut.zh-CN.md) · [PDF](btbms-cut.zh-CN.pdf) |

The new argument uses two kinds of prefix substitution. Section 8.3 establishes termination of completion and Section 11 discusses the whole order and the choice of presentation. The older well-ordering paper verifies the finite rules under default `FS` and a two-block axiom bound. The weakest sufficient theory is still unknown.

The cut paper derives the lower bound in Parts A–C and the reverse inequality in Parts D–E. Part E, Section 9 takes the supremum. Part F sharpens the bounds on the individual children. The two older papers remain paper proofs.

## Reproduce the endpoint

From `Limit`, follow the zero-based indices `31101001111110100102010`, one digit per step. NER prints the endpoint as `(0)(1^(2))(2)`. Its child `J[0]` is `(0)(1^(2))`, strictly below the BTBMS limit. The [comparison guide](btbms-cut.md) lists both displays and the bounds on all children.

Run `node tests/blbms.cjs` at the repository root. The [test](../../tests/blbms.cjs) checks the endpoint, the first nine children and a star-completion example. These finite checks verify the convention used by the papers.

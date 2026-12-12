# WBM-C in Lean · [中文版](README.zh-CN.md)

[Definition](../../notations/WBM-C/definition.md) · [Proof](../../proofs/paper/wbm-c/order.md) · [Research guide](../../research/wbm-c/README.md) · [Main.lean](Main.lean) · [Audit receipt](audit.json)

WBM-C has a separate build entry point. It imports the original [WBM](../WBM/README.md) kernels, through `Lexical`, without changing their files. All WBM-C declarations are in namespace `WBMC`. Use the Lean 4.33.1 standard library and Python from the repository root.

```console
python -B lean/WBM-C/check.py
python -B lean/WBM-C/check.py --verify-only
```

The first command compiles into a fresh temporary directory with one Lean worker, then compares the imported sources and the outputs of `#print axioms` with the receipt. It accepts `--lean PATH`. The second command checks the hashes and the stored results only. Use `--write-receipt` for a fresh build that updates the receipt after an intentional change. The 38 modules consist of 10 local and 28 shared modules. The 27 reports contain at most `propext`, `Classical.choice` and `Quot.sound`.

## Reading the statements

Each segment is a reversed WBM tape with an implicit root. A reversed list of these tapes is a stack. Thus `.data []` denotes zero, `.data [[]]` denotes 1, and `.top` is the external top. The initial root of each segment contributes the digit 1. The physical head of the stack is the final summand in reading order. `Edge b a` means a genuine step from `a` to `b`. Zero has no such edge. `Standard` includes the top. `Lt` is strict reachability on standard terms.

| Source | Principal statements |
| --- | --- |
| [Summands](Summands.lean) | `Ready` and `ready_internal` keep the first nonempty column, colour and nonempty parent lists within a segment. |
| [CantorRule](CantorRule.lean) | `FS` defines expansion. `whole_cut` copies the entire prefix with its control fields. `inner_cut` uses the original writer. `each_piece` and `exact_top` prove accessibility. |
| [CantorOrder](CantorOrder.lean) | `index_mono` gives physical prefixes, `generated` describes the domain, and `strict_well_order` gives well-foundedness, transitivity and trichotomy. |
| [CantorCounts](CantorCounts.lean) | `first_digit`, `compare_digits`, `display_injective` and `digit_wellFounded` justify comparison by counts. |
| [CantorNormal](CantorNormal.lean) | `many` realizes arbitrarily many copies of a smaller segment. `normal_iff` characterizes exactly the ordinary standard words as nonincreasing lists of standard single segments. |
| [CantorSum](CantorSum.lean) | `sum_standard` proves closure under normalized addition. `summand_in_wbm` reads each isolated segment as a standard WBM tape. |
| [CantorLex](CantorLex.lean) | `cantor_lex` gives the equivalence with `List.Lex Lower` on the segments in reading order. |
| [AtomOrder](AtomOrder.lean) | `atom_embedding` identifies comparisons of two single segments with comparisons of their tapes in deterministic WBM. |
| [CantorAdd](CantorAdd.lean) | Zero on both sides and associativity. For `add_associative` it suffices that the middle operand is normal. |

The [paper](../../proofs/paper/wbm-c/order.md) interprets the ordered lists as Cantor normal forms and determines the proof-theoretic ordinals. [Growth comparisons](../../research/wbm-c/README.md) are also on paper. Python and NER are separate implementations covered by [finite checks](../../tests/wbm-c/check.py).

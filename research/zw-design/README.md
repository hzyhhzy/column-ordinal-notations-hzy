# Designing ordinal notations for $Z_\omega$ · [中文版](README.zh-CN.md)

December 12–15, 2026 · GPT-6.3 Astra · [Scope and sources](sources.md) · [Version index](browse.md)

One line of work tried to shorten the rules while retaining order type $\mathrm{PTO}(Z_\omega)$. A second asked whether short expressions could land on recognizable ordinals and each new copy could pick up where the last one left off. Several paper arguments address the first goal. The second still has counterexamples and open problems.

| Question | Start here |
|---|---|
| How short can the rules be? | [11-line generator](07-related/free-return/children.py) · [Calibration by height](07-related/free-return/exact.zh-CN.md) · [The union in the Busy Beaver construction](07-related/bb-zw/FGH.zh-CN.md) |
| How do digit strings expand? | [ZW-h, 16 lines](03-compact/ZW-h/mini.py) · [ZW-r, 17 lines](03-compact/ZW-h/regular/mini.py) · [One string, two values](03-compact/ZW-h/S4.zh-CN.md) |
| What prompted each revision? | [Design history](history.md) · [Regularity criteria in Chinese](criteria.md) · [Worked cases](cases.md) |
| How do the two Π-U trials differ? | [Comparison of all three versions](05-pibms/PiU3/README.md) · [Π-U II NER](05-pibms/PiU2/PiU2.ne-rewritten.js) · [Π-U III NER](05-pibms/PiU3/PiU3.ne-rewritten.js) |
| Where did work on Fold-P4 stop? | [Fold-P4 and landmarks](06-fold/Fold-P4/README.md) · [NER script](06-fold/Fold-P4/Fold-P4.ne-rewritten.js) · [The long repetitions of 12 and 122222](06-fold/Fold-P4/repetition.md) |
| Which alternatives were set aside? | [GWC experiments](02-gwc/experiments/README.md) · [Rule drafts](08-drafts/README.md) |

## How the 11 lines define a tree

Start with height $H$ and an empty table. [`children(h, A)`](07-related/free-return/children.py) enumerates the possible returns and, for positive $h$, infinitely many growth children. A finite path is a string of child numbers. Compare at the first differing number, putting a proper extension before its prefix. Each node then follows all its descendants.

The [original example](07-related/free-return/README.zh-CN.md) fixes $H=4$. According to the [calibration argument](07-related/free-return/exact.zh-CN.md), at $H\ge3$ the nonempty paths have order type $\mathrm{PTO}(Z_{H-1})$. Including the root adds one. The first child of the empty root at height $H+1$ is the empty root at height $H$. The full trees therefore form nested initial segments. Their [union](07-related/bb-zw/FGH.zh-CN.md) has order type

$$
\sup_{H\ge3}\bigl(\mathrm{PTO}(Z_{H-1})+1\bigr)=\mathrm{PTO}(Z_\omega).
$$

The line count covers child enumeration alone. The order on paths, fundamental sequences, [numerical recursion](07-related/free-return/free.py) and Busy Beaver construction are separate steps.

## Reading the archive

The notation $Z_\omega$ denotes the union of the finite-order arithmetics $Z_m$ in the project. Check the version before interpreting a string. Its value and even its admissibility can change.

A paper argument relies on the assumptions stated in its manuscript. Formal results extend only to the theorems in the Lean sources. For example, [ZW-r in Lean](03-compact/ZW-h/regular/lean/README.zh-CN.md) addresses well-ordering of reachable words. The exact order types come from separate paper arguments. Finite checks concern only the tested inputs.

The archive includes weaker comparisons, uncalibrated trials and abandoned variants. The original manuscripts are in Chinese. Their recommendations reflect the time of writing. Consult the [history](history.md) and [cases](cases.md) for corrections and withdrawals.

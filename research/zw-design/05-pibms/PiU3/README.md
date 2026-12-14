# Return rules in Π-U II and Π-U III · [中文版](README.zh-CN.md)

[Series index](../README.md) · [Original version](../PiU/short.zh-CN.md) · [Rules and landmarks for II](../PiU2/short.zh-CN.md) · [NER for II](../PiU2/PiU2.ne-rewritten.js) · [NER for III](PiU3.ne-rewritten.js)

Supplement through 01:30 Shanghai time on December 15, 2026. Both scripts can be loaded together under distinct NER identifiers. Try `3[5]` to see different expansions at a shared landmark. Then try `2,3,4` to see how the meaning of a word changes.

| Input or position | Π-U II | Π-U III (composition) |
|---|---|---|
| `2[5]` | `1,2,3,4,5` | `1,2,3,4,5` |
| `3[5]` | `2,4,6,8,10` | `2,3,4,5,6` |
| $\varepsilon_0$ | `2` | `2` |
| $\varepsilon_1$ | `2,3,4` | `2,2,3` |
| $\varepsilon_\omega$ | `2,4` | `2,3` |
| $\varepsilon_{\omega^2}$ | `2,4,6` | `2,3,4` |
| $\varepsilon_{\omega^\omega}$ | `3` | `3` |

The first two rows give reproducible counts. The ordinal names follow the manuscript for II and the labels in the script for III. The following description of III is reconstructed from the surviving code.

## Why the original changed

Using the session's valuation, write $3[n]=\varepsilon_{\omega^{d_n}}$ for $n=2,3,4,5$.

| Version | $d_2$ | $d_3$ | $d_4$ | $d_5$ |
|---|---:|---:|---:|---:|
| Original Π-U | 2 | 9 | 41 | 152 |
| Π-U II | 1 | 2 | 3 | 4 |

The [original rule](../PiU/rule.py) passed the very wire being followed back to the receiver, which could reopen it. The session traced the exponents to a proposed polynomial of degree six. The [state calculation](../PiU/high_u.py) and [height formula and enumeration](../PiU/height_u.py) survive. The original row corresponds to `D(1)` through `D(4)`. The general formula lacks a complete proof in this snapshot.

[II](../PiU2/rule.py) passes only the remaining wires when following wire $r$, using `W[:r]+W[r+1:]`. The position of `2,4` changes from $\varepsilon_{\omega^2}$ to $\varepsilon_\omega$. In II, `3[n]` reads `2,4,…,2n`, raising the exponent of $\omega$ by one per digit. This rule still singles out the first option and inserts subsequent results at opposite ends according to strength.

## Composition in III

[The Python definition of III](rule.py) also drops the wire being followed. It combines the whole round of returns without partitioning the results by strength.

1. `calls(V,W)` scans wires in their original order. Each receiver gets the other wires with remapped addresses. The resulting records form a tuple.
2. `step(S,i)` examines the last item. If it is a sequence of records `x` whose final record has height 1, the rule appends the new tuple to `x[:-1]` and repeats that **entire sequence** $i$ times. At greater heights it retains the same prefix and appends successive growth records in turn.
3. An empty record tuple calls children 1 through $i$ of the prefix to its left. A bracket starts at child 0. An external positive index `[n]` means $i=n-1$ inside the rule. See `fs` for zero and the top.

The aim was to avoid a weaker last return leaving an extra low-order term at every step. In the lower range, some multiplicative coefficients still had the form $n+c$, with $c$ depending on the length of the parent. Earlier sample offsets such as $+5$ supply no uniform bound for III. See the [intermediate trials](../../08-drafts/README.md). The overall strength of the two versions and regularity at arbitrary depth remain unsettled.

## Scope of the checks

| Programs | Inputs, including repeats | Distinct labels, including the top | Indices |
|---|---:|---:|---|
| [II Python](../PiU2/check_ner.py) · [II NER](../PiU2/check_ner.cjs) | 2,404 | 457 | `[0]` through `[5]` |
| [III Python](check_ner.py) · [III NER](check_ner.cjs) | 2,404 | 454 | `[0]` through `[5]` |

For each version, Python and JavaScript reproduced the same digest. Checks also covered counts, zero-step addresses, descent and adjacent comparisons on the sample, and diagram coordinates. Both scripts round-tripped the large integers in `2[28][50]`. III caches repeatedly used prefixes. The landmark claims and logical strength require separate mathematical arguments.

# WBM · Wired Bashicu Matrices · [中文版](README.zh-CN.md)

[Definition](../../notations/WBM/definition.md) · [NER expander](../../notations/WBM/WBM.ne-rewritten.js) · [Python](../../notations/WBM/wbm.py) · [Lean](../../lean/WBM/README.md)

The standard count words of WBM, ordered lexicographically, have order type

$$
                   \boxed{\lim(\mathrm{WBM})=|Z_\omega|_{\rm WO}} .
$$

Here $Z_\omega$ is the union of full finite-order arithmetics. We take the supremum of the order types of primitive recursive linear orders proved well-ordered in the stated theory. The ordinary words **exclude** the external top $W$. Its fundamental sequence is $S_0=0$, $S_1=(1)$ and $S_n=(1,n)$ for $n\ge2$.

## First landmarks

| Count word or endpoint | Position | Proof |
| --- | --- | --- |
| `1,2` | $\omega$ | [Small terms](../../proofs/paper/wbm/matrix.md) |
| `1,2,2,2` | $\omega^3$ | [Independent blocks](../../proofs/paper/wbm/matrix.md) |
| `1,2,4` | $\varepsilon_0$, the limit of the PrSS part | [One-row copying](../../proofs/paper/wbm/matrix.md) |
| $1,2,4,\ldots,2^{h+1}$ for $h\ge1$ | Limit of $h$-row BMS | [Two-way coverage](../../proofs/paper/wbm/matrix.md) |
| `1,3` | $\lim(\mathrm{BMS})=\lvert Z_2\rvert_{\rm WO}$ | [Diagonal triangles](../../proofs/paper/wbm/matrix.md) |
| `1,4` | $\lvert Z_3\rvert_{\rm WO}$ | [Upper](../../proofs/paper/wbm/upper.md) · [Lower](../../proofs/paper/wbm/lower.md) |
| $1,K+2$ for $K\ge2$ | $\lvert Z_{K+1}\rvert_{\rm WO}$ | [Upper](../../proofs/paper/wbm/upper.md) · [Lower](../../proofs/paper/wbm/lower.md) |

Here and throughout the table a word denotes its position, the order type strictly below it. The $h$-row comparison uses whole-block BMS, and the identification of its limit uses [Adam P. Goucher's BMS theorem](https://github.com/apgoucher/z2_eq_bm4). The proof at $K\ge2$ works directly with finite-order arithmetic.

## How to explore

Load [the JavaScript file](../../notations/WBM/WBM.ne-rewritten.js) into the custom notation panel of [Notation Explorer rewritten](https://smilelee-lyx.github.io/ne-rewritten/). The four views are counts, lists, matrices and a mountain diagram. In the diagram the count sequence is above the columns. Parent edges are above the baseline. The two coloured arcs below it show the base and the source. The list gives the full tables of pairs. Start at `S4[3][1]`, also written `1,3,5,8`, for a small return. Try `S3[5]` for a diagonal matrix.

In a Python session in the directory containing [wbm.py](../../notations/WBM/wbm.py),

```python
from wbm import TOP, expand, counts, from_counts

assert counts(expand(TOP, 4)) == (1, 4)
a = from_counts((1, 3, 5, 8))
assert counts(expand(a, 2)) == (1, 3, 5, 7, 5, 9, 5)
assert expand(a, 0) == a[:-1]
assert expand(a, 2) == expand(a, 3)[:len(expand(a, 2))]
```

Every ordinary expansion deletes the last column and appends copies of a fixed width. At a successor it simply deletes. At a limit the first replacement digit is one less than the old last digit. The copy width and all kinds of returns are fixed before the first copy. At a fixed offset the digit is constant, a polynomial growing from the start, or the explicit exponential of a new lower triangle. See [counts, decoding and regularity](../../notations/WBM/regularity.md) for proofs and size bounds. The browser limits the amount of work and materialized data. The Python kernel has no browser limits.

## How the proofs fit together

1. [Ordinary matrices](../../proofs/paper/wbm/matrix.md) locates the BMS cuts and proves descent on arbitrary finite left-pointing parent tables.
2. [Upper bound](../../proofs/paper/wbm/upper.md) assigns values to marked positions and shows why restoring an earlier column with a new reversed link is safe. A fixed number of rows in the highest colour lets one unfold the final predicate finitely inside $Z_{K+1}$.
3. [Lower bound](../../proofs/paper/wbm/lower.md) simulates a proof of well-ordering against requests for a descending sequence. A single path transports both a comprehension mark and its argument. Every simulated action forces strict descent.
4. [Fixed-index growth](growth.md) and [linear overhead](uniform.md) compare SGH and FGH on the same notation. At $A=W$ and at each fixed $A=S_n$ for $n\ge4$, there is a constant $C_A$ such that $G_A(t)\le F_A(t)<G_A(C_A(t+1))$ for $t\ge2$.

The [Lean project](../../lean/WBM/README.md) proves well-ordering for the mathematical step function, generation, prefix monotonicity and the exact lexicographic comparison of counts. The proof-theoretic ordinals and the growth comparisons are proved on paper.

## Reproducible checks

From the repository root,

```console
python -B lean/WBM/check.py
python -B tests/wbm/check.py
python -B tests/wbm/fixtures.py | node tests/wbm/check.cjs
node tests/wbm/ner.cjs PATH_TO_NE_REWRITTEN
```

The [Python checks](../../tests/wbm/check.py) include direct path enumeration and an independent numerical BMS implementation. The [differential checks](../../tests/wbm/check.cjs) use [Python fixtures](../../tests/wbm/fixtures.py), with optional KaTeX rendering when `katex` is resolvable. The [NER check](../../tests/wbm/ner.cjs) loads five source files from [the pinned checkout](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62) with TypeScript installed there and verifies their Git blob hashes. The last command takes the path to that checkout. All tests use finite cases.

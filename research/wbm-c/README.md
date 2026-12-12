# WBM-C counts, copying and growth · [中文版](README.zh-CN.md)

[Definition](../../notations/WBM-C/definition.md) · [Chinese PDF](../../notations/WBM-C/definition.zh-CN.pdf) · [NER](../../notations/WBM-C/WBM-C.ne-rewritten.js) · [Python](../../notations/WBM-C/wbm_c.py) · [Normal forms and order type](../../proofs/paper/wbm-c/order.md) · [Lean](../../lean/WBM-C/README.md)

WBM-C writes ordinary ordinal addition directly in the columns. Every 1 begins an independent segment. Identical segments have identical fundamental sequences when exposed at the end of a word, whatever precedes them. All addresses are local. The default view shows every digit. A separate sum view collects multiplicities.

```python
from wbm_c import seed, expand, from_counts, counts, add

a = seed(3)
b = from_counts((1, 2, 4))
s = add(add(a, a), b)
assert counts(s) == (1, 3, 1, 3, 1, 2, 4)
assert expand(s, 4) == a + a + expand(b, 4)
assert add(s, a) == a + a + a
assert add(b, a) == a
```

Run this in `notations/WBM-C`. The function `add` computes ordinal addition. Python tuple `+` concatenates, so it computes that sum only when the resulting segments are already in order.

## 1. Changing the cut at the root

The parent lists, pairings, returns and internal copies use [WBM](../wbm/README.md). When a segment with at least two nonempty columns cuts at the root, WBM-C copies the entire segment minus its tip with all control data intact. Each high-colour position keeps its colour in every copy. Only an exposed two-column seed can open a triangle of lower colour.

The [normal form theorem](../../proofs/paper/wbm-c/order.md) places $S_n=(1,n)$ at $|Z_{n-1}|_{\rm WO}$ for $n\ge3$ and gives total order type $|Z_\omega|_{\rm WO}$. With $\lambda=\lim(\mathrm{BMS})$, the word `1,3,1,3,1,2,4` stands for $\lambda\cdot2+\varepsilon_0$. The final `1,2,4` expands to an ordinary one-row parent chain with no columns from other summands interspersed.

The two count conventions differ. Original WBM displays `S4[3]` as `1,3,5,9` and WBM-C displays it as `1,3,4,8`. Compare the actual segment data and pointers when identifying common columns.

## 2. Counts and decoding

The first nonempty column of each segment has count $d+1$. Later columns use just the ordinary weight $w(i,0)$. Process the final position locally by taking one copy and trimming to that position until it becomes a root. Including the step deleting this root, the number of local steps is exactly the count. This follows from the [first-digit calculation](../../proofs/paper/wbm-c/order.md).

Given a positive integer list $c$ of length $l\ge2$, require first digit 1. Start at $S_{c_1+1}$ and decide positions $i=1,\ldots,l-1$ in order.

1. Reject if the current digit is smaller than the target. Keep it if equal.
2. If larger, trim to this position, lower it locally to $c_i+1$, take $[l-i]$ and stop writing at total length $l$.

The first comparison always takes step 2. Thereafter the word is long enough since each copy contains at least one column. Every prefix can be reached by deletions, so acceptance implies standardness. Conversely, a path from a sufficiently large seed must remove everything to the right of a position before changing it. The column data just before its final decrement to the desired digit are unique. All available tails are nested prefixes, so it suffices to choose one filling the target length. If the actual choice was shorter, we can trim to it. If longer, it must expose the chosen prefix before returning to the target width. The procedure therefore misses no standard word. Lengths 0 and 1 are immediate.

`reduce_at_tip` skips a run of local rewrites. At cut row $r$ the cost of completely removing the last parent $p$ is $w(p,r)$. If the required decrement is at least that large, pop the parent directly. Otherwise take one local step and enter the corresponding suffix of a strictly earlier parent column. Each step lowers the live count by one until zero. Other control data at the first internal seam stay unchanged. If the target is already a lower seed, write it directly. The browser implementation uses big integers for the weights and imposes separate limits on materialized width and work.

## 3. Copy length and the first use of a level

An ordinary limit step appends exactly $nL$ columns. For whole copies $L$ is the length of the segment minus its old tip. For lowering a two-column seed $L=1$. Otherwise, with local tip $x$, pivot $p$ and $R$ returns,

$$
      L=x-p+R\le x+x^2+x\big(1+(d-1)x^2\big).
$$

[Section 3 of the WBM count argument](../../notations/WBM/regularity.md) applies within each segment. We have $\mathrm{len}(P_i)\le i$, $\#M_i\le di$ and $w(i,0)\le2^i$. Whole copies preserve all local indices.

A fixed offset in a whole copy is constant. For internal copies the ordinary weights are those of [Section 4 of the same argument](../../notations/WBM/regularity.md), so each is constant or a polynomial strictly increasing from the first copy. A triangle opened by a two-column seed displays the colour in its first nonempty column and then $2^j$ in column $j$. The colour correction is confined to the first copy. Every kind of return appears in the first copy too.

For $n\ge4$, neither $S_n[1]$ nor $S_n[2]$ can ever return at its own colour. The second triangle has two live rows but no earlier two-row source, and after a step at most one row remains at this colour. The third triangle suffices. Write $d=n-2$. Three consecutive steps of index 1 give

$$
 \begin{aligned}
  (1,n-1,4,8)&\longmapsto (1,n-1,4,7)\\
   &\longmapsto (1,n-1,4,6,4)\\
   &\longmapsto (1,n-1,4,6,3,5,7,\underbrace{4,\ldots,4}_{d-1}).
 \end{aligned}
$$

At the first step there is no tall enough source. The second returns from column 2. At the third only column 2 has enough live rows and it is no longer a direct source. The path $2\to3\to4$ fixes 1 and 2 at every level. The maximal tables from mark 2 fix 1 at every level and fix 2 at one chosen level in $1,\ldots,d-1$. They are pairwise incomparable by inclusion. The tables from mark 1 or from using no argument are contained in some such table. No other position can start at column 2. This gives exactly $d-1$ returns. This calculation locates the first use of a new level but does not determine the exact position of a comprehension theory.

## 4. SGH and FGH at the same endpoint

Use the [original growth conventions](../wbm/growth.md). The slow-growing hierarchy $G$ keeps the input fixed at limits and counts successor steps. The fast-growing hierarchy $F$ starts with $F_0(t)=t+1$, iterates $t+1$ times at successors and takes the current input at limits. Write $D_2(B)=G_B(2)$ and let $U$ be the external top of WBM-C. There is a constant $c_K$ for each fixed $S=S_{K+2}$ with $K\ge2$, and an absolute constant $c$. Use $m=c_K(n+1)$ in the first line and $m=c(n+1)$ in the second. Then for $n\ge2$,

$$
 \begin{aligned}
 G_S(n)&\le F_S(n)<D_2(S[m])\le G_S(m),\\
 G_U(n)&\le F_U(n)<D_2(U[m][m])\le G_U(m).
 \end{aligned}
$$

All fundamental sequences in these inequalities are those of WBM-C. Three points transfer the argument.

**Bounded paths.** On an ordinary word, repeatedly using $b\ge2$ must expose each specified prefix at index $i\le b$. The prefix cannot change while anything remains on its right. A step shortens the word by at most one, and descent is well-founded. This gives the coverage, step counts and reverse estimate of Section 2 of the original growth proof. In particular an index-2 limit step has net gain at least one column, so the total step count at index 2 is at most $2D_2(B)-\mathrm{len}(B)$.

**Extracting witnesses.** Run the commands of Sections 3 to 5 of the original growth proof on a sufficiently tall triangle. Positive indices are used only at $q\ge2$ and are at most 2. Trimming uses only 0. As in [Section 3 of the normal form proof](../../proofs/paper/wbm-c/order.md), the entire bounded path agrees step by step with the old one. The cost of generating numerals, the unit bound on increasing the greatest numeral, the padding $t\ge n+2f(n)+1$ and the initial allowances are unchanged. A totality proof of the indicated kind therefore gives the same bound on $D_2$.

**Certificates with a moving start.** We also need the extracted value to be the new $F$. [Sections 4 and 5 of the linear overhead proof](../wbm/uniform.md) provide well-ordering proofs for the original history trees from the same initial triangle or seed. Label each new segment by a node of the old history tree. Start with the root. Erase a label when its segment disappears, advance to the child with the same index for an internal step, and give each whole copy the same child of index 0. Each child's actual data match the intended segment. The labels decrease in the old Kleene–Brouwer order and their list stays nonincreasing. Each step strictly decreases this list lexicographically. The finite-list argument in [Section 3 of the normal form proof](../../proofs/paper/wbm-c/order.md) gives absence of infinite branches in the new history tree and hence well-ordering of its Kleene–Brouwer order.

The transformation on history codes is primitive recursive. The reasoning is a fixed second-order derivation taking the old well-ordering statement as a premise. Now use the finite recursive certificates in Section 3 of the linear overhead proof with the new step check. The additional proof height and formula depth are bounded by constants. The rows and allowances of Section 1 there still fit the linear budgets. Combining this with witness extraction and bounded paths proves both inequalities.

These are paper results for the indicated endpoints, allowing a linear change of input. No claim about every internal term is required.

## 5. Reproduction

```console
python -B lean/WBM-C/check.py
python -B tests/wbm-c/check.py
python -B tests/wbm-c/fixtures.py | node tests/wbm-c/check.cjs
node tests/wbm-c/ner.cjs PATH_TO_NE_REWRITTEN
```

Run from the repository root. The last command uses [the pinned NER checkout](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62) with TypeScript installed there. The cross-language test also renders formulas if KaTeX is resolvable. See [validation](../../VALIDATION.md) for the scope and counts.

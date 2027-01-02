# What makes an ordinal notation “denable”?

[中文](README.zh-CN.md) · [HTML edition](index.html)

With the help of AI, it has become remarkably easy to build an ordinal notation as strong as $\mathrm{PTO}(\mathrm{ZFC})$ or even $\mathrm{PTO}(\mathrm{I0})$. One way to get there is to enumerate proofs and encode their derivations.

The resulting systems often have intricate rules and little discernible pattern in their expansions. Even $\varepsilon_0$ or $\omega^\omega$ can be hard to locate. Once found, a single expression may be astronomically long. In CTN2, for example, $\omega^\omega$ takes 69,593,927 columns. A notation like this offers little insight into the ordinals themselves and makes a poor measuring stick for other systems. Such notations are called **undenable**, roughly meaning “impossible to analyze.”

Even ordinary finite Laver tables can yield very strong notations. The [order-type lower bound for LTY₁](https://github.com/hzyhhzy/laver-table-results/blob/main/lty-i3/README.zh-CN.md) exceeds $\mathrm{PTO}(\mathrm{ZFC}+\mathrm{I3})$. A small modification gives [Offset Laver Scan (OLS)](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/README.zh-CN.md), whose totality already requires strength beyond $\mathrm{ZFC}+\mathrm{I1}$. Both constructions are undenable. OLS starts with $1,2,5$. Its fourth value, if defined, exceeds $q(q(5))$, where $q(k)$ is the first order at which the first row of an ordinary Laver table has period $2^k$.  ·  [lty1.py](definitions/lty1.py) · [ols_scan.py](definitions/ols_scan.py) · [ols.py](definitions/ols.py)

Add three requirements to the design brief. Keep the rules simple, make the expansions follow recognizable patterns, and make it easy to translate to other notations. The frontier then lies around $\mathrm{PTO}(Z_3)$, with [iBLP](https://github.com/hzyhhzy/laver-table-results/tree/main/iblp/030) as an example. What happens beyond that point to make analysis so difficult?  ·  [iblp.py](definitions/iblp.py)

## 1 Ordinal notations with fundamental sequences

In programming terms, a notation can be a `class` representing ordinals by finite expressions and providing four operations.

| Operation | Purpose | Example |
|---|---|---|
| `kind(A)` | Classify zero, a successor or a limit | $\omega+1$ is a successor |
| `pred(A)` | Take the predecessor | $(\omega+1)-1=\omega$ |
| `expand(A,n)` | Return the $n$th term of a limit's fundamental sequence, written $A[n]$ | $(\omega^2)[3]=\omega\cdot3$ |
| `limit(n)` | Return the $n$th term of the sequence approaching the system's upper limit | For a system ending at $\omega^\omega$, one choice is $\omega^n$ |

Indices start at zero. The terms of a fundamental sequence increase strictly and have the original limit as their supremum. The sequence for the system as a whole works the same way, though its supremum need not have an ordinary expression. The symbol `Limit` denotes this upper endpoint.

The focus here is on properties visible at the design stage by comparing lists of examples. Proving well-foundedness is a separate question.

## 2 Standard forms and expansion rules

### 2.1 Uniqueness of standard forms

A **standard form** is any expression reachable from a term of the system's limit sequence by finitely many expansions or predecessor steps. Zero steps are allowed. An expression satisfying the syntax alone may still be unreachable.

Within a single notation, distinct standard forms must represent distinct ordinals.

Standard forms are the marks on a ruler. If two different marks stand for the same ordinal, the ruler can no longer serve its basic purpose.

Duplicates also complicate comparison within the system. With uniqueness, equality of ordinals reduces to equality of their standard forms. Otherwise a separate rule must decide when two different expressions have the same value.

### 2.2 Lexicographic order and prefix expansion

A common design uses finite sequences of columns. Compare two sequences at the first column where they differ. If one is a proper prefix of the other, the shorter sequence is smaller.

A natural expansion rule goes with this order. Delete the final column to get $A[0]$. Append some columns to obtain $A[1]$, append more to get $A[2]$, and so on. Then $A[n]$ is always a prefix of $A[n+1]$. Repeatedly take index zero or a predecessor to trim $A[n+1]$ back to $A[n]$.

For example, let `1` mean “add one” and `2` mean “add $\omega$.” A fundamental sequence for $\omega^2$ is the empty string, `2`, `22`, `222`, and so on. Expanding the final column of `222` at index zero gives `22`. Index three gives `22111`, strictly between them.  ·  [toy.py](definitions/toy.py)

This explains how prefixes help with uniqueness. They ensure that a later term in a fundamental sequence can descend to an earlier one. Suppose further that among all standard forms, the lexicographically larger of any two can descend to the smaller, and that every step strictly decreases the ordinal. Distinct standard forms must then denote distinct ordinals.

Uniqueness is essential. Lexicographic order and prefixes are two convenient design choices. Other comparison and expansion rules can work too. [TBMS](definitions/tbms.py) and [BTBMS](definitions/btbms.py) sometimes rewrite the last column without increasing the number of columns. Later terms of a fundamental sequence can still descend to earlier ones. Together with the comparison rules, this gives uniqueness.

## 3 What does “denable” mean?

The Chinese slang term **扽西(Denxi)** means intuitive analysis. A notation that lends itself to Denxi is **“denable”**. This quality is called **denability**. Patterns in a denable notation are easier to recognize, and correspondences with other systems tend to be easier to find. An **undenable** notation behaves erratically and resists analysis.

A common way to do Denxi is to read a table in both directions. Given the first few expressions and their values, can the next values be predicted? Given a sequence of ordinals, can the next standard forms be inferred from the first few? When the same pattern holds from a much higher starting point, a short table can explain a large interval of ordinals.

Here $\mathrm{PTO}(T)$ denotes the proof-theoretic ordinal of a theory $T$. The same string of digits can denote different ordinals in different systems.

The examples fall roughly into four groups by ease of analysis.

- **Impossible to analyze.** A single [LTY](https://github.com/hzyhhzy/laver-table-results/tree/main/lty-i3) expansion may involve enormous numbers. [CTN2](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/CTN/definition.zh-CN.md) needs 69,593,927 columns just to write $\omega^\omega$. [DQDN](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/dqdn/README.zh-CN.md) encodes proof-theoretic constructions reaching $\mathrm{PTO}(Z_\omega)$ in program graphs. Even familiar ordinals require an analysis of the graph generator.  ·  [ctn2.py](definitions/ctn2.py) · [dqdn.py](definitions/dqdn.py)
- **Extremely hard to analyze.** [Free Return](definitions/free_return.py), the [WBM](definitions/wbm.py) family and several other systems at $\mathrm{PTO}(Z_\omega)$ have conspicuous markers for the finite orders of arithmetic. Deeper expansions often reveal abrupt jumps. In [WBM-C](definitions/wbm_c.py), $\lim(\mathrm{BMS})$ is easy to spot, yet $\lim(\mathrm{BMS})^2$ is hard to locate.
- **Barely tractable.** [PPS](definitions/pps.py) hangs extra lower-order terms on every level like ornaments on a Christmas tree. [SRD](definitions/srd.py) advances by three BMS rows per step. In [iBLP](https://github.com/hzyhhzy/laver-table-results/tree/main/iblp/030), phenomena such as cubic and exponential growth first appear at relatively large ordinals.
- **Easy to analyze.** Traditional notations such as [PrSS](definitions/prss.py), [LPrSS](definitions/lprss.py), [BMS](definitions/bms.py), [the Y sequence](definitions/y.py) and BTBMS predominate here. A few neighboring expressions often reveal an ordinal operation that continues to work much higher up.

Strength increases to the right. Notations nearer the top are easier to analyze.

![Strength and denability of ordinal notations. PrSS, LPrSS and BMS occupy the highest tier. LTY and CTN2 occupy the lowest.](assets/strength.svg)

On the horizontal axis, $\mathrm{KP}_\omega+\omega_1$ means $\mathrm{KP}_\omega$ with the additional axiom that an uncountable ordinal exists.

## 4 What makes a notation undenable?

### 4.1 Overly complicated definitions

Pattern recognition gets harder when every expansion branches into many unrelated cases or when an expression uses many symbols with different jobs. Packing complexity into an integer has much the same effect. A tree with eight kinds of nodes could fit into a single number, but each expansion would still have to decode the tree, work on it and encode it again.

Code length gives a rough measure. A core rule that takes more than fifty lines of ordinary Python after removing display code, caching and input checks is usually on the complicated side.

**[BMS](definitions/bms.py) (Bashicu Matrix System) is a model of simplicity.** Store each cell as the index of its parent column and the entire expansion rule fits into a dozen or so lines of Python.

```python
def limit(n): return [[], [0] * n]


def expand(A, n):
    if not A or not A[-1]:
        return A[:-1]
    for _ in range(n):
        last = A[-1]
        root = last[-1]
        tail = A[root + 1:]
        head = last[:-1] + A[root][len(last) - 1:]
        copies = [[p + len(tail) if p >= root else p for p in col]
                  for col in tail]
        A = A[:-1] + [head] + copies
    return A[:-1]
```

`limit(n)` gives term $n$ of the limit sequence. The empty list `[]` denotes zero. Columns are numbered from zero. Each parent address in a column represents one row. If the final column is empty, delete it to take the predecessor. Otherwise its last address identifies the root of the copy. Each round removes that address, fills the gap from the corresponding part of the root column, then copies the columns after the root and shifts addresses pointing to the root or farther right. Finally, discard the temporary last column.

### 4.2 Abrupt changes at large indices

Sometimes the first many terms of a fundamental sequence follow the same pattern, with a new structure appearing only at a much larger index. The change may be visible in the expressions or only in the ordinals they represent.

**The appended block changes after many repetitions.**

In [WCSω](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/WCS-omega/definition.zh-CN.md), take `[3][2][2]` from the top. Call the resulting four-column expression `1,2,2,2` $A$. During expansion the prefix `1,2,2` stays fixed. The table shows only the suffix. A superscript on a block counts repetitions.  ·  [wcs_omega.py](definitions/wcs_omega.py)

| $n$ | Suffix of $A[n]$ | New columns |
|---|---|---|
| 0 | Empty | — |
| 1 | $1$ | `1` |
| 2 | $1,(1,2)$ | `1,2` |
| 3 | $1,(1,2)^2$ | `1,2` |
| $\vdots$ | $\vdots$ | $\vdots$ |
| 15 | $1,(1,2)^{14}$ | `1,2` |
| 16 | $1,(1,2)^{15}$ | `1,2` |
| **17** | $1,(1,2)^{15},1$ | **`1`** |
| 18 | $1,(1,2)^{15},1,1$ | `1` |
| 19 | $1,(1,2)^{15},1,1,1$ | `1` |

From `[2]` through `[16]` every step adds `1,2`. From `[17]` onward every step adds just `1`. No further `2` ever appears.

The [return rule](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/WCS-omega/wcs.py) determines the transition. Each round writes a `1` and, if any unused return remains, a `2`. This four-column expression has exactly 15 returns. Adding a few more copies of `2` to the starting expression rapidly pushes the transition farther away.

| Starting expression | Copies of `1,2` | First index adding only `1` |
|---|---:|---:|
| `1,2,2,2` | 15 | `[17]` |
| `1,2,2,2,2` | 36 | `[38]` |
| `1,2,2,2,2,2` | 70 | `[72]` |
| `1` followed by ten copies of `2` | 540 | `[542]` |
| `1` followed by twenty copies of `2` | 4,180 | `[4182]` |

The last expression takes just 21 columns. Even a table of four thousand terms would give no hint that eventually only ones will follow.

**The expressions grow uniformly while their values jump.**

Each term in the expansion of `1,3,4` in [GWC-P](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/02-gwc/GWC-P/前九项.zh-CN.md) simply extends `1,3,3,4,5,6,…` by one entry. Write the value of term $n$ as $\varepsilon_{\lim(\mathrm{BMS})+\omega^{\omega^{a_n}}}$. Only $a_n$ varies.  ·  [gwc_p.py](definitions/gwc_p.py)

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|
| $a_n$ | $1$ | $\omega$ | $\omega^2$ | $\omega^3$ | $\omega^4$ | $\omega^\omega$ | $\omega^{\omega^2}$ |

The first five values suggest $\omega^5$ at index 8. The actual value, $\omega^\omega$, is the limit of the entire pattern extrapolated from those five terms. The rule makes no special case for 8. It takes until then for the fourth layer to reach the sixth for the first time. **A uniform rule for all indices can still introduce a structure very late.**

### 4.3 The cost of a single expansion

In [LTY₁ (Laver Table Yarn)](https://arxiv.org/abs/2501.06733), each point has coordinates $(i,m)$. A map defined by Laver tables moves the point to the next row without changing its value. This suggests a very simple choice of fundamental sequence. To take term $n$, move down $n+1$ rows, then subtract one from the index in the destination row.

Even $\omega=(1,0)$ poses a computational problem.

| Destination row | 2 | 3 | 4 | 5 |
|---|---|---|---|---|
| Index of $\omega$ in that row | $1$ | $2$ | $4$ | $q(5)-1$ |
| Finite ordinal after subtracting one | $0$ | $1$ | $3$ | $q(5)-2$ |

Here $q(5)$ is the least $k$ for which the first row of the ordinary Laver table of size $2^k$ has period 32. On the scale of [least-witness lower bounds](https://github.com/hzyhhzy/laver-table-results/blob/main/two-huge/README.zh-CN.md), it exceeds even the $\mathrm{PTO}(\mathrm{ZFC}+\text{2-huge})$ level. Every entry in the last row of the table above is finite, yet writing out the fourth is already infeasible.

One can keep the symbolic expression `q(5)−2` and subtract one again to get `q(5)−3`. The trouble comes when comparing two expressions obtained by different routes. Without a direct comparison rule, the enormous values may still have to be computed. This difficulty arises from the choice of fundamental sequences. The order and the row maps of LTY₁ leave that choice open.

For analysis by tables, a useful ceiling on the time and output length of a single expansion is exponential growth in the written length of the input and the index $n$ itself. A short expression that gains a few dozen columns at `[5]` can still be examined column by column. If `[3]` already requires numbers on the scale of $q(5)$, making a table becomes impractical.

### 4.4 Familiar ordinals and elementary operations are hard to find

The largest well-ordered initial segment of [CTN2 (now CTN)](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/CTN/definition.zh-CN.md) has order type $\omega_1^{\mathrm{CK}}$. Every computable ordinal has a place in it. A few ordinals far below $\varepsilon_0$ illustrate the difficulty of using this scale.

| Ordinal | Columns in the uncompressed CTN2 standard form |
|---|---:|
| $\omega$ | 2 |
| $\omega^2$ | 32 |
| $\omega^3$ | 56 |
| $\omega^\omega$ | 69,593,927 |
| $(\omega^\omega)^2=\omega^{\omega\cdot2}$ | 362,643,173,582,723 |

Going from [$\omega^\omega$](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/CTN/omega-omega.zh-CN.md) to its square multiplies the length by more than five million. More importantly, **every CTN2 standard form denoting $\omega^{\omega\cdot2}$ or more has at least 357,982,768,493,230 columns**. All these expressions share a long prefix. Choosing a higher starting point does nothing to avoid those hundreds of trillions of columns. CTN2 is of little help for analyzing ordinals beyond $\omega^\omega$ by listing expressions and comparing fundamental sequences.

Sometimes large landmarks are easy to find, but addition, multiplication and exponentiation between them are hard to recognize. Both the [Y sequence](https://github.com/hypcos/notation-explorer/blob/master/1-Y.js) and [WBM-C](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/WBM-C/definition.zh-CN.md) write $\lim(\mathrm{BMS})$ as `1,3`. In WBM-C, [$(1,4)=\mathrm{PTO}(Z_3)$](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/README.zh-CN.md). The expressions $(1,4)[5]$ and $(1,4)[9]$ below are terms 5 and 9 of its fundamental sequence.

| Ordinal or operation | Y sequence | WBM-C |
|---|---|---|
| $\lim(\mathrm{BMS})$ | `1,3` | `1,3` |
| $\lim(\mathrm{BMS})^2$ | `1,3,2,5` | $\bigl[(1,4)[5],\, (1,4)[9]\bigr)$ |
| $\lim(\mathrm{BMS})^3$ | `1,3,2,5,2,5` | $\bigl((1,4)[5],\, (1,4)[9]\bigr)$ |
| Addition | Separate summands with `1` | Split at `1` and take the ordinal sum |
| Right multiplication by $\omega$ | Append `2` to a single segment | Append `2` to a single segment |
| Right multiplication by $\lim(\mathrm{BMS})$ | Append `2,5` to the powers above | No uniform rule known |

In the Y sequence, `1` starts a new summand. For example, `1,3,1,3` adds two copies of $\lim(\mathrm{BMS})$. Append `2` to `1,3` instead. The fundamental sequence of `1,3,2` gives one copy of `1,3`, then two, then three, and so on. Its limit is $\lim(\mathrm{BMS})\cdot\omega$.

Now consider the square and cube. In the Y sequence the expansion of `1,3` begins `1`, `1,2`, `1,2,4`, `1,2,4,8`, … . Append `2,5` to `1,3` and the expansion becomes

```text
1,3,2
1,3,2,4
1,3,2,4,8
1,3,2,4,8,16
…
```

Replace the initial `1` in each original term by a whole copy of `1,3` and omit the first term. This gives the new sequence. Each corresponding ordinal has been multiplied on the left by $\lim(\mathrm{BMS})$. Taking the limit gives the square. Repeating the operation gives the cube.

In WBM-C, `1,3,2,5` is not even a standard form. The proof-theoretic ordinals of the finite orders of arithmetic are easy to locate, yet only bounds are known for the square and cube of $\lim(\mathrm{BMS})$. [Term 5](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/fifth-square.zh-CN.md), $(1,4)[5]$, is `1,3,4,8,16,32` and is at most the square. On the other side, [TBMS accommodates all finite powers of $\lim(\mathrm{BMS})$](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/tbms-band.zh-CN.md), and [term 9](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/fixed-relation.zh-CN.md) already satisfies

$$
(1,4)[9]>\lim(\mathrm{RPD})>\lim(\mathrm{SRD})>\lim(\mathrm{TBMS}).
$$

[Python definition of RPD](definitions/rpd.py)

### 4.5 Christmas trees

A familiar structure can be recognizable at every level while extra terms hang from each branch or the levels consistently fall out of step. The nickname for this is a “Christmas tree.”

**Extra lower-order terms at every level.** In [PPS](https://wiki.googology.top/index.php/PPS), $\varepsilon_0$ is `0,1,0,2,0,3`. Expanding by the original rule and using the [PPS correspondence table](https://wiki.googology.top/index.php/PPS%E5%88%86%E6%9E%90Part1) gives the following fundamental sequence.

| $n$ | PPS expression for $\varepsilon_0[n]$ | Ordinal |
|---|---|---|
| 0 | `0,1,0,2,0` | $\omega^{\omega\cdot2}+1$ |
| 1 | `0,1,0,2,0,0,2,0` | $\omega^{\omega^{\omega+1}}+1$ |
| 2 | `0,1,0,2,0,0,2,0,0,2,0` | $\omega^{\omega^{\omega^{\omega+1}+1}}+1$ |
| 3 | `0,1,0,2,0,0,2,0,0,2,0,0,2,0` | $\omega^{\omega^{\omega^{\omega^{\omega+1}+1}+1}}+1$ |

A usual fundamental sequence for $\varepsilon_0$ simply builds a taller and taller tower of powers of $\omega$. The PPS expressions look equally regular. Each step appends just `0,2,0`. Translating them into towers reveals an extra $+1$ inside the exponent at every new level, in addition to the outermost $+1$. Taking the predecessor of every term leaves the inner decorations in place.

**A mismatch in step sizes.** In [SRD (SRPD with an implicit root)](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/SRPD/definition.zh-CN.md), `1,2,4,2` is exactly $\lim(\mathrm{BMS})$. Write $S_h$ for the $h$-row BMS matrix with a column of zeros followed by a column of ones. Start both sequences at $S_2$ and compare them side by side.

| $n$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| BMS, one new row per step | $S_2$ | $S_3$ | $S_4$ | $S_5$ | $S_6$ |
| `1,2,4,2` in SRD | $S_2$ | $S_5$ | $S_8$ | $S_{11}$ | $S_{14}$ |

Every step in SRD adds three BMS rows. The two sequences have the same limit, but term $n$ in SRD corresponds to $S_{3n+2}$, skipping two intervening levels each time.

### 4.6 How strength is distributed along a fundamental sequence

There is no single useful measure of distance between ordinals here. One test of even spacing is to ask whether repeating the same operation reveals one more layer of the same mathematical structure.

The limit of one-row BMS is $\varepsilon_0$. Starting at two rows, the [finite-row correspondence](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/PROOF.md) follows a simple pattern.

| Rows allowed | Limit of the fragment |
|---|---|
| 2 | $\mathrm{PTO}(\Pi^1_1\text{-}\mathrm{CA}_0)$ |
| 3 | $\mathrm{PTO}(\Pi^1_2\text{-}\mathrm{CA}_0)$ |
| 4 | $\mathrm{PTO}(\Pi^1_3\text{-}\mathrm{CA}_0)$ |
| $n+1$ | $\mathrm{PTO}(\Pi^1_n\text{-}\mathrm{CA}_0)$，$n\ge1$ |

Each additional row increments the subscript of the comprehension axiom by one. Taking the supremum over all finite row counts gives exactly [$\mathrm{PTO}(Z_2)$](https://github.com/apgoucher/z2_eq_bm4).

**The limit sequence of [ZW-r](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/03-compact/ZW-h/regular/README.zh-CN.md) provides a counterexample.**  ·  [zw_r.py](definitions/zw_r.py)

| Expression | Ordinal |
|---|---|
| `1` | $1$ |
| `1,2` | $\omega$ |
| `1,2,3` | $\omega^\omega$ |
| `1,2,3,4` | $\omega^{\omega^\omega}$ |
| `1,2,3,4,5` | $\mathrm{PTO}(Z_2)$ |
| `1,2,3,4,5,6` | $\mathrm{PTO}(Z_3)$ |
| `1,2,3,4,5,6,7` | $\mathrm{PTO}(Z_4)$ |
| $\cdots$ | $\cdots$ |

Each of the first four terms adds a level to a power tower. However many finite levels are added, the result stays below $\varepsilon_0$. The fifth term actually passes every fixed finite row count in BMS and reaches $\mathrm{PTO}(Z_2)$. Each further term adds one order of arithmetic, approaching $\mathrm{PTO}(Z_\omega)$. Both stretches look perfectly regular on their own. The jump sits between terms four and five.

**A neat first few levels can hide abrupt changes.** One can deliberately arrange the first two indices of a limit sequence into a regular grid. [GWC](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/02-gwc/GWC/README.zh-CN.md) achieves this correspondence.  ·  [gwc.py](definitions/gwc.py)

$$
\bigl|\mathrm{Limit}[d+2][r+2]\bigr|
=\mathrm{PTO}(\Pi^d_r\text{-}\mathrm{CA}_0),\qquad d,r\ge1.
$$

Read across a row and the subscript of the comprehension axiom increases by one. Read down a column and the superscript increases by one. Even if a deeper sequence changed abruptly at index ten thousand, every cell in this grid could remain exactly as it is. Aligning prominent landmarks can hide irregularities between them without resolving any of them.

[Free Return](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/07-related/bb-zw/FGH.zh-CN.md) reaches $\mathrm{PTO}(Z_\omega)$, yet even at the smallest limit ordinal, $\omega$, it is hard to predict the next term. With the fundamental sequences in the original notes, starting at $n=1$,

$$
\omega[1]=1,\quad \omega[2]=2,\quad \omega[3]=4,\quad
\omega[4]=13,\quad \omega[5]=162.
$$

Each step counts all the nodes of one more subtree. The first five subtrees have $1,1,2,9,149$ nodes respectively. The tidy correspondence with orders of arithmetic at the top gives little hint that even enumerating the natural numbers would look like this.

**Another way to look for hidden jumps.** Above the Bachmann–Howard ordinal (BO), a useful test is whether the slow-growing hierarchy (SGH) catches up with the fast-growing hierarchy (FGH) at the same endpoint. This is called *catching*. Here the input to the SGH may be multiplied by a constant and shifted by another constant.

An SGH computation uses the same index $n$ at every limit and counts how many times a successor is replaced by its predecessor. At a successor, the FGH iterates the preceding function. The next iteration can therefore start with an input far larger than $n$. If deeper jumps require progressively larger indices, the FGH may cross thresholds that the SGH keeps missing. When the SGH fails to catch up at a high endpoint, it is worth looking for structures that appear only at large indices deep inside the fundamental sequences.

### 4.7 Forcing an axiom system into an ordinal notation

As the introduction suggests, for almost any familiar axiom system, enumerating proofs makes it easy to construct a notation reaching its proof-theoretic ordinal. Such direct constructions almost inevitably suffer from several of the problems above.

Consider [DQDN](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/dqdn/README.zh-CN.md). Its limit is at least $\mathrm{PTO}(Z_\omega)$. The first term `Limit[1]` is already $\varepsilon_0$, and `Limit[2]` is at least $\lim(\mathrm{BMS})$. Where, on the way from $\varepsilon_0$ to $\lim(\mathrm{BMS})$, are the familiar landmarks?

In the [DQDN table](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/dqdn/small-ordinals.zh-CN.md), the first three positive-index terms of `Limit[2]` are $\varepsilon_0+\omega$, $\varepsilon_0+\omega\cdot2$, and $\varepsilon_0+\omega\cdot3$. At index 53 the value is still only $\varepsilon_0+\omega^{34}+\omega^{17}$. One step later it has jumped to $\varepsilon_0+\omega^{\omega+27}$.

Take another familiar landmark, $\Gamma_0$. A substantial derivation shows that `Limit[2][884]` exceeds it. Which standard form **equals** $\Gamma_0$? The same detailed study still leaves that question unanswered.

## 5 Conclusion

Future designs should give these questions as much attention as strength itself. A particularly valuable notation would go well beyond $\mathrm{PTO}(Z_2)$ or even $\mathrm{PTO}(Z_3)$ while remaining as easy to analyze and as useful a measuring stick as BMS.

Beyond $\mathrm{PTO}(Z_2)$, the structure of the ordinals might itself be too complex to meet every criterion for denability at once. Perhaps the farther a notation goes beyond $\mathrm{PTO}(Z_2)$, the more erratic its behavior must become, however cleverly its rules are designed.

**How to design a denable notation beyond $\mathrm{PTO}(Z_3)$, and whether one exists at all, are central questions for future work in googology.**

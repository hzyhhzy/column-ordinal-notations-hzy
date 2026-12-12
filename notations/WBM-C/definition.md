# WBM-C definition · [中文版](definition.zh-CN.md)

[Chinese PDF](definition.zh-CN.pdf) · [NER expander](WBM-C.ne-rewritten.js) · [Python](wbm_c.py) · [Well-order and strength](../../proofs/paper/wbm-c/order.md) · [Lean](../../lean/WBM-C/README.md)

## 1. Addition by concatenation

WBM-C stands for Wired Bashicu Matrices with Cantor sums. Every **1** in a count word starts an independent summand, called a segment. Number the columns in each segment from zero. Write $A[n]$ for the term of index $n$ in the fundamental sequence of $A$, starting at $n=0$. Only the last segment changes.

### A segment behaves the same way in every sum

Let $\lambda=\lim(\mathrm{BMS})$, the limit of the Bashicu Matrix System. The three segments below stand for $\lambda$, $\lambda$ and $\varepsilon_0$ in that order. The default view gives the entire count word. Switch to **分段和** (sum of segments) to collect consecutive equal summands.

```text
1,3,1,3,1,2,4
(1,3)·2 + (1,2,4)
```

At index 4 the last segment changes from `1,2,4` to `1,2,3,4,5,6`. The first two stay intact, giving `1,3,1,3,1,2,3,4,5,6`.

### Examples to enter directly

| Count word | Ordinal | Term of index 4 |
| --- | --- | --- |
| `1,2` | $\omega$ | `1,1,1,1,1` |
| `1,2,4` | $\varepsilon_0$ | `1,2,3,4,5,6` |
| `1,3` | $\lambda$ | `1,2,4,8,16` |
| `1,3,1,3` | $\lambda\cdot2$ | `1,3,1,2,4,8,16` |
| `1,3,2` | $\lambda\cdot\omega$ | `1,3,1,3,1,3,1,3,1,3` |
| `1,3,4` | $\lambda\cdot\varepsilon_0$ | `1,3,3,4,5,6` |
| `1,4` | $\mathrm{PTO}(Z_3)$ | `1,3,4,8,16` |

Every standard single segment denotes a power of $\omega$. The standard words are exactly the nonincreasing lists of standard segments, with repetitions allowed. For ordinary addition, remove from the end of the left word all segments strictly smaller than the first segment on the right, then concatenate. For example, $\omega+\lambda=\lambda$, so `1,2,1,3` is outside the standard domain.

PTO means proof-theoretic ordinal. For $n\ge3$, `1,n` stands for $\mathrm{PTO}(Z_{n-1})$. The standard words have order type $\mathrm{PTO}(Z_\omega)$. These values explain the examples. The algorithm uses only the finite rules below.

## 2. Segments, columns and seeds

The empty word is zero. Each segment starts with an empty root at local column 0. The root can be the entire segment. Each nonempty column $x$ has six fields. All nonempty columns in a segment have the same colour, which counts levels independently of the number of matrix rows.

| Field | Meaning |
| --- | --- |
| $d$ | Positive integer. A position has levels $1,\ldots,d$. |
| $P_x$ | Nonempty list of parents from bottom to top, all in $0,\ldots,x-1$. |
| $q_x$ | Number of live rows, $0\le q_x\le\mathrm{len}(P_x)$. |
| $b_x$ | Base. This determines the inherited positions. |
| $a_x$ | Source. The pointers satisfy $0\le b_x\le a_x<x$. |
| $M_x$ | Finite table. A triple $(k,u,v)$ pairs $u$ with $v$ at level $k$. |

At the root both lists are empty and the other fields are zero. Put $V_0=\varnothing$ and $V_x=V_{b_x}\cup\{x\}$. Thus $V_x$ contains the positions visited by following bases from $x$ until just before the root. A table pairs $u\in V_{a_x}$ with $v\in V_x$.

A nonempty column $x$ with $a_x=b_x$ is a **mark**. Its table is the identity on $V_{b_x}$ at every level. It need not be stored. Write $u\to v$ for a pair present at every level from 1 to $d$.

### Start at the external top

The term of index $n$ at `TOP` is the seed $S_n$. The word $S_0$ is empty, and $S_1$ consists of a single root. For $n\ge2$, $S_n$ has one column after the root, with

$$
 d=n-1,\qquad P_1=(0),\qquad q_1=1,\qquad b_1=a_1=0.
$$

This gives the count word `1,n`. The standard domain consists of all seeds and all words reached from them by finitely many expansions. The external top is above this domain.

### Exposing a seed

For $n\ge3$, $S_n[m]$ consists of a root and $m$ columns of colour $n-2$. Column $j$ has $j$ parents all equal to $j-1$, with $q_j=j$ and $b_j=a_j=j-1$. This is a triangle. In contrast, $S_2[m]$ consists of $m+1$ roots.

For example, the four parent lists of $S_4[3]$ are `[] [0] [1,1] [2,2,2]`. Its count word is `1,3,4,8`.

## 3. The return list

Fix the last segment and write $x$ for its last column. Omit the subscript on the fields of $x$. The list is empty if $d<2$ or $q<2$. Otherwise find links in the segment **before the rewrite**. A link records a source $t$, a table $M$ and a mark number $p$.

### Raw links and links from marks

For every nonempty column $y$, each $i\in V_y$ supplies a raw link from $a_i$ to $y$ with table $M_i$. This includes all raw links inherited from the base. Raw links ending at $x$ enter the selection below with mark number 0.

Consider any nonempty path $t\to\cdots\to x$ of raw links. To transport a position along it at a fixed level, follow a pair at that level in the table of each link. The intermediate positions may vary.

If the path can transport a marked position $p$ back to $p$ at level $k$, form the following links from $t$ to $x$ with mark number $p$.

- For $k=1$ use $M_p$.
- For $k>1$ also transport some $u$ to $v$ at level $k-1$ on **the same path**. Each possible pair gives the table $M_p\cup\{(k-1,u,v)\}$. With no such pair the path supplies no link at this level.

Use the same table for both levels at every step. Only raw links may occur in this path search.

For example, on the path $2\to3\to4$ in Section 5, level 2 carries the mark 2 back to itself and level 1 also carries position 2 back to itself. The table $M_2$ fixes 1 at both levels. The new table additionally fixes 2 at level 1.

### Selection, carried positions and order

1. Keep only links with $q_t\ge q$. The bound does not apply at intermediate columns. For equal $(t,M)$ retain the least mark number.
2. At each $t$ discard links with positive mark number whose table is properly contained in another table there. Retain raw links.
3. A link from a mark carries $z=p$. For a raw link take in turn each $z\in V_x$ with no preimage in its table at some level. If none qualify, take just $x$.
4. Sort the resulting triples $(t,M,z)$ in ascending lexicographic order. Compare tables as lists of triples sorted in numerical lexicographic order. A proper prefix comes first.

Use this one list for every copy. The index determines how many copies to make. All the different returns already occur in the first copy.

## 4. Fundamental sequences

Zero stays zero. For any other ordinary word delete the last column and retain all earlier columns unchanged. Stop if the index $n$ is zero or the deleted column is a root. Use local indices and data from the old final segment throughout.

### Cutting at the root

When $P=(0)$, let $B$ be the old final segment minus its last column. If $B$ is just a root and $d>1$, append the $n$ columns of the triangle of Section 2, lowering the colour to $d-1$. In all other cases append $n$ complete copies of $B$, including the root, the live row counts and all links. There are now $n+1$ copies of $B$.

### Copying within a segment

When $P\ne(0)$, put $r=\mathrm{len}(P)-1$ and $p=P[r]$. Number matrix rows from 0. The cut row is $r$ and the pivot is $p$. If the list in Section 3 has $R$ entries, each copy has width $L=x-p+R$. For $j=1,\ldots,n$ write a matrix block followed by the return list.

Put $f_j(i)=i$ for $j=0$ or $i<p$. Otherwise put

$$
 f_j(i)=x+(j-1)L+(i-p).
$$

Apply $f_j$ elementwise to lists. Slices include the left endpoint and exclude the right, and $\Vert$ denotes concatenation. For $i=p,\ldots,x-1$ write matrix column $y=f_j(i)$ with the following parent list $P'$.

- At $i=p$ take $P'=f_{j-1}(P[0:r])\ \Vert\ P_p[r:]$.
- At $i>p$ take $P'=f_j(P_i)$.

Keep colour $d$. Set $q_y=\min(\mathrm{len}(P'),\max(0,q-1))$. At $y=x$ keep the original $b,a,M$. Make every other matrix column a mark whose base and source are the previous matrix column written in this expansion. Continue across copies, skipping returns.

### Writing a return column

For each $(t,M,z)$ on the list, let $y$ be the next free column. Keep colour $d$ and put

$$
 P_y=P_t,\qquad q_y=q_t,\qquad b_y=t,\qquad a_y=x.
$$

Reverse every pair in $M$ and add $z\to y$ at all levels to obtain $M_y$. Every copy refers to the first replacement at $x$. A nonempty return list requires $q\ge2$, so this replacement still has a parent.

## 5. A return by hand

Start at `S4[3]` with counts `1,3,4,8` and colour 2. The last column has three rows, more than any earlier source. One `[1]` step gives `1,3,4,7`.

| Column | Parents | $q$ | Base and source | Count |
| --- | --- | --- | --- | --- |
| 0 | empty | 0 | root | 1 |
| 1 | $(0)$ | 1 | $b=a=0$ | 3 |
| 2 | $(1,1)$ | 2 | $b=a=1$ | 4 |
| 3 | $(2,2)$ | 2 | $b=a=2$ | 7 |

There is a raw link from 2 to 3. It fixes 1 and 2 at both levels. Its table contains every table obtained from a mark here. Only position 3 lacks a preimage, so the list has one entry, from 2 carrying 3.

Now $x=3$, $r=1$, $p=2$ and the width is $3-2+1=2$. For `[2]` remove the last column and write two copies. In the table, a fixed position has its identity pair at both levels.

| New column | Parents | $q$ | Control data | Count |
| --- | --- | --- | --- | --- |
| 3 | $(2,1)$ | 1 | keep the original mark | 6 |
| 4 | $(1,1)$ | 2 | $b=2,a=3$, fix 1 and 2, add $3\to4$ | 4 |
| 5 | $(3,1)$ | 1 | new mark, $b=a=3$ | 8 |
| 6 | $(1,1)$ | 2 | $b=2,a=3$, fix 1 and 2, add $3\to6$ | 4 |

Thus `S4[3][1][2]` gives `1,3,4,6,4,8,4`. With `[1]` the result stops at column 4 and reads `1,3,4,6,4`. The first five columns agree.

```text
[0]   1,3,4
[1]   1,3,4   6,4
[2]   1,3,4   6,4   8,4
```

### The next step needs a link from a mark

In the shorter result, the direct source 3 of column 4 has only one live row left. But the path $2\to3\to4$ fixes mark 2 at level 2 and position 2 at level 1. This allows another return from column 2. Its table fixes 1 at both levels and 2 only at level 1.

## 6. Counts, comparison and input

Write 1 at a root. Set $w(i,r)=1$ when $r\ge\mathrm{len}(P_i)$. Else compute downwards from the top of the parent list using

$$
 w(i,r)=w(i,r+1)+w(P_i[r],r).
$$

Write $d+1$ at the first nonempty column of each segment and $w(i,0)$ at the others. When exposed as the last column, the first nonempty column can lower the colour. The other columns share the colour already set by this first column.

### Why different colours give the same tail

Column $i$ in a triangle has ordinary weight $2^i$. For $n\ge3$ and $m\ge1$ the count word of $S_n[m]$ begins with 1 and $n-1$ and continues with $2^2,\ldots,2^m$. For example, the last three columns in `1,6,4,8` all have colour 5.

The levels become visible after very few steps. Take `[1]` three times from $S_n[3]$ for $n\ge4$. The result is `1,n-1,4,6,3,5,7` followed by $n-3$ copies of 4. Each trailing 4 comes from a different level of the pairing described at the end of Section 5.

```text
S4[3][1][1][1]   1,3,4,6,3,5,7,4
S5[3][1][1][1]   1,4,4,6,3,5,7,4,4
S6[3][1][1][1]   1,5,4,6,3,5,7,4,4,4
```

### Comparison and expansion

Compare standard count words lexicographically from the left. A smaller first difference or a proper prefix gives the smaller word. The empty word is least and the external top is greatest. For nonzero ordinary words, index 0 deletes the last column and the term of index $n$ is a prefix of the term of index $n+1$. At a nonempty last column every positive index lowers its digit by exactly one at that position.

### Trying it in NER

Import `WBM-C.ne-rewritten.js` as a custom notation in [Notation Explorer rewritten](https://smilelee-lyx.github.io/ne-rewritten/). The default is **计数序列** (counts). The alternative views are **分段和** (sum), **列表** (list), **矩阵** (matrix) and **山脉图** (mountain). All three fundamental-sequence modes use the same rule.

In the list, `[]` is a root and `[P]` is an ordinary matrix column. In higher colours a mark reads `[d:P;q;b]` and a return reads `[d:P;q;b,a;M]`. The pair `u→v` covers all levels and `u→v@1.2` covers only levels 1 and 2.

Enter `TOP`, `S4[3][1][2]`, a count word or an ordered sum. The mountain shows the counts above the columns. Diagonals point to matrix parents, teal arcs to bases and orange arcs to sources. Hover for the column data.

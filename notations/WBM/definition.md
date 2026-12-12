# Wired Bashicu Matrices (WBM) · [中文版](definition.zh-CN.md)

[Overview](../../research/wbm/README.md) · [Python](wbm.py) · [NER](WBM.ne-rewritten.js) · [Comparison and regularity](regularity.md)

A Bashicu matrix column can be described by its parents, from the bottom row up. WBM adds a finite table of pairs of positions that may travel together. Determine the shape of **one** copy from the last column, then write as many copies as requested. The first positive approximant already uses every kind of return that this expansion can produce.

## 1. Columns and seeds

Number the columns from zero. Column 0 is empty. Every other column is empty or has the following fields.

| Field | Meaning at column $x$ |
| --- | --- |
| $d$ | A positive integer, called the colour. Each position supports levels $1,\ldots,d$ |
| $P$ | A nonempty list of earlier column indices, starting at row 0 |
| $q$ | Number of available rows, between 0 and the length of $P$ inclusive |
| $b,a$ | Base and source with $0\le b\le a<x$. Each positive pointer selects a column of this colour |
| $M$ | A table of pairs. It can be omitted if $b=a$ |

An empty column has $d=q=b=a=0$, an empty parent list and an empty table. Put $V_0=\varnothing$. At a nonempty column $x$, let $V_x=V_{b_x}\cup\{x\}$. These positions form the chain from $x$ to just before 0 along the base pointers.

A triple $(k,u,v)$ in $M_x$ takes position $u\in V_{a_x}$ to $v\in V_x$ at level $k$. If $a_x=b_x$, call this nonempty column a **mark**. Its table is the identity on $V_{b_x}$ at every level. Write $u\to v$ for a pair on all levels and specify the level for a single pair.

The $n$th fundamental term of the external top is $S_n$. Take $S_0$ to be the empty word and $S_1$ to be column 0 alone. For $n\ge2$, append to column 0 a single column with

$$
 d=n-1,\qquad P=(0),\qquad q=1,\qquad b=a=0.
$$

The standard words are these seeds and their descendants under finitely many fundamental-sequence steps. The external top sits above all of them. In the count view $S_n$ reads `1,n` for $n\ge2$.

## 2. Finding the return columns

Let $x$ be the last column. Drop its subscripts when convenient. If $d<2$ or $q<2$, there are no returns. Otherwise obtain links from earlier columns $t$ to $x$ as follows. Retain only links with $q_t\ge q$. Do **not** impose this test on intermediate vertices of a path.

**Raw links.** Each $i\in V_x$ supplies a link $a_i\to x$ with table $M_i$. Thus the column inherits all raw links of its base and adds one of its own. Use this rule at every earlier column as well.

**Links from marks.** Take a nonempty path $t\to\cdots\to x$ of raw links. Suppose its tables take a marked position $p$ at level $k$ back to the same $p$.

* For $k=1$ add a link from $t$ to $x$ with the table $M_p$.
* For $k>1$ also take a position $u$ at level $k-1$ to some position $v$ along the **same path**. Add the table $M_p\cup\{(k-1,u,v)\}$ for that link. Use a separate table for each such pair.

The two transports use the same table at each step and may choose different pairs in it. Only raw links are used to find paths. Since $p$ belongs to both $V_t$ and $V_x$, the base chains before $p$ coincide.

**Building the directory.** Record each link as $(t,M,p)$, using $p=0$ for a raw link. For equal $(t,M)$ keep the smallest $p$. At each $t$ discard any derived table properly contained in another available table. Attach a carried position $z$ as follows.

* For $p>0$ take $z=p$.
* For $p=0$ take each position $z\in V_x$ that lacks a preimage under $M$ at some level. If there is no such position, use $z=x$.

Sort the resulting $(t,M,z)$ in increasing order by $t$, then $M$, then $z$. Within a table, sort the triples lexicographically. Compare the sorted lists lexicographically with proper prefixes first. The [lower bound](../../proofs/paper/wbm/lower.md) shows why retaining only these choices suffices.

## 3. The fundamental sequence

The empty word stays empty. At any ordinary nonempty word, index 0 deletes the last column. An empty last column is deleted at every index. In all other cases remove the last column and write $n$ copies, indexed by $j=1,\ldots,n$. Each copy contains a matrix block and the entire directory of returns.

Let $r=\operatorname{len}(P)-1$ and $p=P[r]$ be the cut row and pivot. Let $P_i^d$ be the parent list of column $i$ if its colour is $d$, and the empty list otherwise. If there are $R$ returns, the width of each copy is $L=x-p+R$. Use the address map

$$
 f_j(i)=
 \begin{cases}
 i & j=0\text{ or }i<p,\\
 x+(j-1)L+(i-p)&j>0,\ i\ge p .
 \end{cases}
$$

On a list, apply $f_j$ entry by entry.

**Matrix block.** For $i=p,\ldots,x-1$ in turn, write column $y=f_j(i)$. First compute its new parent list. Slices are half open and $\Vert$ denotes concatenation.

$$
 P'=
 \begin{cases}
 f_{j-1}(P[0:r])\ \Vert\ P_p^d[r:] & i=p,\\
 f_j(P_i^d)&i>p .
 \end{cases}
$$

1. If $P'$ is nonempty, use $d_y=d$, $P_y=P'$ and $q_y=\min(\operatorname{len}(P'),\max(0,q-1))$. At $y=x$ keep the old $b,a,M$. At every other position write a mark whose base and source both point to the latest column already written under this clause in the present expansion, or 0 if none. Continue the search across copies, skipping returns and columns written under clause 2.
2. If $P'$ is empty, start or continue a triangle of the next lower colour at this offset. When $d=1$ write an empty column. For $d>1$, set $t=0$ in the first copy and $t=f_{j-1}(i)$ thereafter. Write colour $d-1$, a list of $j$ copies of $t$, $q_y=j$ and $b_y=a_y=t$.

**Returns.** For each $(t,M,z)$ in directory order, write at the next address $y$ the column

$$
 d_y=d,\quad P_y=P_t,\quad q_y=q_t,\quad
 b_y=t,\quad a_y=x,\quad
 M_y=M^{-1}\cup\{(k,z,y):1\le k\le d\}.
$$

The inverse switches the two positions in each triple. All returns point to the rewritten column at the original address $x$, including returns in later copies. A nonempty directory requires $q\ge2$. The first seam therefore retains at least one parent and the old base chain. All the positions in these tables exist.

This completes the definition. Only finite data from the input word are consulted. No new kind of branch opens at a later copy index.

## 4. Examples and input

Import [WBM.ne-rewritten.js](WBM.ne-rewritten.js) as a custom notation in [Notation Explorer rewritten](https://smilelee-lyx.github.io/ne-rewritten/). Enter counts, lists, an expression such as `S4[3][1]` or `TOP`. In the list view `[]` is an empty column. In colour 1 only the parent list affects the expansion, so write `[P]`. Higher colours use `[d:P;q;b]` or `[d:P;q;b,a;M]`. A pair such as `4→6@1.2` applies at levels 1 and 2. Omitting the suffix selects all levels. The [count sequence](regularity.md) determines the omitted fields.

```text
S3[5]          1,2,4,8,16,32
S4[3]          1,3,5,9
S4[3][1]       1,3,5,8
S4[3][1][1]    1,3,5,7,5
S4[3][1][2]    1,3,5,7,5,9,5
S4[3][1][3]    1,3,5,7,5,9,5,11,5
```

The list for `1,3,5,8` is

```text
[][2:0;1;0][2:1,1;2;1][2:2,2;2;2]
```

Here $x=3$, $p=2$, $r=1$ and $q=2$. The raw link $2\to3$ meets the row requirement. Its table is the identity on positions 1 and 2 at both levels. It covers all derived tables. Only position 3 needs carrying. Each copy has one matrix column and one return. Index 2 gives

```text
[][2:0;1;0][2:1,1;2;1][2:2,1;1;2][2:1,1;2;2,3;1→1,2→2,3→4][2:3,1;1;3][2:1,1;2;2,3;1→1,2→2,3→6]
```

Now look at column 4 of `1,3,5,7,5`. The direct source 3 has only one available row. The sources inherited from the base 2 are too low as well. But the path $2\to3\to4$ takes mark 2 back to 2 at level 2 and simultaneously takes 2 to 2 at level 1. This gives a return from column 2 with $1\to1$ at both levels and $2\to2$ at level 1. Direct links alone would miss it.

## 5. Finding paths without listing them

The [Python function `links`](wbm.py) works backwards. Fix $k$. At column $i$ keep tuples $(p,v,f,g)$ saying that $f,g$ travel to $p,v$ on the part of the path already traversed. Start with $(p,v,p,v)$. At level 1 use 0 for the dummy second position.

* If neither $f$ nor $g$ is $i$, send the same tuple to $b_i$.
* Look up the preimages $e,u$ of $f,g$ at their respective levels in the current table. Send $(p,v,e,u)$ to $a_i$. Add a derived table only on this kind of step and only if $e=p$.

Following an inherited raw link amounts to zero or more base steps and one crossing of a table. Conversely the base steps before a crossing simply select its raw link. The recurrence therefore computes precisely the nonempty paths required above. Process columns in reverse order and retain a tuple only once at each column.

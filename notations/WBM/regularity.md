# Counts, comparison and the shape of every copy · [中文版](regularity.zh-CN.md)

[Overview](../../research/wbm/README.md) · [Definition](definition.md) · [Ordinary matrices](../../proofs/paper/wbm/matrix.md) · [Growth rates](../../research/wbm/growth.md)

The finite arguments below do not require well-foundedness. All indices start at 0. Work on standard words. Write $i$ for a column, $l$ for a matrix row and $d$ for a colour. When reading colour $d$, treat other colours as empty parent lists.

## 1. One number per column

Compute from left to right

$$
 F_l^d(i)=1+\sum_{\substack{j\ge l\\j<\operatorname{len}(P_i^d)}} F_j^d(P_i^d[j]).
$$

An empty suffix has weight 1. The digit of an empty column is 1. The digit of a nonempty column is

$$
                         c_i=d_i-1+F_0^{d_i}(i).
$$

The $F$ in this section denotes an integer weight.

**Countdown at one address.** Expand at a positive index and trim back to the old last address. For a nonempty last column, let $d$ be its colour, $r$ the cut row and $p$ the pivot. The last contribution to its weight is

$$
                  F_r^d(p)=1+\sum_{j\ge r} F_j^d(P_p^d[j]),
$$

where the sum ranges over existing entries. At the first seam that contribution is replaced by just the sum. The digit drops by one. If the new list is empty, the old column had a single parent whose list in this colour was empty. Its digit was $d+1$. It becomes empty or gets colour $d-1$ with a single parent 0. In both cases the digit is $d$. The step after reaching an empty column deletes it. Thus a digit counts all steps needed to clear this address locally, including deletion.

**Prefixes.** On ordinary nonempty words $A[0]$ deletes the last column, and $A[n]$ is a literal prefix of $A[n+1]$. A step truncates or decreases the first changed digit by one, so the count word strictly decreases in ordinary lexicographic order. The top enumerates the seeds. They satisfy $S_{n+1}[1]=S_n$ for $n\ge2$, $S_2[0]=S_1$ and $S_1[0]=0$.

**Reachability.** Of any two descendants of a common ancestor, one reaches the other in finitely many steps. Induct on the sum of the two path lengths. An empty path is immediate. Otherwise take the two first children $U,V$ with $U$ a prefix of $V$, exchanging the paths as needed. If the second endpoint still has prefix $U$, delete back to $U$ and follow the remainder of the first path. If that prefix was lost, the second path passed through $U$ before losing it, since a step only rewrites the last column or deletes one. Apply induction at $U$.

Every two seeds have a common ordinary ancestor. Together with strict decrease the argument proves all three assertions.

* Equal count words of standard expressions imply equality of every field.
* The smaller count word is exactly the one reachable by a nonempty descending path.
* An empty last column gives a successor. Otherwise the fundamental terms are strictly increasing and cofinal below their parent, since reaching a strict descendant takes a first step.

By [well-foundedness](../../proofs/paper/wbm/upper.md), the rank of a nonzero word is $\sup_n(|A[n]|+1)$. It equals the rank of the expansion tree rooted there. The Lean project proves [the order theorem](../../lean/WBM/Exact.lean) and [the lexicographic characterization](../../lean/WBM/Lexical.lean).

## 2. Recovering a word from its digits

For a positive digit string of length $w\ge2$ the first digit must be 1. Begin with $S_{c_1+1}$. Process $i=1,\ldots,w-1$ in order.

1. Reject if the current digit is below the target. Keep it if equal.
2. If it is larger, trim through this address, then reduce locally to $c_i+1$. Take index $w-i$ and trim to total width $w$. This leaves digit $c_i$ at position $i$.

Each copy writes at least one column, so step 2 can fill that width. Every reachable target can be reached from the chosen seed. Changing column 1 requires first cutting back to two columns. Coming from a higher seed necessarily passes through the appropriate two-column prefix. At any later address, a last change setting that digit must likewise start with the suffix to its right already removed. The possible tails immediately following that change form a chain of prefixes. A shorter tail can be reached from the chosen one by trimming. A path through a longer one must pass through the chosen prefix on its way to the target width. This proves correctness inductively, including rejection of impossible inputs. Widths 0 and 1 are immediate.

Many local rewrites can be skipped. If the remaining decrement is at least $F_r^d(p)$, pop the last entry and subtract this weight. Otherwise perform one local rewrite and examine the new suffix. Each partial descent goes to a strictly earlier parent, so each visited list need be scanned at most once in this colour. Decrease $q$ by the total number of steps down to 0, keeping $b,a,M$. Once the target is at most $d$, use the last column of the seed for that target, with an empty column for digit 1. This is the [`reduce_at_tip` and `from_counts` algorithm](wbm.py).

## 3. Size bounds

If the last address $x$ is nonempty, the exact output width is

$$
             \operatorname{len}(A[n])=x+n(x-p+R).
$$

**Copy width.** At most $x$ raw links each supply at most $x$ carried positions. For fixed $t$, a derived table is the identity on a prefix of the base chain, with at most one additional triple. All these prefixes are nested. Fix the optional triple or its absence. Smaller tables of this shape are discarded by inclusion, so at most $1+(d-1)x^2$ derived tables remain at this $t$. Therefore

$$
               x-p+R\le x+x^2+x\big(1+(d-1)x^2\big).
$$

This is a worst-case estimate. In colour 1, $R=0$. Changing the requested index from 5 to 10 doubles the number of new columns with no change of directory.

**Column size.** At column $i$,

$$
 \operatorname{len}(P_i)\le i,\qquad
 \#M_i\le d_i i,\qquad
 1\le F_l^d(i)\le 2^{\max(i-l,0)}.
$$

For the first two inequalities use induction. The length of the seam is the maximum of $r$ and the length at the pivot in this colour. Body lists retain their length. A fresh lower triangle has $j$ entries in copy $j\le i$. Marks use only old positions. A return inverts one old table or a prefix with one extra pair, then adds $d$ pairs. For the third inequality induct on $i$, using for $l<i$ the identity

$$
                1+\sum_{j=l}^{i-1}2^{i-1-j}=2^{i-l}.
$$

A nonempty column thus has digit at most $d_i-1+2^i$, attained in a triangle. The number of new columns is linear in the current index. Parent counts, table sizes and digit bit lengths are bounded as above. Even measuring the input and index in bits, one explicitly materialized step takes at most singly exponential output length. Iterating expansion at new tips is a separate question.

## 4. Dependence on the copy number

For a fixed parent, align the $n$ new copies in $n$ rows. At any one fixed offset the digit in copy $j$ is of one of three forms.

* A constant.
* A polynomial strictly increasing from the first copy, with nonnegative coefficients in the basis $\binom{j}{l}$.
* In a fresh lower triangle, $d-2+2^j$ for parent colour $d>1$.

In particular a fixed offset cannot repeat one digit for many copies and only then change behaviour.

**Nested parents.** In the projection to colour $d$, every row-$r$ parent is a strict ancestor at all lower rows. This holds on the seeds. Lower triangles point to the same column on each row. A return reuses an old parent list. In ordinary copying, view one block at a time as inserted before a virtual tip. At a lower row the seam follows the old tip's chain back to the preceding block's first column, then follows that column's ancestors. At the cut row and above it uses the pivot's old parents. Body chains interior to a block are copied. Upon leaving it they either go directly to the prefix or pass through the seam, retaining the old ancestors in the prefix. Thus an upper parent remains reachable at every lower row. The shifted virtual tip retains this property for the next insertion. Extra return slots do not interrupt chains, since the ordinary block does not point to newly inserted return slots.

**Polynomial recurrence.** Use $X_l(j)=F_l^d(f_j(p))$ for the weight at the start of a block. Copy 0 is the old block. For $p<i<x$ expand the weight of the body column from row $l$ until reaching the block start or a position in the old prefix. This gives an affine expression with nonnegative integer coefficients independent of $j$,

$$
                 F_l^d(f_j(i))=a+\sum_{k\ge l} a_k X_k(j).
$$

This holds even at $j=0$, as every copy uses the same shifted body. The coefficient of $X_l$ is 1 if the row-$l$ chain reaches the block start and 0 otherwise. A contribution that rises to a higher row cannot return to $l$. Hence there is at most one path contributing to that coefficient. The start itself uses $X_l$ and a column in the prefix or an empty projected column uses a constant.

At the seam, suffixes from $l\ge r$ are constant. For $l<r$, the term from row $l$ reaches the preceding block start along that row, by nesting. The other terms involve only higher rows, and the weight always contains the constant 1. Thus

$$
 X_l(j)=X_l(j-1)+c_l+\sum_{k>l}b_{lk}X_k(j-1),
 \qquad c_l\ge1,\quad b_{lk}\ge0.
$$

Only finitely many rows occur. Sum from higher to lower rows using $\sum_{t=0}^{j-1}\binom{t}{l}=\binom{j}{l+1}$. Every lower seam weight grows strictly from the start. A body digit either depends on one of those growing weights and also grows strictly, or is constant. The fresh-triangle formula comes from the sharp bound in section 3. Returns use the same original $P_t$ in every copy and have constant digits.

The colour at an offset, its status as matrix column or return, its source and all choices of return table are settled by the first copy. The old address retains its wires, later seams inherit from the preceding ordinary column, and fresh lower triangles add one row per copy. This describes a **single** fundamental sequence. Subsequent expansions of its children can create further ancestor relations. See the [growth comparison](../../research/wbm/growth.md) for a result across successive steps.

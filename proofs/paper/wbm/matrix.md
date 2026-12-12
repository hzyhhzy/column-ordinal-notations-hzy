# Locating BMS and proving termination for arbitrary finite parent tables · [中文版](matrix.zh-CN.md)

[Overview](../../../research/wbm/README.md) · [Definition](../../../notations/WBM/definition.md) · [Upper bound](upper.md) · [Lean matrix theorem](../../../lean/WBM/Passive.lean)

Use the whole-block fundamental sequences of the ordinary Bashicu Matrix System. In the seed $B_h=(0^h)(1^h)$ each parenthesis is a column. Row numbering in the parent table starts at 0. Let $\alpha_n$ denote the order type of the standard BMS segment with at most $n$ rows, so $\alpha_n=|B_{n+1}|$. This agrees with the indexing in the [MathOverflow question](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z).

The first two sections locate ordinary BMS in WBM. The last section handles the arbitrary finite parent tables that can occur after projecting a higher word.

## 1. Triangles

Let $T_{d,m}$ consist of column 0 followed by columns $1\le i\le m$ of colour $d$, with $i$ parents all equal to $i-1$, $q_i=i$ and $b_i=a_i=i-1$. The rule gives

$$
 \begin{aligned}
 S_{d+2}[m]&=T_{d,m} &&(d\ge1),\\
 c(T_{d,m})&=(1,d-1+2,d-1+2^2,\ldots,d-1+2^m).
 \end{aligned}
$$

Write $T_m=T_{1,m}$. Its numerical matrix is

$$
                  (0)(1)(2,1)(3,2,1)\cdots(m,m-1,\ldots,1).
$$

All descendants have at most one positive colour, and have no returns. Empty positions always yield empty columns. Dropping the inactive control fields leaves ordinary BMS copying in parent coordinates.

### Parent lists and numerical matrices

For each row take the first smaller entry on the search path. At row 0 search left from the preceding column. On higher rows ascend the parent chain of the preceding row. On a rectangular seed or the triangle every positive cell has value one above its immediate parent on its row, and zero cells have no parent. Copying preserves this invariant with exactly the parents in [section 3 of the definition](../../../notations/WBM/definition.md).

In detail, use [Rachel Hunter's Lemma 2.5](https://arxiv.org/html/2307.04606v3#S2). For a body column the ancestors in the same copy and those before the block are preserved, with no new immediate parent between copies. At the seam on rows below the cut the relevant internal ancestors in the preceding copy are those of the old tip in its old block. So their parent addresses translate by the preceding shift. On the cut row the seam has the old pivot's value. A candidate on that row after the pivot in the preceding block cannot have smaller value, since it would then have prevented the pivot from being the old tip's parent. Thus the seam inherits the old pivot's parent on this row. Higher searches follow its chain and give the same conclusion. Both ends of an internal edge shift in value together on low rows and are unchanged on high rows. The low seam uses the old tip's value with the shift for the copy containing its parent. This preserves the unit difference and makes a cell's value its chain length. The [numerical cross-check](../../../tests/wbm/check.py) implements both descriptions independently.

Only these seeds and their descendants use this numerical interpretation. An arbitrary projected parent table may not reconstruct an ordinary numerical matrix.

## 2. Exact finite-row locations

A target covers a source if the source aligns with a suffix of the target and each source list, after translating parent indices by the offset of the suffix, is a prefix of the corresponding target list. Every table covers the empty source.

**Cover lemma.** Every step from a nonempty source has a nonempty finite simulation in the target that preserves coverage.

* To delete the tip, delete it on both sides.
* Before copying, trim away surplus parents at the target tip. Each time use the first copy and trim back to its seam. Only the last parent is replaced. Earlier rows stay put. By the [countdown lemma](../../../notations/WBM/regularity.md) the process terminates, and each step removes at most one parent, so it reaches exactly the required height.
* The cut rows and pivots now align. Use the same index. The widths agree. The initial part of each seam uses the previous shift, and the rest reads both pivot lists from the same row onwards. Body lists translate in parallel. The prefix invariant holds for each copy.

Induction on tree ranks bounds the source rank by the target rank, even when the two tables have no common standard ancestor.

For $n\ge1$, $T_{n+1}[j]$ appends to $T_n$ exactly $j$ columns with $n$ parents each pointing one column to the left. The word $B_{n+1}[m]$ is one empty column followed by $m$ such full columns. Consequently

$$
 \operatorname{rk}(B_{n+1}[j])
 \le \operatorname{rk}(T_{n+1}[j])
 \le \operatorname{rk}(B_{n+1}[n+j]).
$$

For the left inequality align the empty column with the last column of $T_n$. For the right one align from column 0. Take suprema of ranks plus one over $j$ to obtain

$$
 \boxed{|(1,2,4,\ldots,2^{n+1})|=|T_{n+1}|=\alpha_n},
 \qquad
 \boxed{|(1,3)|=\sup_n\alpha_n=\lim(\mathrm{BMS})}.
$$

This gives equality of order types without assuming identical descendant sets. [Adam P. Goucher's theorem](https://github.com/apgoucher/z2_eq_bm4) gives $\lim(\mathrm{BMS})=|Z_2|_{\rm WO}$. With the [finite-row theorem via open forests](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/FORESTS.md) we have $|T_{n+2}|=|\Pi^1_n\text{-}\mathrm{CA}_0|_{\rm WO}$ for $n\ge1$. The upper and lower bounds at higher colours are independent of these two external equalities. [Section 6 of the upper bound](upper.md) reconciles the conventions for provable order types.

### The smallest terms

The counts of $T_2[j]$ are $1,2,\ldots,j+2$. Below $T_2$ every nonempty parent list has one entry. The digit is the ordinary row-0 number plus one. The pivot is the first strictly smaller entry to the left, and the segment from that entry to just before the tip is repeated verbatim. This is PrSS copying. In particular $|1,2,4|=\varepsilon_0$.

To see the last equality directly, subtract 1 from all digits. This gives forest depths starting at 0, rising by at most one per column. Cut at each 0. Value the forest by adding its tree values from left to right as ordinals. A tree consists of a root at depth 0 with its child forest shifted one level up. Give it value $\omega$ to the power of that forest's value, using 0 for an empty forest. A final tree without children contributes 1 and is deleted. If the last leaf has depth 1, the child forest has successor value. Removing the leaf and repeating the remaining tree $j+1$ times gives a cofinal family. At greater depth all copying occurs within the child forest, and exponentiation to base $\omega$ is continuous. Induction on height shows strict decrease and cofinality, so this valuation gives the tree rank. The $T_2[j]$ realize arbitrarily high finite towers of $\omega$.

For another check let $U_s$ consist of digit 1 followed by $s$ digits 2. All nonempty columns point to the first column. Then $U_0$ is one empty column of rank 1. The word $U_{s+1}[j]$ consists of $j+1$ copies of $U_s$ with no references between copies. Independent concatenation adds ranks, since the right part runs to exhaustion before the left part can change. Induct on the right tree rank to justify the addition. Thus

$$
                  |U_{s+1}|=|U_s|\cdot\omega,\qquad |U_s|=\omega^s .
$$

So `1,2,1,2,1,2` gives $\omega\cdot3$ and `1,2,2,2` gives $\omega^3$. Their first copies already exhibit the difference.

## 3. Termination for arbitrary finite left-parent tables

Allow any finite parent table whose edges point to earlier columns, without assumptions on nesting or generation. The argument below works in $Z_3$ uniformly for every finite row bound. It uses the idea of [Hunter's stability proof](https://arxiv.org/html/2307.04606v3) in a formulation based on reflection of finite diagrams.

### 3.1 Labels and relations

Take the order types of well-orders coded by reals, with one last symbol $\Omega$. Here a real is a set of natural numbers. Compare codes by initial-segment isomorphisms, identifying isomorphic codes. The proper initial segments of a coded well-order are enumerated by its points. Two well-orders can be compared by taking the union of their partial initial-segment isomorphisms, which agree on their common domain. Every nonempty definable class of labels has a least element. Start at any coded member and use comprehension to inspect its predecessors, treating the class consisting only of $\Omega$ separately.

Fix a finite row bound $h$. Define $R_r(a,b)$ recursively in the right endpoint $b$, then in $r<h$. Require $a<b$. For any finite increasing tuple $X$ below $b$, require an increasing tuple $Y$ of the same length below $a$ such that

1. If $X_i<a$, then $Y_i=X_i$.
2. All positive facts $R_s(X_i,X_j)$ are preserved for $s<h$.
3. If $s<r$, then $R_s(X_i,b)$ implies $R_s(Y_i,a)$.

The definition consults only earlier right endpoints or smaller row indices at the current endpoint. Each row is transitive by composing two reflections. Correct tables on initial segments agree by the first possible disagreement. Take their union, extend it by the defining clause at the next pair and use the least missing pair argument. Labels, finite tuples, row numbers and inputs to these relations can all be coded by reals. Partial tables are sets of reals. Quantifying over correct partial tables and collecting their union uses full comprehension of $Z_3$. All clauses are invariant under change of well-order code.

### 3.2 A pair satisfying every row

Start with a name for $\Omega$. Given finitely many named constants and a finite positive diagram in order, equality and the $R_s$, give names to each coordinate of its lexicographically least solution whenever there is a solution. Choose the least possible extendible coordinate at each position of the finite tuple. A name is a finite syntax tree and has a natural number code. This process chooses least order types without choosing a sequence of representative reals.

There must be an unnamed label. Otherwise the least names for the countable order types, ordered by their denotations, would present a countable well-order containing every countable order type as a proper initial segment. Its own order type would then occur as a proper initial segment of itself. To see this inside the theory, the finite evaluation of a name is a finite list of label codes with a check of leastness at each node. Comprehension gives the order of the least names. For a fixed coded order its points map to the least names of the successive proper initial segments, again by comprehension. No simultaneous choice of real codes is needed.

Let $a$ be the first unnamed label and $b$ the least named label above it. Every constant below $a$ has a name. Take a finite increasing tuple $X$ below $b$ and record the positive facts internally and at $b$. Fix its entries below $a$. The naming construction gives a named solution still below $b$. As $[a,b)$ has no named points, this tuple is entirely below $a$. At this point the right boundary in the diagram is still $b$.

Induct on $r$ to prove, for $u<a$,

$$
                    R_r(u,a)\quad\Longleftrightarrow\quad R_r(u,b).
$$

From right to left, given a tuple below $a$, use the earlier-row equivalences to move the required facts at $a$ to $b$, then apply $R_r(u,b)$. From left to right, first move a tuple below $b$ into $a$ by the naming construction. Change the lower-row facts at $b$ to facts at $a$ by induction, and apply $R_r(u,a)$. Both procedures fix every original point below $u$.

Apply the naming argument once again to any tuple below $b$ and now change its required lower-row boundary facts to $a$. This gives $R_r(a,b)$ for every $r<h$.

For a table of width $w$ and height at most $H$, take $h=H+w+1$. From $a,b$ reflect the single point $a$ at boundary $b$ using the highest available row. Its image $c<a$ and the new boundary $a$ satisfy every lower row. Repeat to obtain enough points to the left. Transitivity gives all the first $H$ relations between every pair of these points. In particular every finite table has strictly increasing labels satisfying its row relations on all edges.

### 3.3 One insertion lowers the original labels

Retain the last column $x$ as a virtual endpoint, labelled $b$. The pivot $p$ has label $a$, the cut is at row $r$, and $R_r(a,b)$ holds. Reflect all labels before $x$ down below $a$, keeping labels before $p$ fixed. Insert a copy before the virtual tip, giving the new block the **original unreflected labels** of the old block. The new virtual tip keeps $b$.

* Clause 2 preserves all edges in the old prefix.
* The seam gets $a$. Clause 3 preserves its lower rows. At and above the cut, its parents precede $p$ and their labels have stayed fixed.
* The body and shifted virtual tip use copied edges. Both the prefix labels before $p$ and the new block's labels are the required originals.

Repeat for any finite number of copies. Discard the virtual tip. The new last label is strictly below $b$ whenever a column remains. Deletion alone also decreases the last label. If an infinite expansion existed, fix the row bound $h$ used for its initial labelling. Take the least last label attainable by any valid labelling of any nonempty state on that run for these same relations. The next step lowers it, a contradiction. This avoids choosing an infinite sequence of labellings. The argument allows removal of edges at each insertion and trimming of a suffix at the end. The lower colours in an otherwise passive projection account for these blanks and trims.

The Lean modules [Labels](../../../lean/WBM/Labels.lean), [Reflection](../../../lean/WBM/Reflection.lean), [Stability](../../../lean/WBM/Stability.lean), [Matrix](../../../lean/WBM/Matrix.lean) and [Passive](../../../lean/WBM/Passive.lean) prove the descent. In Lean's usual foundations a larger label type treats all rows at once. The separate argument above uses a finite row bound and countable well-order codes for the $Z_3$ upper bound.

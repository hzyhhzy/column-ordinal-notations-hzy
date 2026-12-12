# WBM-C well-ordering, Cantor normal forms and order type · [中文版](order.zh-CN.md)

[Definition](../../../notations/WBM-C/definition.md) · [Chinese PDF](../../../notations/WBM-C/definition.zh-CN.pdf) · [Lean](../../../lean/WBM-C/README.md) · [Original WBM](../../../research/wbm/README.md)

Write $W$ for WBM and $C$ for WBM-C. The position $\rho(A)$ is the order type of the standard words strictly below $A$. The full order of ordinary words excludes the external top. As in [Section 6 of the WBM upper bound](../wbm/upper.md), $|T|_{\rm WO}$ denotes the supremum of the order types of primitive recursive orders provably well-ordered in $T$.

**Theorem.** Every standard single segment denotes a power of $\omega$. The standard words are exactly the nonincreasing finite lists of standard segments, including the empty list. The position of a word is the ordinary ordinal sum of its segments' positions. The seeds and the full limit keep their original values.

$$
\begin{aligned}
 \rho_C(S_0)&=0,\qquad \rho_C(S_1)=1,\qquad \rho_C(S_2)=\omega,\\
 \rho_C(S_{d+2})&=\rho_W(S_{d+2})=|Z_{d+1}|_{\rm WO}\quad(d\ge1),\\
 \lim(C)&=\lim(W)=|Z_\omega|_{\rm WO}.
\end{aligned}
$$

The first two sections require only the finite rules and well-ordering of the original system. The proof-theoretic bounds enter in Section 3.

## 1. Descent on a single segment

Each segment consists of an empty root and a list of nonempty columns of one colour. All addresses are local. The first nonempty column, if any, has parent list $(0)$, live count $q=1$, base 0 and source 0. Induct on the generating history.

- Deleting a column preserves these properties. A segment consisting of just the root disappears.
- Suppose the final parent list $P$ differs from $(0)$. Let $r=\mathrm{len}(P)-1$ and $p=P[r]$. At $r>0$ the first part of the seam has at least one entry. At $r=0$ we have $p>0$, so the seam inherits the nonempty parent list of the pivot. All body and return columns are nonempty too. The initial column of the segment is unchanged. This is exactly the original WBM step on the isolated segment.
- A high seed consisting of a root and one column produces the original triangle of the next lower colour. It is a single segment, including at index 0 where only the root remains.
- In the remaining case $P=(0)$, write $D$ for the segment minus its last column. The result is $n+1$ identical copies of $D$. Each copy in isolation is the result at index 0 on the original segment. In particular $D$ can consist of just one root.

The seeds are common to the two versions. Thus every segment appearing in a standard word is standard in isolation in both versions. Whenever a segment $A$ is expanded, **each** of its replacement segments, including the retained copy where applicable, is a strict one-step child of $A$ in the original system.

### Well-foundedness and digits

Assign to the segment list $B_1\cdots B_s$ the auxiliary ordinal

$$
             \omega^{\rho_W(B_1)}+\cdots+\omega^{\rho_W(B_s)} .
$$

Each step replaces the last segment. A finite sum of powers with strictly smaller exponents is smaller than the last power it replaces. The auxiliary ordinal decreases strictly, proving well-foundedness of ordinary expansions and hence of expansion from the external top. Lean uses the corresponding accessibility induction on a stack of segments without constructing the ordinals.

At the first seam of an internal positive-index step the final parent $p$ contributed $w(p,r)$. Replacing it by the suffix of the pivot beginning at row $r$ contributes $w(p,r)-1$, since the empty tail in the recursion has value 1. Opening a two-column seed in the next lower colour changes $d+1$ to $d$. In a whole-segment copy the old last digit 2 becomes 1, the new root. The first changed digit therefore falls by exactly one and every earlier digit stays fixed. Deleting a column yields a proper prefix. Every step decreases the count word lexicographically.

### Lexicographic order and reachability

The children of an ordinary word are nested prefixes in index order. Repeated index 0 reaches an earlier child from a later one. The seeds are also ordered by reachability since $S_{j+1}[1]=S_j$ for $j\ge2$, with the two smallest transitions given by index 0.

Induct on a common ancestor in the well-founded expansion relation. If both paths are nonempty, the first child with the larger index is still a common ancestor of the two descendants. The induction hypothesis compares them by reachability. The case of an empty path is immediate. Apply this at the external top. The strict lexicographic decrease now implies both uniqueness of count words and equivalence of strict comparison with nonempty descent. In particular the position is the expansion-tree rank, the supremum of the children's ranks plus one taken separately for each child.

## 2. Exactly which lists occur

A standard single segment is one occurring as a standard word by itself. Let $\mathcal A$ be their well-order, and let $e(B)$ denote the position of $B$ **among single segments only**.

**Multiplicity lemma.** If $B<A$ are standard single segments, any positive number of copies of $B$ can be reached from $A$.

Induct on $A$ under expansion. Take a path from $A$ to $B$ whose first step has index $j$. A lone root has no smaller single segment. If that first step produces copies of $D$, the leftmost $D$ must stand alone before it can change. Thus $B\le D$. In the equality case choose the desired multiplicity immediately. Otherwise apply induction at $A[0]=D$. In the remaining case $A[j]$ and $A[j+1]$ are single segments, the latter strictly longer. Now $B\le A[j]<A[j+1]<A$ and induction applies again. Strict growth here is used only for a nonempty final column.

**Domain.** A seed has at most one segment. Every step replaces the last segment with zero, one or several equal smaller segments. The list therefore remains nonincreasing. Conversely group a proposed nonincreasing list into runs of equal segments. Obtain the first run from a strictly larger seed by the lemma. Whenever another run is needed, keep one extra copy of the current segment and descend from this last copy to the next run, again keeping one spare if needed. The left prefix is untouched. This constructs the list in finitely many steps. The empty list is $S_0$.

**Order.** A common prefix of whole segments can be ignored, since any descent of a suffix can be performed behind that prefix unchanged. A list with a smaller first segment cannot descend to one with a larger first segment. Every segment in the former is bounded by its first segment, and this bound persists. Totality gives the desired strict inequality. A proper prefix is reached by deletion. Thus the order on lists of segments is also lexicographic.

The nonincreasing finite lists over the well-order $\mathcal A$ in lexicographic order are precisely Cantor normal forms. Explicitly,

$$
 \rho_C(B_1\cdots B_s)=
        \omega^{e(B_1)}+\cdots+\omega^{e(B_s)} .
$$

The right side represents each ordinal below $\omega^{\operatorname{ot}(\mathcal A)}$ uniquely when coefficients are expressed by repetition. Single segments are therefore additively indecomposable. To add, drop from the end of the left operand all segments strictly smaller than the first segment on the right, then concatenate. An empty right operand changes nothing. Thus `1,3,1,3,1,2,4` has two equal summands and a third summand whose every expansion is the same as in isolation.

## 3. Seeds and total order type

**Upper bound.** The original column data embed $\mathcal A$ into the standard WBM order. After one step from a single segment $A$, all remaining segments lie strictly below $A$ in WBM. This property persists. Totality gives reflection of strict order as well. The two versions can **display** different digits for those columns. Consequently

$$
       e(B)\le \rho_W(B),\qquad
       \rho_C(B)\le\omega^{\rho_W(B)} .                 \tag{1}
$$

Put $\Lambda_d=|Z_{d+1}|_{\rm WO}$. The [WBM matrix result](../wbm/matrix.md) and [WBM upper bound](../wbm/upper.md) give $\rho_W(S_{d+2})\le\Lambda_d$. We have $\omega^{\Lambda_d}=\Lambda_d$. Indeed, from a provably well-ordered recursive order form the lexicographic order of its finite nonincreasing lists. In a descending chain the first entry eventually stabilizes, and so does its multiplicity. Removing that fixed prefix leaves a descending chain with smaller first entry. Take the least member of the set of first entries starting a descending chain to obtain a contradiction. The comprehension needed is available in $Z_2$. This construction and adjoining a maximum preserve provable well-ordering. Take suprema and use continuity of exponentiation. Applying (1) gives $\rho_C(S_{d+2})\le\Lambda_d$.

**Low seeds.** The word $S_2[n]$ consists of $n+1$ roots, so $\rho_C(S_2)=\omega$. Opening $S_3$ gives an ordinary triangle of colour 1. There are no returns. In these original matrices the parents after each root always stay in their own segment. Indeed a cut at the root produces a new empty seam and translates the entire body to the new root. At a positive pivot the seam and body stay nonempty and all parents stay in the segment. Induction on the steps proves the assertion. Forgetting the inactive control data and rebasing the parent indices gives identical parent lists at every step in the two systems. The WBM matrix proof gives

$$
 \rho_C(1,2,4,\ldots,2^{h+1})=\lim(\mathrm{BMS}_{\le h})\quad(h\ge1),
 \qquad \rho_C(S_3)=\lim(\mathrm{BMS})=\Lambda_1 .
$$

Here $\mathrm{BMS}_{\le h}$ means BMS with at most $h$ rows. The identity $\lim(\mathrm{BMS})=|Z_2|_{\rm WO}$ uses [Adam P. Goucher's BMS theorem](https://github.com/apgoucher/z2_eq_bm4). In particular $\rho_C(1,2,4)=\varepsilon_0$.

**Matching lower bound at every higher seed.** Fix $d\ge2$. Given a proof of recursive well-ordering in $Z_{d+1}$, [Sections 4 to 6 of the WBM lower bound](../wbm/lower.md) first choose a sufficiently tall $S_{d+2}[m]$. The simulation then uses only two operations.

1. Expand at a positive index from a column with $q\ge2$ to expose a chosen seam, mark or return.
2. Trim to a chosen position by index 0. Lowering $q$ is also a combination of these two operations.

The initial triangles agree exactly. Every positive-index operation uses $q\ge2$, so $P$ has at least two entries. Section 1 shows that the entire step stays in one segment with exactly the same tables, live counts and addresses. Trimming also agrees. Every action in the original argument thus has the same nonempty descent path. Answering with positions in the new well-order gives the same lower bound $\Lambda_d$. The point here is the precise set of operations used by the simulation, which is smaller than the set of all possible operations at high colours.

This proves equality at each seed. The seeds are cofinal, and every proof in $Z_\omega$ uses finitely many orders. Thus the full order type is $\sup_{d\ge1}\Lambda_d=|Z_\omega|_{\rm WO}$.

## 4. The first two triangles below a high seed

Let $d\ge2$ and $\lambda=\rho_C(S_{d+1})=|Z_d|_{\rm WO}$. Then

$$
 \rho_C(S_{d+2}[1])=\lambda,\qquad
 \rho_C(S_{d+2}[2])=\lambda\cdot\varepsilon_0 .
$$

The first identity is the seed relation. Write $T$ for the second triangle. Its counts are $1,d+1,4$. It has a final column with two rows and no source with more than one row, so there is no return. After a positive step all columns of this colour have at most one row. No return of this colour will occur.

On the standard single segments of $[S_{d+1},T)$, changing the colour to 1 and reading just the parent lists gives an order isomorphism onto the single segments of the ordinary interval $[S_2,(1,2,4))$. To see both directions, take a path from the triangle to a single segment. At any step copying a whole segment we can change the index to 0, since the leftmost copy must stand alone before changing. The path cannot leave the interval below its lower seed and return. Only internal copying and deletion need to be compared, and they agree step by step. Uniqueness also follows from the count comparison in Section 1.

Below $\varepsilon_0$ the single segments have order type $\varepsilon_0$, since $\omega^\xi<\varepsilon_0$ exactly when $\xi<\varepsilon_0$. Omitting the lone 1 leaves this type unchanged. Likewise $e(S_{d+1})=\lambda$. Hence $e(T)=\lambda+\varepsilon_0$ and

$$
 \rho_C(T)=\omega^{\lambda+\varepsilon_0}=\lambda\cdot\varepsilon_0 .
$$

Similarly, $1,d+1,2$ gives $n+1$ copies of $S_{d+1}$ at index $n$ and has position $\lambda\cdot\omega$. Reach it by taking one copy from $T[1]$ and trimming to the first seam.

## 5. Verification boundary

[Lean](../../../lean/WBM-C/README.md) proves well-ordering for the actual fundamental sequences, count comparison, both directions of the domain characterization, the order on lists of segments, the embedding of single segments in WBM, closure under addition and associativity. The interpretation by ordinal arithmetic, the particular ordinal values and the proof-theoretic equalities are paper arguments here.

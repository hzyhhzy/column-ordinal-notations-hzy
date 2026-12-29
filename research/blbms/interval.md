# iBLP bounds for BTBMS and BLBMS v2 · [中文](interval.zh-CN.md)

[Combined Lean theorem](lean/Interval/Bounds.lean) · [Reproduce the proof](lean/README.md) · [Comparison table](../ordinal-comparisons-20261226/ORDINALS.md)

Write $R(s)$ for the order type of the strict initial segment below the iBLP diagram reached by $s$. Start at the original top, read one digit per operation and keep the leading zero. The [combined theorem](lean/Interval/Bounds.lean) gives

$$
R(030111)<R(030112000111111111120001)
<\lim(\mathrm{BTBMS})<\lim(\mathrm{BLBMS\ v2})<R(0302).
$$

Here $R(0302)=\mathrm{PTO}(\Pi^2_1\text{-}\mathrm{CA}_0)$ by [calibration](lean/Bound/Placement.lean). The new lower bound is also strictly below $R(03011)$. These inequalities leave the order of $R(03011)$ and either limit undetermined. The two explicit iBLP addresses and the comparisons with $\mathrm{PTO}(\mathsf{KP}_\omega+\exists\omega_1)$ remain open here.

## 1. Concrete terms

In the displayed matrices, column numbers start at one. Both `()` and `(0)` denote a single empty column. The empty matrix has no columns.

| System | Path from the top | Result |
| --- | --- | --- |
| BTBMS | `3211` | `()(1^(2,2)(3))` |
| BTBMS | `3212011010010001110101101001000100200101100002100` | `()(1^(2,2)(3))(1,1)(3)` |
| BLBMS v2 | `31101001111110100` | `()(1^(2)())` |

[Marker](lean/Interval/Marker.lean), [Witness](lean/Interval/Witness.lean) and [SeedRoom](lean/Compare/SeedRoom.lean) use the expansion definitions to check these terms. For the second row the initial `3` selects the seed and 48 further steps follow.

Let $P$ be the first term and let $\rho$ denote strict rank in ordinary BTBMS. By [cw-ggg's 3211 equality](https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211/tree/af781a53d4b69c981321c2ca445356931ba1903e) and [zball-bz's lower bound](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean),

$$
R(030111)\le\lim(\text{weak }\omega\text{-Y without extraction})=\rho(P).
$$

This direction suffices. The [paper proof of the reverse inequality](../ordinal-comparisons-20261226/papers/ard/IBLP.md) is independent of the Lean argument here.

## 2. Two prefix operations

For a nonempty prefix $A$, shift every parent index of $X$ by the number of columns of $A$, including references in attached heights. Appending the shifted suffix gives $A+_0 X$. For $A+_1 X$, replace each empty suffix column by a single head `(1)` pointing to the first column of the combined term. Assume that every ranked term is standard and, for the second inequality, that the first column of $A$ is empty. Then

$$
\rho(A+_0 X)\ge\rho(A)+\rho(X),\qquad
\rho(A+_1 X)\ge\rho(A)\cdot\omega^{\rho(X)}.
$$

[Transfer](lean/Interval/Transfer.lean) proves compatibility with expansion for a nonempty suffix in the first operation, and for a suffix ending in a nonempty column in the second. [Cofinality](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Plan/U2.lean) and the well-order from §4 then give the [sum bound](lean/Interval/Sum.lean) by induction on the suffix rank.

For the second operation, an empty last column is the successor case. Appending `(1)` to a prefix $W$ starting with an empty column gives a term whose $n$-th child consists of $n+1$ copies of $W$ joined by the first operation. Applying the sum bound and taking the supremum gives at least $\rho(W)\cdot\omega$. [Product](lean/Interval/Product.lean) and [Power](lean/Interval/Power.lean) combine this case with continuity at limits.

## 3. Iterating the next epsilon number

Let $\varepsilon^+(\alpha)$ be the least fixed point of $\xi\mapsto\omega^\xi$ strictly above $\alpha$. Suppose $W$ starts with an empty column, all other outer columns are nonempty and appending `(1,1)` yields a standard term. Its zeroth child is $W$ and its next child is obtained by prefixing the previous one by $W$ using the second operation. See [Copy](lean/Interval/Copy.lean) and [Guard](lean/Interval/Guard.lean).

Write $\alpha_n$ for the child ranks and $\beta$ for the rank of the parent. Since $\rho(W)>0$,

$$
\omega^{\alpha_n}\le\rho(W)\cdot\omega^{\alpha_n}\le\alpha_{n+1}<\beta.
$$

Cofinality and continuity imply $\omega^\beta\le\beta$, hence equality. As $\rho(W)<\beta$, the [epsilon bound](lean/Interval/Epsilon.lean) follows. The $n$-th child of the second row of the table consists of $P$ followed by $n+1$ columns `(1,1)`. Thus its parent bounds [all finite iterations](lean/Interval/Limit.lean) from $\rho(P)$ and still lies below the BTBMS limit.

[Digits](lean/Interval/Digits.lean) checks that the indicated iBLP path appends two unstarred rows, $(0,1,7)/1$ and $(7,8)/1$, to the six rows at `030111`. By the [iBLP iteration theorem](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Tower.lean),

$$
R(030112000111111111120001)=\sup_{n<\omega}(\varepsilon^+)^n(R(030111)).
$$

Monotonicity and §1 give the strict lower bound. Equality with the rank of the second row is open here.

## 4. From BTBMS to BLBMS

For each standard BTBMS term, choose the least standard BLBMS graph admitting a legal reading at least as large as the target. [RoomSeeds](lean/Compare/RoomSeeds.lean) supplies a candidate strictly below the third term in the table. The [direct BLBMS proof](proof.md) gives the well-order needed for minimization.

If a larger reading existed at the least graph, [Reduce](lean/Compare/Reduce.lean) would give an expandable reading still above the target. Cofinality permits a positive-index expansion that stays above the target. [Simulation](lean/Compare/Simulation.lean) realizes this expansion in a smaller candidate, contradicting minimality. This gives a [strict order embedding](lean/Compare/Embedding.lean) below `()(1^(2)())`.

The [cut paper](btbms-cut.md) identifies the BTBMS limit with the rank of the smaller term `()(1^(2))(2)`. That equality remains a paper result. The formalized embedding already proves the strict inequality of the full orders. [Placement](lean/Bound/Placement.lean) and [Bounds](lean/Interval/Bounds.lean) finish the upper bound and compare the unique iBLP diagrams of the two ranks. Those diagrams are selected by existence.

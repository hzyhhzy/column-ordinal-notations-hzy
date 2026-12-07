# The BTBMS limit inside BLBMS v2 · [中文全文](btbms-cut.zh-CN.md)

[Full proof in Chinese (PDF)](btbms-cut.zh-CN.pdf) · [Well-ordering of BLBMS](well-ordering.md) · [Original NER script](../../external/BLBMS/BLBMS-v2.ne-rewritten.js)

**BLBMS is by @142857cs. The accompanying well-ordering paper draws on @Asheep233's BTBMS proof.** This page gives the comparison and a guide to the six parts of the Chinese manuscript.

## Which expression?

Use the default fundamental sequences on both sides. Write $L$ for the normalized reachable finite BLBMS v2 expressions and $T$ for the standard finite BTBMS expressions. Both domains exclude their formal tops. For $X\in L$, write $|X|_L$ for the order type of the **strict** initial segment below $X$. Use the analogous convention in $T$.

For the column-index expression **`J = ()(1^(2))(2)`** the paper obtains

$$
|J|_L=\lim(T)<\lim(L).
$$

The last inequality holds because $J$ itself belongs to $L$. To reach it from `Limit`, take the zero-based indices `31101001111110100102010`, one digit per step. The original JS renders the first empty column as `(0)` in the NER interface.

| Expression | Column indices in NER | Layers in NER |
| --- | --- | --- |
| $J$ | `(0)(1^(2))(2)` | `(0)(1^(2))(2)` |
| $J[0]$ | `(0)(1^(2))` | `(0)(1^(2))` |
| $J[1]$ | `(0)(1^(2))(1^(3))` | `(0)(1^(2))(1^(2))` |

Use column indices for input. Both displayed children are strictly below the cut. The equality concerns order types and does not identify the two fundamental sequences term by term.

## From BTBMS to the cut · Parts A–C

Put $T_h=\Omega_T[h]$. For $m\ge1$, form $D_m$ by keeping the first $m$ self-referencing siblings of $J[m]$ after the empty column and appending `(1,1)`. For example $D_1$ is `()(1^(2))(1,1)`. The shifted reading lemma in Part A, Section 8, turns a reading of a standard seed into an embedding of its whole closed initial segment. This step uses the cursor and repair lemmas for all descendants. Part B constructs the readings. Part C uses a cofinal family below each $T_{m+2}$ to obtain

$$
|T_{m+2}|_T\le |D_m|_L<|J[m]|_L<|J|_L .
$$

Taking the supremum proves $\lim(T)\le |J|_L$. A bound on the depth of the readings would not give the other inequality.

## From the cut to BTBMS · Parts D–E

For each fixed $m$, the reverse construction labels the source heads by their origins. A query returning to its enclosing column lies below the record that owns the attached matrix. This lets the construction move that matrix, including its return references, while retaining standard targets. Part D supplies the single-head test and the least-extension lemma. Part E proves that each source step admits a strictly smaller standard target cover, with the starting cover below $T_{4m+9}$.

For $X\le J[m]$, take the least target cover $f_m(X)$ among those reached by all finite simulation histories. For $X<Y\le J[m]$, continue a history realizing $f_m(Y)$ along a finite path from $Y$ to $X$. The resulting cover of $X$ is strictly smaller, so $f_m(X)<f_m(Y)$. This handles distinct paths to the same expression. Consequently

$$
|J|_L=\sup_{m\ge0}(|J[m]|_L+1)\le \lim(T).
$$

The forward direction and the well-ordering of $L$ already give well-ordering of $T$ before this minimum argument. For the finite BTBMS facts the paper cites a [fixed Lean source revision](https://github.com/zball-bz/btbms-formalization/tree/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS). The cross-system comparison is a paper proof.

## Sharper finite bounds · Part F

Reusing the descent proof with a different encoding gives, for all $m\ge0$,

$$
|T_{m+2}|_T<|J[m]|_L<|T_{m+4}[4]|_T<|T_{m+4}|_T.
$$

The equality of the limits is already proved in Part E, Section 9. These bounds leave the comparison with $T_{m+3}$ open. In particular, the paper assigns no exact BTBMS value to $J[0]$.

Run `node tests/blbms.cjs` at the repository root to reproduce the path, the display conventions and the first nine children. The test also checks the two-column completion example from the well-ordering paper. It is a finite rule check.

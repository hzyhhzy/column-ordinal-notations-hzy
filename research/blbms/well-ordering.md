# BLBMS v2 and a third-order well-ordering bound · [中文全文](well-ordering.zh-CN.md)

[Full proof in Chinese (PDF)](well-ordering.zh-CN.pdf) · [Original NER script](../../external/BLBMS/BLBMS-v2.ne-rewritten.js) · [The BTBMS cut](btbms-cut.md)

**@142857cs created BLBMS. The argument draws on @Asheep233's proof of well-ordering for BTBMS.** The Chinese paper contains the detailed proofs. This guide states the result, explains how the two parts fit together and identifies the remaining obstacle to weakening the axioms.

## Statement and scope

Let $L$ consist of the finite expressions reachable from the formal limit by the default fundamental sequences, normalized by clearing stars on the rightmost branch. Order them by the recursive lexicographic comparison ignoring stars. Under the comprehension and parameter conventions of Part B, the paper proves

$$
\Pi^2_2\text{-CA}_0\ \vdash\ \mathrm{WO}(L).
$$

Here the three sorts are natural numbers, sets of natural numbers, and sets of reals. The superscript 2 refers to quantification over sets of reals. The subscript 2 allows two alternating blocks of such quantifiers starting with a universal block, with arbitrary quantification over the lower sorts in the matrix. Parameters of all three sorts are allowed.

This is the lowest standard theory for which this collection gives a proof for the entire domain. No minimality or separation result is claimed. Whether $\Pi^2_1\text{-CA}_0$ alone suffices for the entire domain is open here. The result concerns mathematical `FS`, with the expansion process stopping at zero. It excludes `FS_short` and implementation resource limits.

## Part A · Finite expansion and well-ordering

1. **Completion.** Fix the intended targets of the copied heads before inserting any stars. Sections 1–4 show that the scan recovers these targets in finitely many steps and keeps the correspondence with the donor of each inserted head. The correspondence concerns individual positions, even when two inserted heads have identical printed parent numbers.
2. **Strict descent.** Sections 5–10 construct ordinal labels on the part of a completed expression needed for the next step. Ordinary and special copies strictly lower the maximum required label. Completion and right-branch normalization do not raise the new maximum. For a nonzero state, minimize the maximum over admissible labelings. Applying the construction to a minimizing labeling proves descent for every index.
3. **The order on all standard forms.** Termination alone does not order unrelated subtrees. Section 11 proves that normalized truncations are reachable, that successive fundamental terms are nested by truncation, and that the descendants of each state form its closed initial segment. The induction combines these nested initial segments into a well-order. This also justifies the reachability step used in the [comparison](btbms-cut.md).

## Part B · Replacing the initial-chain argument

The third-order proof uses the finite lemmas of Part A but replaces Lemma 11 and the axiom accounting of Section 12. A separate code for each required finite seed length suffices. Once a code is available, the subsequent label transformations take place inside the bounded order it presents.

Suppose no path of length $n$ exists in the auxiliary relation on starting pairs with finite support. The maximum length $h$ of an extension is then below $n$. Choose a stable pair $(p,a)$ and a support $F$ minimizing $j=h(p,a;F)$ over the finite supports below $p$. Record the countable protected part of the hull below $p$ and the type of $p$ over that part.

The assertion that there is a stable pair with the same type, the required hull containment and no path of length $j+1$ is $\Sigma_2$ in the set-theoretic background. Reflect it below $p$. The reflected pair can be followed by $(p,a)$ and then by at least $j$ further steps, since the enlarged support is still a finite support below $p$. This contradicts the reflected bound. Sections 5–7 construct the background using codes over reals and verify the complexity of separation and collection. The bounded order codes also rule out descending paths coded by reals outside the inner construction.

Section 4 isolates a sufficient additional boundedness assertion $\mathrm{Bnd}_G$ in the weaker background. Its use is confined to bounding the evaluations that actually have witnesses. The proof does not show that one block of third-order comprehension gives that bound.

This is a paper proof. The repository's Lean projects do not certify this theorem. See the [sources and attribution](../../SOURCES.md) and the [finite implementation check](../../tests/blbms.cjs).

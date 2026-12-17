# Local termination and finite counts · [中文](chains.zh-CN.md)

[Rule](notes.md) · [Compressed count](count2.py) · [Independent replay](verify2.py)

The following cases of arbitrary return admit paper termination arguments. The general case remains open. See the [Chinese manuscript](chains.zh-CN.md) for the full details.

## Returns within one batch

Suppose $m$ originals were born consecutively and only returns follow. Number their birth identities $0,\ldots,m-1$. Each copy still sends reference $j$ to an occurrence of birth $j$. In descending order of $i$ define

$$
 U_i=\mathcal P\left(\bigsqcup_{i<b<m}\prod_{i<j<b}U_j\right).
$$

Give each position $x$ of birth $b$ a value in $U_b$. Require its row to satisfy $(b,(\alpha(f(j)))_{i<j<b})\in\alpha(f(i))$ for all $i<b$. In ascending order prescribe values for original positions. Admit $(b,z)$ at $i$ when all extensions of the original prefix of length $b$ by rows satisfying the requirement and avoiding position $i$ terminate. In this test use the earlier prescribed values below $i$ and $z$ above $i$.

At a return, assign the restored suffix the values pulled back by $f$ and give the copied table its former values. All reads in the copy retain their values regardless of which eligible pairs were chosen. The prescribed value at the cut implies termination of the child. Induction on prefix length then verifies the identity rows themselves. Inactive intervals common to the saved prefixes can be deleted when active and inactive reference labels remain disjoint.

## Restoring a prefix of length one

Only cut zero is possible. Every old reference shifts by one into an interval of copies containing no original positions. Later rows preserve the distinction between this interval and the active positions. The old rows cannot return again. Together with the one-batch result this gives termination at height 1 and at height 2 when the first batch has at most two rows, even with later batch sizes unrestricted.

## The four-step example

After the [four moves](notes.md) the table is $a,b,a,b,c,a,b,a,b,c,d$ at height zero, and $d$ saved $M=(a,b,a,b,c)$. No occurrence of $c$ can use cut zero. A return through $b$ terminates by the preceding argument. Prior to using $c$, each use of $d$ loses the reference at its cut until a smaller cut can restore it. Only cuts zero and one are available.

Returning through $c$ restores $a,b$ at height 1. The copied old region can only use cut zero. A new batch by itself terminates after projecting away this region. Any first return through an old row that avoids $b$ must use $d$ at zero. All positive references of $d$ lie in the old region, so none of the new active positions can reconnect to $M$. The new rows become permanently inactive. The remaining occurrences of $d$ can use cut one only finitely often. A second return through $c$ then leaves no old $d$ able to use zero. Two returns through $c$ are attainable by continuing with $(4,1,\varnothing)$, $(12,0,\varnothing)$, $(4,1,\varnothing)$. This excludes an infinite continuation of that particular prefix.

## Height 2, batch cap 2

In the subtree after a return to height 1 let $m$ count the inactive rows and $w=2^m$. A return at zero can choose any subset of these rows without changing the active part. At other cuts they precede the cut. Enumerating at most two new rows therefore gives $8w^2+10w+5$ nodes, $8w^2+4w+1$ leaves and maximum depth 5 in this subtree.

The count over all histories from the root is **96,072,821,510,875,925,022,150,516,605 nodes**, including **96,072,821,510,856,217,097,000,781,889 leaves**. Maximum depth is **23**. Run `python -B -S verify2.py` here to compare the reduced computation with the original row maps, enumerate all inactive subsets for $2\le m\le6$, and replay a longest path.

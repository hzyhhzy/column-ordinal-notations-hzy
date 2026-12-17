# Termination and growth of the counter · [中文](proof.zh-CN.md)

[Program](F.py) · [Guide](README.md) · [Dynamic levels](arbitrary/lower.md) · [Original command translation](../zw-design/07-related/free-return/lower.zh-CN.md)

This is the paper argument for the numerical recursion with labels $(k,j)$. The linked Chinese version spells out the proof obligations and gives the earlier lemmas used at each step. We work with ideal finite computation traces.

## Termination in ZF

At initial height $H$, remove the counter bound on growth. Labels are well-ordered in type $\omega\cdot H$. A row is in its original position if its saved table has length equal to its index. Every reference map $f$ is injective, respects labels and reads only earlier positions. For an eligible cut $i$ in $B$ of label $r$, the remapping $u$ satisfies

$$
   u(x)=x\quad(x<i),\qquad u(f(v))=v\quad(r_v^B<r).
$$

To see this, equip each new position with its unique birth identity and a list of all earlier positions with labels at most its own. Carry these lists through the same maps as the references. A restored table is nonempty, so copies lie strictly beyond their original positions. The condition $f(i)=i$ identifies two original occurrences with identical prefixes. Their lists force $f$ to fix earlier positions of label at most $r$. Injectivity and label preservation then exclude mapping a later lower label into the prefix. The restored lower labels themselves read only lower labels in their lists, which verifies preservation under $u$.

Follow the [assignment argument](../zw-design/07-related/free-return/upper.zh-CN.md), with the order on labels in place of the finite order on heights. Allow arbitrary finite records satisfying the local map conditions and enforce the position conditions above on returns. Let $G(X)$ express that no infinite path starts at $X$. Define the value domain at $r$ by well-ordered recursion as the power set of all pairs $(T,z)$ where $T$ is a record and $z$ assigns values to all positions of $T$ below $r$. Replacement collects previous domains at limits.

For an assignment $\beta$ to $T$, the self-test requires $(T,\beta_{<r_i})\in\beta(i)$ at every original position $i$. A row passes if its saved state has $G$ and passes the self-test under the assignment pulled back along its map. Prescribe the value at $i$ from its label and assigned prefix. Admit $(T,z)$ when the original position and prefix labels agree, $z$ agrees on the overlap, and every extension described below has $G$.

Keep the height of $T$. Append finitely many nonoriginal rows with arbitrary assigned values. They may read only the prefix before $i$, the lower labels in $T$, and newly appended positions. Require each appended row to pass. This condition only uses membership tests on supplied sets. A table is correct when every row passes and all original positions have their prescribed values.

Induct on physical height. First prove $G$ for correct tables. A return uses the saved self-test at the cut to invoke the extension condition. Give the restored prefix its current values, the lower labels the pulled-back values, and the copies their former values. The two identities above make these assignments compatible and keep every read unchanged. Growth appends identity rows one at a time using $G$ and the self-test at the smaller height. Next prove the self-test at the current height by using the actual table for $T$. Fill unused positions with their previous values. Each eligible extension is correct at the same height, so the first step applies. The empty table is correct. Finally, well-founded induction gives termination of the finite numerical loops, uniformly in $H$.

## Simulating proofs

The [theory of dynamic levels](arbitrary/lower.md) interprets $Z$. Use the earlier finite command translation for a fixed proof. Atomic values have rank zero. A command has rank one above the maximum rank of its public data inputs. A receiver $C U$ takes one $U$. Implication is a command taking $V(A)$ and $C V(B)$, and a universal formula takes an instance and its receiver. Introductions allocate commands, eliminations invoke them, and double negation elimination passes the captured receiver as a negation. Only true numerical atoms have data. A finite execution preserves this invariant.

Use the root batch at height 3 to place public cuts in increasing rank order, then an entry cut, then the finitely many static entry rows, with dependencies earlier. Restoring an entry gives height 3. Public cuts of input commands survive in the prefix. Every logical name has lower label than every public cut, so captured occurrences return to their saved positions. New parameters follow $u$.

For a declaration at logical level $(b,m)$ use physical label $(1+b,m)$. If $b=0$ first descend by a batch of length zero. Grow $m+3$ rows. The row at offset $m$ is a private cut, followed by packing and opening commands. Packing grows one more row to save the evidence. Opening restores the declaration and uses its private cut to return through that evidence. Previously captured parameters precede the cut. A later argument is restored by the lower-label identity because membership requires a strictly lower logical level. Number induction on $m$ uses a batch of $m$ receivers in reverse order sharing the first public cut. Each receiver needs only one auxiliary row. These changes preserve the interfaces of the [original translation](../zw-design/07-related/free-return/lower.zh-CN.md).

## Making the simulated path fit

Let $P_0(x)=x+1$ and $P_{a+1}(x)=P_a^x(x)$, with superscripts denoting iteration. For $x\ge2$ a height-1 state with at least $a+1$ original height-1 identity rows yields at least $P_a(x)$. Induct on $a$. Each growth child can return through the last such row at the first, restoring height 1 and at least $a$ such rows. There are at least $x$ growth children. At height 2 choose the growth child of index $x-1$ to obtain $x-1$ such rows. At higher heights first descend by zero-length batches. Thus every reachable state of height at least 2 gives at least $P_{x-2}(x)$.

That diagonal eventually dominates every fixed primitive recursive bound. Composition takes at most two iterations of a common majorant and primitive recursion at most $x+1$, covered by raising the index by one or two respectively. For a fixed proof the arithmetic operations of a single code segment and its required batch indices plus one have a common primitive recursive bound $D(x)$ when the parameters are at most $x$. Include the declaration batch $m+3$. Physical addresses are enumerated by the return loop and need no arithmetic bound.

At height 3 insert a preparatory entry before each segment that allocates or computes. Choose growth child 1. Child 0 has already returned at least $P_{x-2}(x)$. Ignore the extra row and invoke the actual entry. Choose $n$ large enough for the fixed initial batch and constants, with $P_{x-2}(x)>D(x)$ for every $x\ge n$. Inputs along the path never decrease. Therefore all required children exist in the actual computation.

Given a $Z$-provably total program $g$, take a primitive recursive predicate $Q(n,w)$ for a valid halting trace whose output is less than its code $w$. Translate a proof of $\forall n\,\exists w\,Q(n,w)$ and run a contradiction argument under $\forall w\,(Q(n,w)\to\bot)$. Annotate the latter command to record $w$ and exit on receipt of evidence for $Q(n,w)$. No false numerical atom or contradiction has legal data. Every step before exit can continue along a real edge. The computation tree is finite, so this exit must be reached. The witness is bounded by the current input, strictly below the root output. Hence $g(n)<w<F(n)$ for all sufficiently large $n$, with the threshold depending on the proof.

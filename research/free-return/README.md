# Free Return with batch indices · [中文](README.zh-CN.md)

[11-line program](F.py) · [Proof](proof.md) · [Bounded check](check.py) · [Arbitrary returns](arbitrary/notes.md) · [Earlier program](../zw-design/07-related/free-return/free.py)

For the default initial height 4, the [paper argument](proof.md) gives

$$
    \forall g\text{ provably total in }Z\quad
    \exists N_g\ \forall n\ge N_g\quad F(n)>g(n).
$$

Here $g$ ranges over unary numerical programs and $Z$ is Zermelo set theory with full Separation and Foundation, without Replacement or Choice. Taking $g=F$ would contradict the inequality. ZF proves termination uniformly in the finite starting height. For example, the same program called as `F(n, n+4)` gives at least $F(n)+n$ for $n\ge1$ by following the first growth child repeatedly. The exact strength is open. These arguments have not been formalized.

## A single change to the ordering

The [earlier Free Return](../zw-design/07-related/free-return/free.py) compares row heights. Here a row keeps the pair $(k,j)$ given at birth, where $j$ counts from zero within its batch. Compare pairs lexicographically. A return restores height $k$. This gives $\omega\cdot4$ possible labels at height 4, a count of labels only.

A row saves the table $B$ preceding its birth and a map $f$ into the current table $A$. Choose a position $i$ in $B$ whose own saved table has length $i$ and for which $f(i)=i$. Restore $B$ and append a copy of all of $A$. Remap references in that copy as follows.

1. Keep every $x<i$ fixed.
2. Send $x=f(j)$ to $j$ if row $j$ of $B$ has a smaller label than row $i$.
3. Send every remaining $x$ to the copy at $|B|+x$.

Start with a batch $a,b,c$. Return through $c$ at $b$, obtaining $a,b,a',b',c'$. Grow one row $d$ and return through $d$ at $b$. The copy $a'$ lies to the right of $b$ but has the smaller label $(3,0)<(3,1)$. Reference 2 in the copy of $d$ goes to 2. Comparing heights alone would send it to 7. The resulting map is $(0,6,2,8,9)$.

The [unrestricted rule](arbitrary/notes.md) allows any subset of the pairs with $j>i$ and $f(j)>i$. Fixing the subset by labels gives a proper subtree even before bounding the growth loops. For instance, a first return through $c$ at $a$ could restore $b$ in the unrestricted tree. Our rule excludes that choice. If the larger tree is well-founded its rank is at least the rank of this subtree. The [four-step example and finite counts](arbitrary/chains.md) leave global well-foundedness open.

## The numerical loop

Run every eligible return in order. Each output becomes the next input. If the resulting counter is $b$ and the height is positive, run growth children with batch sizes $0,\ldots,b-1$. The number of iterations is fixed on entry to that loop. Finally add one. Thus the result equals the original input plus the total number of calls, including the root.

With unbounded resources $F(0)=1$, $F(1)=6$, and $F(2)$ exceeds Graham's number. The last inequality follows from the [counter bound](proof.md). At input 2 a height-2 call gives at least 12, since height 1 yields at least $2x+1$. A height-3 call therefore yields at least $P_{10}(12)>100$. The second growth child of the height-4 root then makes over 100 height-2 calls. Write $g_0=4$, $g_{i+1}=3\uparrow^{g_i}3$. Since $P_2(x)=x2^x$, arrow induction gives $P_{a+2}(x)\ge3\uparrow^a x$ for $a\ge1$, $x\ge3$. Each of those height-2 calls takes $x\ge g_i+4$ to at least $g_{i+1}+4$. The first 64 suffice. No attempt was made to compute $F(2)$.

Run `python -B -S check.py` here. It checks the small inputs, replays the example, and compares each child against [step.py](arbitrary/step.py) through depth 5 with batch sizes at most 3. It visits 28,574 nodes including the root. Of 9,217 returns restoring a pair beyond the cut, 656 include a match at equal physical height. These finite checks test the implementation.

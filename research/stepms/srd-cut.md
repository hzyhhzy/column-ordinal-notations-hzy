# Locating SRD inside StepMS · [中文版](srd-cut.zh-CN.md)

Here SRD means the repository's implicit-root **SRPD**, with initial term `[0]`. Let $R$ be the order type of its strict standard descendants. In the StepMS **pointer** view, put $V=$ `()(1^(1))(2)`. There is an order embedding of the whole SRD domain into the strict standard cut below $V$. In particular

$$
R\le |V|_S<\lim(\mathrm{StepMS}).
$$

The upper endpoint is itself `Limit[2][3][1][1][1][2][1][1][0]`. On the lower side the finite SRPD row-closure lemma gives $|X|_S<d_{28}<R$ for $X=$ `()(1^(1))(1)(3^(1))` and $d_j=|\mathrm{SRD.Top}[j]|$. Section 7 spells out this additional dependency. The possible equality $R=|V|_S$ is open. We construct the embedding using the two native fundamental sequences. [SRPD definition](../../notations/SRPD/definition.md) · [Well-ordering and strict descent for standard StepMS](comparison.md)

## 1. Reachability of right cuts

A right cut retains initial columns and may recursively shorten the last retained column, its last segment and its endpoint. All earlier data stay literally unchanged. Require the result to be a legal StepMS term. A proper cut is strictly smaller by the segment comparison rule.

If $P$ is a proper right cut of a nonzero standard $A$, it is a possibly improper cut of $A[1]$. An outer empty last column is simply deleted. Otherwise write the active segment as $(r,\rho O)$, where $O$ is the one-empty-column word, and let $b$ be the preceding endpoint, initially zero. The first seam retains all preceding segments and, when $\rho>b$, the segment $(r,\rho)$. No donation can merge its low shell with the high suffix: shell parents are at least $r$ and donated parents are below $r$. Every proper right cut of $\rho O$ already lies in $\rho$; when $\rho=b$ none of these cuts can legally retain this last segment. Now work outwards. An enclosing last segment needed by the desired cut has a retained endpoint still strictly above its unchanged predecessor, so it survives normalization. This proves the claim. Repeated `[1]` retains $P$ and must reach it by standard well-foundedness. When `[0]` also retains $P$, one may take it first.

## 2. Representing rows with segments

Let $N_k$ be $k$ consecutive empty columns, $O=N_1$, and define $T_{-1}=N_2$ and $T_s=[[(s,O)]]$ for $s\ge0$. Every data label $s$ at owner $u$ is below $u$, so comparisons of these endpoints even across owners order the labels as $-1,0,1,\ldots$. Under a copy shift at $r$, $T_s$ becomes exactly the label of the shifted $s$.

Use physical representatives $0=f_0<f_1<\cdots<f_m$ for the $m$ visible source columns. The target ends at $f_m$ and starts with an empty root. For nonempty graphs require $f_1\ge2$ and keep physical column 1 equal to the single segment $(0,T_0)$. At representative $f_j$ the first parent is $f_{j-1}$. Every segment there has an earlier representative as parent and label $-1$ or an earlier representative. To read source row $i$ (numbered from one), find the first segment with label at least $f_{i-1}$: its physical parent must be $f_p$ for the source parent $p$. This is required at every actual source row. The empty graph is represented by a single empty root. Extra physical columns can separate adjacent logical columns.

## 3. Preparing a row cut with genuine StepMS steps

At the last outer column $u\ge2$ trim to a control segment $(r,T_s)$. Let $\delta<s$ be an earlier representative, or $-1$. All preceding endpoints are at most $T_\delta$. Follow the first-parent chain of representatives from $s$ to $\delta$ (to 0 for $-1$). The following operation changes the last segment to $(r,T_\delta O)$ and preserves the earlier shell.

Reading $T_z$ with `[1]` cuts at row zero in its unique inner segment, importing physical column $z$ into the first seam. At a positive representative all its parents and labels are below $z$, hence their numbers do not move. Trim its first segment $(p,H)$ to $(p,O)$ to obtain $T_p$, whenever the outer shell permits it. This lowers the label along the first-parent chain.

We also use a nested operation that lowers a data endpoint to $N_2$ where its preceding endpoint is at most $O$. Follow the chain to $T_0$ and read the empty root with `[1]`. There is an empty first inner column and a second column because the external root strictly precedes the open column. Trim the latter to empty. All intervening $T_p$ exceed $N_2$.

- For $\delta=-1$, reach $T_0$ and read the empty root. The second inner column is a copy of the fixed physical column 1 and points to the new first column $v=u+1$. Keep two columns, empty and $(v,O)$. A same-list step `[2]` of stride one now gives three empty columns, exactly $T_{-1}O$.
- For $\delta\ge0$, stop at the representative whose first parent is $\delta$, and read it. Keep its first $(\delta,H)$ and lower $H$ to $N_2$. Take `[1]` at row $O$. The seam retains $(\delta,O)$ and imports those segments of $\delta$ above $O$. At a positive representative its first such segment $(p,H')$ has $p<\delta$. Keep it after $(\delta,O)$ and lower $H'$ to $N_2$. Reading at $O$ now removes this control segment because its predecessor ends exactly at $O$. Continue with the inherited donor of $p$. The physical parent strictly decreases to zero. Reading the empty root leaves just $(\delta,O)$ and at least one following column. Trim that column to empty to obtain $T_\delta O$.

The outside segment stays valid even when its predecessor ends at $T_\delta$: at the critical stages its first inner parent is $\delta$ with endpoint above $O$, or a further segment follows $(\delta,O)$. The needed second column is provided by the outer-sibling branch of the copying rule. All trims are covered by Section 1.

## 4. Reaching every source seed

Write $D_m=\mathrm{SRD.Top}[m]$. Its $j$th column has $j-1$ copies of parent $j-1$. Directly $Q_m=V[m-1]$ is an empty root followed by $m$ single stars $(0,T_0)$. For $m\ge2$ start at $Q_m$. At stage $j$ there are $m-j+1$ stars $(r,T_r)$ beyond $r=f_{j-1}$. Put $\delta=-1$ for the first stage and $\delta=f_{j-2}$ thereafter. Prepare the last segment at $u$ by Section 3, then take `[1]`. The donor is empty or has only the lower label left by the preceding stage. The seam is exactly $(r,T_\delta)$; the intermediate stars now point to $u$ and have label $u$. Set $f_j=u$. Hence

$$
f_j=f_{j-1}+m-j+1 .
$$

This gives a reachable representation $H_m<Q_m<V$ of $D_m$. For $m=4$, the representatives are $4,7,9,10$ with labels $-1,0,4,7$. The two small seeds $D_1,D_0$ follow from $D_2$ by deleting columns.

## 5. Lifting all subsequent choices

On strict descendants of `[0]` every nonempty column's last parent bounds its height from above. This holds on $D_m$. At a cut $c$, a copied interior column of height $k>c$ has every parent at least $k$, so the height and every parent increase together. If $k\le c$, no rows are inserted. A seam retains $h-1$ rows with parents at least $c$. If the donor supplies a suffix, the new height is its height, strictly below $c$; the donor parents already bound that height. Otherwise the new height is $h-1\le c$. This proves invariance through successive copies.

Start with **any** eligible standard representation. Lift a source deletion by trimming back to the previous representative. In the positive ordinary case let $h$ be the last height, $c\ge h$ its last parent, $\ell=m-c$ the logical stride, $r=f_c$, and $d=f_m-r$ the physical stride. Trim the control representative to its first segment with label at least $f_{h-1}$, necessarily pointing to $r$. Put $\delta=f_{h-2}$ when $h\ge2$ and $-1$ otherwise. All preceding labels are at most $\delta$ because labels belong to the representative table. Lower the endpoint to $T_\delta O$ by Section 3 and take the source's positive index $n$ at the outer level.

The seam retains the low rows through $h-1$. At equality with the preceding endpoint the control segment drops out and those rows were already covered. Starting at row $h$, the imported segments are exactly the donor labels above $\delta$. Low parents are at least $r$ and donor parents are below $r$. A one-segment control still keeps its low segment since $T_\delta>0$. Thus the new first parent is the preceding representative. The seam labels are below $r$ and obey the same thresholds in later copies. The temporary source control has height at most $c$, so no insertion takes place there. Its subsequent seams read the same donor suffix.

Keep $f_0,\ldots,f_{m-1}$, append the representatives $f_c+bd,\ldots,f_{m-1}+bd$ for copies $b=1,\ldots,n$, then trim after the final representative. Call the extended table $f'$. In a copied interior column the label $s$ increases by $bd$ precisely for $s\ge r$. Its first qualifying segment at each new row reads as follows.

| New row $i$ | New threshold $f'_{i-1}$ | Old row read |
|---|---|---|
| $i\le c$ | $f_{i-1}<r$ | $i$ |
| $c<i\le c+b\ell+1$ | Between $r$ and $r+bd$, inclusive | $c+1$ |
| $i>c+b\ell+1$ | $f_{i-b\ell-1}+bd$ | $i-b\ell$ |

The middle group selects exactly the old labels at least $r$. This implements the source insertion of $b\ell$ rows even when $d\ne\ell$. A source column lacking old row $c+1$ receives no insertion. First parents and all labels in the copied columns refer to entries in the new table, and the fixed star at column 1 survives because $r\ge f_1\ge2$. The result therefore represents precisely the source child with the invariant restored. Every nonzero source edge uses a nonempty target path.

## 6. From simulation to an order embedding

In SRD, the basic terms of a fixed term are nested literal column prefixes. A descendant of an extension of a prefix $P$ remains a proper extension until the path passes through $P$: only the last column changes, and width drops by at most one. Every extension can itself reach $P$ using `[0]`. Compare two finite paths from a common ancestor by induction on their total length. If their first children coincide, remove that step. Otherwise one child extends the other, say $P$. The path from the longer child either stays above $P$ and can return to $P$, or passes through $P$, where the remaining paths are shorter. Thus any two common-root source terms are comparable by descent; strict descent agrees with the source dictionary order.

For each source term $a$ strictly beneath `[0]` take the **least** eligible standard representation $e(a)<V$. Sections 4 and 5 give existence, and StepMS well-ordering gives a least representative. For $a<b$ lift a nonempty path $b\to a$ starting at $e(b)$. Its endpoint is an eligible representation of $a$ strictly below $e(b)$, so $e(a)<e(b)$. This yields one order embedding independent of the history used to reach each source term. The replay computes eligible representatives; finding the least representative is only used in the existence proof. The endpoint itself can receive the SRD top if tops are included.

The bounded replay builds seven distinct seeds ($m=2,\ldots,8$) and checks 115 source expansions. It carries out 75 of them using native steps for every right cut; the others use the right-cut lemma for some trims. The induction above applies to all source choices. [Replay against the two packaged expanders](../../tests/stepms_srd.cjs)

## 7. A strict bound from the other side

The upper embedding in Sections 1–6 uses neither ordinary TBMS nor any strength estimate for SRPD. For the sharper bracket use two earlier paper results about **ordinary TBMS**, of limit $\tau$, and the SRPD row-closure argument with its stated historical inputs. With $U=$ `()(1^(1))` and $X=$ `()(1^(1))(1)(3^(1))`, the bounds are

$$
 |U|_S=\tau,\qquad |X|_S<d_{28}<R\le |V|_S .
$$

The ordinary forest lemma used below allows right truncation at a representable row and finite-depth recursion on labels. The SRPD bound $\tau<d_5$ also follows independently from the archived whole-TBMS carrier below SRPD `1,2,4,8,4,2`: that carrier lies below a proper descendant of `SRPD.Top[5]`. [Ordinary TBMS forest and endpoint lemmas](../srpd-tbms/archive/output/tbms-e0mn-bridge-20260925/RECURSIVE-ENDPOINT-CLOSURE.zh-CN.md) · [Whole-TBMS carrier](../srpd-tbms/continuation/README.md) · [Path from the fifth SRPD seed](../../tests/srpd_tbms_bounds.cjs)

**Rank convention.** On standard StepMS the order position equals the native expansion-tree rank. The zero child is a right cut and each child is a right cut of the next. To see nesting, follow the open position in the copying rule: one more copy extends the rightmost list or its last endpoint. A segment retained by `fix` remains valid when its final endpoint increases; its parent differs from earlier parents. Thus the already retained shell stays a cut at each enclosing level. Section 1 then shows that positive steps preserve every proper legal right cut. Two paths from a common ancestor can be compared by induction on its well-founded rank. On the path from the longer first child, let the shorter first child be $P$. As long as the current term properly extends $P$ it can return to $P$. A first step that loses $P$ must be a zero step. Its output and $P$ are right cuts of the same tree, linearly ordered by the retained position, so that output is reachable from $P$. One can then use induction at $P$. Seeds are also nested legal cuts. Hence strict order on the standard domain agrees with nonempty finite descent.

**The first star.** Translate an ordinary standard TBMS forest by collecting consecutive rows with the same parent into segments. Translate the cumulative endpoints recursively, shifting each entire endpoint to the owner's next address so its references are internal. Induct on finite row depth. At a successor last height $\beta+1$, both rules keep the old shell below $\beta$, inherit the donor from $\beta$ up, and shift the intervening columns. An internal step at a limit endpoint changes the last cumulative height to its smaller value or to the previous endpoint when the segment vanishes; the ordinary row-truncation lemma realizes this by genuine descent. Conversely, to reach an ordinary truncation at $\gamma$, lower the independent endpoint toward $\gamma$ at a limit, or take a successor seam with `[1]` and trim its trailing copies. The new height is still at least $\gamma$; termination follows from descent in the ordinary finite-depth forest. These two directions identify the entire descendant families.

Direct calculation gives $U=\mathrm{Limit}[2][2]$, $U[0]=OO$, and $U[n+1]=B(U[n])$, where $B(t)$ is an empty root followed by one segment pointing to it with independent endpoint $t$ shifted two places. In the ordinary forest this is the constant-parent two-column construction. Its strictly increasing height operation sends the ordinary seed of depth $j$ to the seed of depth $j+1$. The iterates starting at height 2 lie between successive seeds since $1<2<\omega$, and hence are cofinal in ordinary TBMS. The rank convention above covers the full cut under $U$. Consequently $|U|_S=\tau$.

**Estimating $X$.** Let $P=U$, $\alpha=|P|_S$. Define $M_P(t)$ by appending an independent shifted copy of $t$ after $P$, replacing every *outer* empty column of that copy by a unit segment pointing to physical root 0. For words with independent outer segment endpoints, a step at a nonempty last column commutes with this marking. In a donor an added unit segment is filtered out at a positive cut; at cut zero it records exactly the empty logical seam. At an outer empty last column the marked word has a unit root segment. Its $n$th term is $n+1$ independent copies of $M_P(s)$ for $t=sO$. Independent concatenation adds native tree ranks: process the right block until it empties, using induction on its rank. Induction over the logical descendants when $M_P(t)$ is standard therefore gives

$$
 \rho(M_P(t))\le\alpha\,\omega^{\rho(t)}.
$$

For a nonzero standard $t$ of rank $\beta<R$, project $B(t)$ into an ordinary parent graph with row height $\beta$. Each independent endpoint in any descendant is replaced by its StepMS position. Relative comparisons of these endpoints agree under translation. Outer successor steps and deletions match the ordinary graph. An internal step makes a proper truncation of its last column, to the larger of the preceding endpoint and the lowered height. The ordinary graph's row-truncation lemma realizes it by nonempty descent. Thus $\rho(B(t))\le\sigma(\beta)$, the rank of the ordinary two-column constant-parent graph of height $\beta$. This projection only requires standardness of the logical endpoints. [Ordinary graph truncations and their hypotheses](../srpd-tbms/continuation/papers/output/y134259-owner-returns-20260928/ORDINARY-PORT-LIFT-FINITE-CARRIER.zh-CN.md)

Let $\kappa=\Gamma_{I_5}$ from the SRPD finite row-closure theorem. Its formulas (13)–(15) give $\tau<d_5\le\kappa<d_{28}$, $\omega^\kappa=\kappa$, and $\sigma(\beta)<\kappa$ for every $\beta<\kappa$. The last implication uses the theorem for a finite-width graph of row height $\beta$. The same $\kappa$ works for every fundamental index. [Finite row-closure theorem, including its historical assumptions](../srpd-tbms/continuation/papers/output/srpd-limit-y-lower-20261001/UNIFORM-SEALED-DEPTH-CARRIER.zh-CN.md)

Specifically `V[1][1][1][0][0][0][1][1][1]` reaches $X$. In its last endpoint the control reads physical root zero. Writing $x_n=X[n]$, this gives $x_0=P(1)O$ and $x_{n+1}=M_P(B(x_n))$. The unit root edge after $P$ produces arbitrarily many independent copies of $P$, hence $|x_0|_S=\alpha\omega+1<\kappa$. If $|x_n|_S=\beta<\kappa$, the bounds above give $|x_{n+1}|_S\le\alpha\omega^{\sigma(\beta)}<\kappa$. Taking the supremum of the child ranks plus one proves $|X|_S\le\kappa<d_{28}$. Since `SRPD.Top[28]` is a strict descendant of the SRD top, $d_{28}<R$.

The open endpoint question can equivalently be phrased as follows: $R=|V|_S$ exactly when for every $m\ge1$ some $d_j$ strictly bounds the **entire** cut $|Q_m|_S$. This follows from cofinality of $V[m-1]=Q_m$ and of the SRD seeds. The representation of the SRD seeds in Section 4 proves the other direction of comparison and already permits equality.

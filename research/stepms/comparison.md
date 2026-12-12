# The limits of StepMS, BBMS and BTBMS · [中文版](comparison.zh-CN.md)

For the default fundamental sequences, let $S,B,T$ be the finite terms reachable from the respective limits of StepMS, Branching BMS and BTBMS. Order each by its native comparator. The order type excludes the external limit symbol. We prove

$$
\lim(\mathrm{StepMS})\le\lim(\mathrm{BBMS})=\lim(\mathrm{BTBMS}).
$$

The proof uses the well-ordering and standard-tree properties of BTBMS. It gives three order embeddings on the reachable domains. Whether the first inequality is strict remains open. The embeddings are paper arguments. [StepMS rules](../../notations/StepMS/definition.md) · [BBMS default kernel](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/BM-like/BBM.ts) · [BTBMS default kernel](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/BM-like/BTBM.ts) · [BTBMS proof inputs and attribution to @Asheep233](../blbms/btbms-cut.md)

## 1. An encoding from BBMS to BTBMS

A head is $(p,H)$, with parent address $p$ and a height $H$ consisting of a list of columns. A column is a list of heads. Addresses start at zero. In a height owned by column $a$, column $i$ has address $t=a+1+i$. Give the outermost list the virtual owner $-1$. Write $d_a=(a,\varnothing)$ for a bare head and $D_a=[d_a]$ for its one-head column. Define $E=F_{-1}$ recursively.

1. At address $t$ replace each original head $(p,H)$ by $(p,F_t(H))$, in place.
2. In an internal list with owner $a$, prefix a column with $d_a$ if it is empty or its first parent is below $a$.
3. If every original column of an internal list is empty, append one more $D_a$ to the list. This includes a list of length zero.

The added column never moves a data address. Every original head now has positive height, and every inserted head has zero height. For example, `(0)(1^(0))` maps to `(0)(1^(2)(2))`. A low first parent needs a different correction: `(0)(1^(1))` maps to `(0)(1^(2,1^(3)))`.

**Comparison lemma.** The encoding preserves and reflects both raw tree comparison and comparison of heights at possibly different owners $u,v$. In the latter comparison the key of a parent is $(0,p)$ for $p<u$ and $(1,p-u)$ otherwise, with the base fixed throughout the height. At aligned positions the direct owners have the same offset from their respective bases. The two sides therefore insert the same marked key at the same first-parent threshold. An empty column maps to $D_a$. A nonempty column starting below $a$ has a genuine head after that prefix. One starting at $a$ has a positive first height. One starting above $a$ already wins on the parent field. This covers the first different column. For a proper prefix the only extra case is a run of $k$ empty columns: if it fills both lists both lengths increase by one, and if the other list continues with a genuine column that column exceeds $D_a$. Induction through heights proves the lemma. Moving a complete height and its owner together also commutes with $F$ under the copy shift $p\mapsto p+jL$ for $p\ge r$, leaving smaller addresses fixed.

## 2. Operations on standard BTBMS trees

Internal columns are nonempty, their first parent is at least their owner, and parents in a column are nonincreasing. For a reference $t\to r$, intermediate columns $r<v<t$ on its visible path have first parent at least $r$. Indeed the first parent lies on the preceding column's first-parent chain, and later parents are obtained by continuing a query from an earlier parent. Induction on address makes each query edge an ancestor relation on an earlier first-parent chain. An intermediate first parent below $r$ would already have lost $r$ from the chain. A separate owner-return condition (CondS) says that a head returning to an enclosing column has smaller marked height than the head that encloses it there. Positive ordinary steps are defined on standard inputs and decrease. These facts apply to reachable trees. [Standard conditions and parent chains](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Plan/Spine.lean) · [BTBMS proof interface](../blbms/btbms-cut.md)

A right cut keeps a prefix of a list and may recursively shorten its last retained column, the last retained head and its height. A cut satisfying the internal nonempty/first-parent condition is reachable. An ordinary `[1]` retains the query prefix at the control column. A special `[1]` leaves at least one copy of the enclosing head with its last unit column removed. A legal cut ending inside that unit must either retain it in full or finish before it. Deleting an outer empty column likewise preserves every proper cut. Hence repeated `[1]` retains the desired cut until it is reached, by strict descent and well-foundedness. One may prefer `[0]` whenever it also retains the cut.

At the final retained internal column one can also finish with $D_a$. Trim to its bare first parent $p$. If $p>a$, an ordinary `[1]` with empty query copies the earlier internal root column, whose first parent satisfies $a\le p'<p$. Trim and repeat. The natural parent address decreases to $a$.

## 3. Standardness of the BBMS encoding

Suppose $E(x)$ has been reached. Both kernels delete a final outer empty column. In the BBMS special case the active height ends in an empty column. By definition $F_a(P\,^\frown[\varnothing])=F_a(P)\,^\frown[D_a]$, which triggers the BTBMS special case. Both repeat the same shortened head. If the source column had one head and acquired a leading guard, use target index $n+1$; otherwise use $n$. These choices compensate for the kernels' extra copy in a one-head column.

For the ordinary case write the control column at $t$ as $Q$ followed by $(r,\varnothing)$, let $o$ be its owner, and set $L=t-r$. In the image the last head is $(r,[D_t])$. Use a special step to leave one bare $r$, except when $Q$ is empty and $r=o$, when we leave two. To leave $k$ copies use index $k-1$ in a one-head column and $k$ otherwise. Call the result $U$. It takes the ordinary branch even in the exceptional case. Perform $U[n+1]_T$.

In both kernels the ordinary scan compares the donor and query keys from the left. It advances the donor when its key is at most the query key, and advances the query when the donor key is at least the query key. At equality it advances both. The following cases explain both the scan and the first head of the copy seam.

| Source control prefix | Effect in the target |
|---|---|
| $Q$ nonempty | Leading zeros clear against genuine positive keys. The relative comparison lemma aligns all genuine comparisons. The first seam parent comes from $Q$ and is at least $r$. A leading guard, when present across layers, moves with its owner. |
| $Q$ empty and $r>o$ | The root is in the same list. An empty query copies the entire donor and its guard, if present. |
| $Q$ empty and $r\le o$ | The query contains precisely one synthetic zero. It consumes a leading donor guard if present and leaves every genuine head. This zero remains in the low prefix and provides exactly the new owner's guard, since donated parents are below $r$. |

If the donor encloses the control, preparation lowered the key of its last genuine head. The earlier donor heads are unchanged. Should the cursor reach this last head with queries remaining, positive ordinary totality of the standard term $U$ prevents it from passing the last head: the ancestor branch would report an error. All remaining queries must therefore be strictly smaller. Restoring the original larger key leaves the cursor in place. This also proves definedness of the corresponding source step.

In copy $j$ the seam has address $r+jL=t+(j-1)L$. The low prefix moves by the $(j-1)$-shift, the donor by the $j$-shift. In a change of layer, a sibling strictly between $r$ and $t$ had first parent at least $r$ by the span condition. Since its former owner was below $r$, that first head was genuine. It moves to at least $r+jL$, above its new owner. No extra guard is needed there.

For completeness, leave the replaced control position as an open list and postpone rule 3 only in that list. Every outer list on the open path already contains a genuine head. Each ordinary copy writes the seam, its closed siblings, and one remaining open position. In the sibling case this is at the end of the replacement or inside the last copied sibling. In the ancestor case it is in the last retained donor head. The preparations at the old control lie precisely at the replaced position. The scan and the shifts just proved therefore identify the written parts by induction through the $n$ copies. On closing, a right cut suffices unless the final internal list has become all empty. It then needs an extra $D_a$. The $(n+1)$st target copy starts with a column at this exact position. Reduce it to $D_a$ by Section 2 and finish there. This works also at $n=0$.

Thus each nonzero source step has a nonempty target path to its encoded child. Directly $E(B_0)=T_0$ and $E(B_h)=T_{h+1}$ for $h\ge1$, where $B_h,T_h$ are the respective `Limit[h]`. Induction on finite source paths gives $B\hookrightarrow T$, strict descent and well-ordering for $B$.

## 4. The reverse embedding and equality

In BBMS a right cut may leave an internal column empty. Every proper right cut of a standard term is reachable: ordinary `[1]` retains the query shell, special `[1]` retains at least one shortened head, and deleting the outer empty column retains every proper cut. Repeat, using the well-foundedness just proved.

The raw seeds are identical. On a standard BTBMS tree the internal nonempty-column condition excludes BBMS's special trigger. Ordinary and successor BTBMS steps therefore run unchanged in BBMS. For a BTBMS special step first right-cut its triggering single bare-owner column to an empty column, keeping the enclosing head, then take the BBMS special step with the original index. The result is exactly the required BTBMS child. This proves standardness in BBMS for the identity map on BTBMS trees. The two comparators agree on these trees, so $T\hookrightarrow B$. Embeddings in both directions between well-orders give the equality of order types.

## 5. StepMS embeds in BBMS

Let $O$ be the one-empty-column word. Define $G$ by retaining the order, positions and parents of all StepMS segments. Replace every positive all-empty endpoint $O^k$ by the BBMS height $O^{k-1}$. Recurse on every other endpoint and retain all outer columns. For an auxiliary raw encoding $\Phi$, retain all StepMS columns and apply only the leading-guard rule of Section 1. Then $E(G(x))=\Phi(x)$, also for marked heights at their respective owners. On a StepMS column with strictly decreasing parents the two-cursor comparator compares successive (parent, endpoint) pairs lexicographically: the side whose interval ends first next reads a smaller parent or ends. Section 1's guard argument now applies to $\Phi$. The identity and the comparison lemma for $E$ prove strict order preservation and reflection for $G$, including relative comparisons of positive endpoints.

Inductively suppose $G(x)$ is BBMS standard. If the outer last column is empty both sides delete it. Otherwise let the active column at $t$ end in $(r,\rho O)$, and let $b$ be the preceding endpoint, or the empty word. Since $O$ adds the smallest possible column, $b\le\rho$. At $n=0$ delete the control column and make the right cuts described below. For $n>0$ prepare an ordinary BBMS control head.

- If $\rho>b$, the encoded last height ends in an empty column and shortens to the endpoint encoding of $\rho$. Use the special step to keep two copies of the shortened head, with index 1 in a one-head column or 2 otherwise. Trim the last to bare.
- If $\rho=b$, trim the last head to bare immediately. BBMS permits a bare ordinary control even when it alone points to the owner.

Now take ordinary index $n$. At $\rho=0$ the query is empty and retains the entire donor. Otherwise its last key is the encoding of $\rho$, and the keys increase. Against the increasing keys of the complete donor heads the two-cursor scan therefore keeps exactly the suffix with original endpoint above $\rho$. This includes $\rho=O$, whose encoded key is zero. If the donor encloses the control, its last head needs separate treatment. Before preparation $E(G(x))=\Phi(x)$ is standard by Section 3 and the induction hypothesis. CondS puts that enclosing head strictly above the returning head, hence above the cut. After preparation all preceding donor heads are unchanged; BBMS positive totality on the prepared standard tree prevents the scan from passing the enclosing head. Both kernels keep the same open position.

The seam applies the $(j-1)$-shift to the low part and the $j$-shift to the donor. The low parents are at least $r$, and the donated parents are below $r$, so no equal-parent merge occurs across the seam. The relative order of complete endpoints is preserved there: internal pointers retain their offsets, donor external pointers lie below $r$, and formerly external low-side pointers in $[r,t)$ remain external above those donor pointers. Pointers below $r$ stay fixed. Copying closed heights commutes with removing one column from all-empty endpoints. Induction through the single open position in successive copies therefore identifies all closed columns.

All retained pointers are legal on the new visible path: complete columns and their owners undergo the same shift, the inherited seam parents are earlier than the donor, and an open enclosing parent is earlier than its original column. Inside each part the shifts are increasing; at the join the low and donor parents strictly separate. Normalization retains only positive endpoints in increasing order. This proves legality of the new StepMS term in the same induction.

At the end, StepMS `fix` can discard a final segment whose newly closed endpoint no longer reaches above the preceding one. All affected segments lie along the same rightmost branch; removing the outermost discarded segment trims away everything below it. A surviving positive endpoint that has become all empty now needs one fewer empty column, another right cut. No further such adjustment is needed above a surviving genuine head. These are legal BBMS cuts, including for the zero-index deletion. Thus we reach precisely $G(x[n])$. The positive case took a genuine ordinary step, and deletion in the zero or successor case is strict. The deepest endpoint of each positive StepMS seed is $O$, so $G(S_h)=B_h$ for every $h$, including the common zeroth seed. This completes the standard-domain induction and the proof of the inequality. In particular every nonzero StepMS expansion strictly descends. Cofinality of seed images leaves the reverse inequality open.

Combining the result with the previously located strict BLBMS cut also gives $\lim(\mathrm{StepMS})<\lim(\mathrm{BLBMS})$. [BLBMS cut theorem](../blbms/btbms-cut.md)

# Well-ordering of WBM and the upper bound at each level · [中文版](upper.zh-CN.md)

[Overview](../../../research/wbm/README.md) · [Rules](../../../notations/WBM/definition.md) · [Ordinary matrices](matrix.md) · [Lower bound](lower.md) · [Lean project](../../../lean/WBM/README.md)

Write $Z_{K+1}$ for classical finite-order arithmetic through type $K$. Type 0 consists of the natural numbers and type $i+1$ consists of sets of type $i$ objects. Use arithmetic, extensionality, number induction and full comprehension at each positive type, allowing parameters and quantification of all the available types. No higher-order choice is required. For ordinary finite derivations put

$$
 |T|_{\rm WO}=\sup\{\operatorname{ot}(R):
 R\text{ is a primitive recursive linear order and }T\vdash\mathrm{WO}(R)\}.
$$

Allow primitive recursive subdomains. Let $Z_\omega$ be the union of these finite-order theories. The position $|A|$ of a term is the order type of its strict initial segment.

**Upper bound.** For $K\ge2$,

$$
                       |S_{K+2}|\le |Z_{K+1}|_{\rm WO}.
$$

For each fixed natural number $N$ we give a $Z_{K+1}$ proof of well-foundedness of the expansion tree of $T_{K,N}=S_{K+2}[N]$. At its highest colour $K$, available row counts never exceed $N$. Ordinary copies reduce the count, returns restore an old count, and new triangles with unbounded counts have lower colour. This is a family of proofs indexed externally by $N$.

## 1. The control record of one column

Fix a positive colour $d$ and temporarily ignore parent lists. A control record $A$ contains its row count $q_A$, the positions on its base chain, the marks there and all raw links $B\xrightarrow{M}A$. Each source $B$ is itself a record of this kind. The empty record has height zero, no positions, no marks and no links. At every position there are $d$ levels. Shared history may be copied out, since every source is earlier and the resulting record is finite. Global column addresses may be retained with gaps.

Define the set $T(A)$ of tokens $(k,p,v;B,u)$. The principal position $p$ is at level $k+1$, where $0\le k<d$. The argument positions $v,u$ are at level $k$. At $k=0$ the argument has a unique dummy value and needs no physical position.

1. For each mark $p$ in $A$ and each argument $v$ include $(k,p,v;A,v)$.
2. Given a raw link $C\xrightarrow{M}A$ and $(k,e,z;B,u)\in T(C)$, include $(k,p,v;B,u)$ if both $(k+1,e,p)$ and $(k,z,v)$ are in $M$. At level 0 omit the second pair.

Call tokens from clause 2 incoming. Recursion on the sources computes precisely all simultaneous transports on one path. When the incoming principal position $p$ is a mark in $A$, permit a link from $B$ with the identity on the base prefix strictly before $p$ and the argument pair $(k,u,v)$, omitting that pair at $k=0$. In the actual rule the initial mark must itself be $p$. The proof also allows a different initial mark, keeping only identity pairs defined at both ends. Raw links are permitted as well.

### The one-column relation

Suppose $q_A=h$. Choose $c<h$ and let $A^-$ be the record obtained by lowering only its row count to $c$. Give $A$ the following children by purely syntactic rules.

* Take $A^-$ itself, or grow from it finitely many times. Each growth retains positions, marks and raw links, adds a marked position and adds the identity raw link from the preceding record. Every new height must be less than $h$.
* Given a permitted link $B\xrightarrow{M}A$ with $q_B>c$, keep the height, positions, marks and raw links of $B$ and add an unmarked position $y$. Pick a position $z$ in $A$ and add the raw link with table
  $$
         A^-\ \longrightarrow\ B',
         \qquad M^{-1}\cup\{(l,z,y):1\le l\le d\}.
  $$
  This $B'$ is a child.

The new link can use a subtable of the indicated pairs. All old links of the record being extended are retained. New positions are strictly later than its existing positions and may skip irrelevant physical addresses. Write $G(A)$ for the absence of an infinite chain of children starting at $A$. It quantifies only over numbers and sets of numbers. All local records and checks have finite codes.

## 2. Semantics of a column

A return may restore a $q_B$ far larger than $h$. We therefore prepare a property saying that even after adding a new link from a low record, the restored record remains safe. Its own recursion consults only smaller row counts and needs no interpretation of the old marks.

Let $\mathcal V_0$ be a singleton. A value in $\mathcal V_{k+1}$ maps a value of $\mathcal V_k$ to a set of finite data codes $(B,u)$. A valuation $\alpha$ of $A$ gives each position $i$ a value $\alpha_l(i)\in\mathcal V_l$ at every level $l$. A token is true when

$$
                       (B,u)\in\alpha_{k+1}(p)(\alpha_k(v)).
$$

Write $\operatorname{Tr}(A,\alpha)$ when all tokens in $T(A)$ are true. This uses only the finite token set and the given valuation.

### 2.1 Define extension safety first

Define $\Gamma(B,\beta)$ by the following universal condition. Extend $B$ by an unmarked position with arbitrary values at each level and keep the old values to obtain $\beta'$. Retain the height. One new raw link from $C$ to the extended record $D$ is allowed, with table $L$, where $q_C<q_B$ and for some valuation $\xi$ one has

$$
 \Gamma(C,\xi),\qquad \operatorname{Tr}(C,\xi),\qquad
 (l,i,j)\in L\ \Longrightarrow\ \xi_l(i)=\beta'_l(j).
$$

Every such $D$ must satisfy $G(D)$. The recursive occurrence of $\Gamma$ refers exclusively to the new source. Neither old links nor marks are tested. There is no call to $\Gamma(D,\beta')$. Thus the recursion is on $q_B$.

More generally call a link $C\xrightarrow{L}D$ valid for a target valuation $\eta$ if there is a $\xi$ satisfying the three conditions above with $\eta$ in place of $\beta'$. Validity alone does not compare heights. The extension test imposes the additional height restriction on its new link.

### 2.2 Coding the condition in the stated theory

A member of $\mathcal V_1$ is a set of numbers. At the next level represent a value by the set of tagged inputs $(n,X)$ such that $n$ belongs to its output on $X$. Natural numbers can be paired with objects of level $l$ within the same level. At level 0 use numerical pairing. At a successor level tag all elements of the old set with 0 and add a fixed element tagged with $n+1$. Extensionality makes this injective. Use normalized graphs for the functions. Similar tags encode a family of type-$d$ values as one type-$d$ object. Lift lower values using singletons and put the position, level and record numbers in the tags. Finite choice here can be proved by number induction.

* For $d<K$, a triple $(q,B,\beta)$ has a type-$d$ code. Comprehension at type $d+1$ collects the table of $\Gamma$. Obtain initial tables of any finite length by induction on the number of rows. The next row only reads the preceding table. Uniqueness row by row gives compatibility, so comprehension for existence of a sufficiently long correct initial table containing the given entry gives a single table for all row counts.
* For $d=K$, restrict records and all their sources to counts at most $N$. Expand the definition as a finite formula. Write $\mathcal B(D)$ for the formula in section 2.1 using predicate $D$ in the single lower call. Set $D_0$ to truth and $D_{i+1}=\mathcal B(D_i)$. Adjacent formulas $D_i,D_{i+1}$ agree for $q<i$ by induction from the empty range, since each call lowers $q$. Thus $D_{N+1}$ satisfies the full equation at $q\le N$. We use it as a formula and need no set of type $K+1$.

The following argument applies to either representation. The first one allows unbounded fresh lower triangles.

### 2.3 Interpret marks afterwards

Call $A,\alpha$ correct if all its raw links are valid and every mark $p$ satisfies at each level

$$
 \begin{aligned}
 (B,u)\in\alpha_{k+1}(p)(X)
 \quad\Longleftrightarrow\quad
 \exists\beta\ \big[&
    \Gamma(B,\beta)\ \land\ \beta_k(u)=X\\
    &{}\land\ \forall i<p\ \forall l\le d\
                        \big(\beta_l(i)=\alpha_l(i)\big)\big].
 \end{aligned}
$$

Use total assignments on numerical addresses, including gaps, so the displayed condition makes sense even when a source has fewer positions. The same tagging construction encodes a countable list of values at a fixed level. Only values at actual positions enter the tables. On adjoining a position, keep all earlier values, including the values in gaps. Later irrelevant entries can have fixed default values. At $k=0$ the argument equality is automatic. Quantification over coded records and positions in tokens is restricted to the admissible range.

The right side uses only earlier positions and the already defined $\Gamma$. Different levels at the new position do not define each other. Full comprehension supplies all values at the new mark. The equation does not mention the present height of $A$. Lowering it preserves correctness, and extending the record preserves all old mark equations.

## 3. Why returns are safe

For correct $A,\alpha$, every incoming token is true. The last raw link of its path is valid, so a single source assignment verifies the source token and matches both principal and argument positions. Substitution gives the assertion.

For each permitted link $B\xrightarrow{M}A$ there is consequently a valuation $\beta$ satisfying

$$
   \Gamma(B,\beta),\qquad
   (l,i,j)\in M\ \Longrightarrow\ \beta_l(i)=\alpha_l(j). \tag{1}
$$

For raw links use validity. For derived links apply the mark equation to the true incoming token. The prefix and argument then share one existential witness. We do not require this $\beta$ to be correct or even to verify $\operatorname{Tr}(B,\beta)$.

By induction on height $h$, prove in the indicated order, simultaneously for **all** correct $A,\alpha$ at that height,

$$
                G(A),\qquad \Gamma(A,\alpha),\qquad
                 \operatorname{Tr}(A,\alpha). \tag{2}
$$

**First assertion.** At height 0 there is no child. For $c<h$ the clipped record $A^-$ with its old valuation is correct, so the entire induction conclusion applies. On growing from any such column, (2) at its height makes the identity link valid. Give the new mark its values by section 2.3. The new record is correct and still below $h$. Induction on the finite growth sequence gives $G$ for these children.

For a return take the $\beta$ of (1) and give position $y$ value $\alpha_l(z)$ at each level $l$. The inverse pairs match by (1), the carried pairs by construction. The source $A^-$ has height $c<q_B$ and already has $\Gamma$ and $\operatorname{Tr}$. Thus the new link satisfies precisely the test in $\Gamma(B,\beta)$, giving $G(B')$. This uses the condition supplied by (1) and works even for $q_B>h$.

**Second assertion.** Consider any extension tested by $\Gamma(A,\alpha)$. All old assignments are preserved, the old links remain valid and the old mark equations hold. The new link is valid by hypothesis and the new position is unmarked. Hence this extension is itself correct at height $h$. The first assertion just proved at that height gives $G$ for it.

**Third assertion.** Incoming tokens were handled above. For a local token use $B=A,\beta=\alpha$ in the mark equation, with the second assertion providing $\Gamma$.

The empty record therefore has (2). A triangle starting at the empty record and growing by identity links and new marks can be assigned correct values at each column, so each column has $G$. When constructing such initial valuations after the proof of (2), successive heights may increase.

## 4. From one column to an entire replacement

A column with $q\ge2$ is active. Regard each occurrence as an individual consumed when its last position is rewritten. The newly written occurrences are its successors, and the old prefix remains unchanged.

1. Every new active column of the same colour as a consumed active column is a child in section 1. The first seam retains at least one parent and exactly $q-1$ available rows. Subsequent ordinary columns grow in order, possibly with still fewer rows. Their base pointers skip other colours and returns. Each return uses its original $B$ and the one clipped $A^-$, with $q_B\ge q>q-1$.
2. Consuming a passive column creates no same-colour active columns. Its projection onto this colour's parent lists is ordinary matrix copying with other colours read as blanks.
3. The fresh lower columns at each fixed offset make a triangle from the empty control record. Their bases never import older lower-colour records. Thus each fresh root has $G$.

Suppose an infinite expansion exists. Take the largest positive colour $d$ consumed infinitely often and start after all higher colours cease to be consumed. If there is no such positive colour, only deletions remain, an impossibility. Active columns of colour $d$ now have no new external source. Each consumed active column produces finitely many active children of this colour. Infinitely many such consumptions from finitely many initial individuals yield an infinite branch in this finitely branching forest. At each stage take the first root or child with infinitely many descendants. For a given infinite run this uses only arithmetical comprehension. The initial individuals have $G$ by their finite ancestry, contradicting the branch.

Eventually every remaining consumption at $d$ is passive. Keep the matrix projection at $d$ and trim all trailing blanks from other colours. Lower-colour steps preserve this projection. Each consumption at $d$ copies, deletes or copies and trims. The [arbitrary finite parent table theorem](matrix.md) rules out infinitely many such changes. Its uniform $Z_3$ argument applies for every $K\ge2$.

## 5. From expansion trees to order types

Take the tree of finite histories from the given initial term with edge labels the indices used, stopping at the empty word. History verification is primitive recursive. Each step of the [definition](../../../notations/WBM/definition.md) uses only finite tables with explicit bounds. Order the histories by Kleene–Brouwer order, proper descendants first and smaller indices first at a fork. In an infinite descending sequence, after each stabilized prefix there is eventually a next digit. It can decrease only finitely often and hence stabilizes. Arithmetical comprehension forms the branch of stabilized digits. Thus the theory proves well-ordering of this primitive recursive order.

Externally the [prefix and countdown theorem](../../../notations/WBM/regularity.md) identifies strict comparison with nonempty reachability. An infinite strict descent would yield an infinite expansion by concatenating paths of least code. Every segment under $T_{K,N}$ is therefore well-ordered and its position is the tree rank of the root. The position of each node in the Kleene–Brouwer order exceeds those of its children. In particular

$$
 |T_{K,N}|+1\le\operatorname{ot}(\mathrm{KB}_{K,N})\le|Z_{K+1}|_{\rm WO}.
$$

Taking the supremum over $N$ gives the upper bound. Every ordinary standard word lies in one such segment, with a larger $K$ if necessary. Hence the whole standard domain is well-ordered.

The [Lean project](../../../lean/WBM/README.md) proves the semantic assertions for a single column and combines active stacks and passive matrices lexicographically. It then derives `WBM.strict_well_order` and `WBM.digit_wellFounded` for the deterministic mathematical expansion. The coding in finite-order arithmetic and the order-type comparison are separate mathematical arguments.

## 6. Equivalence of the two conventions for provable order types

The [BMS equality](https://github.com/apgoucher/z2_eq_bm4) and [finite-row comparison](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/FORESTS.md) allow an arithmetic formula $\varphi$ defining a recursive order on the standard numbers and ask for a derivation of its minimum principle. The primitive recursive convention used here yields the same supremum over the usual base with arithmetic comprehension and number induction.

One direction is immediate. If a presentation on all naturals is needed, append the complement of the primitive recursive domain on the right in natural order, preserving provable well-ordering without decreasing type. For the converse, fix $\varphi$ and a standard algorithm for its comparison. Let $\theta$ be the true arithmetic sentence saying that the algorithm always halts and agrees with $\varphi$. The theory need not prove $\theta$.

Put $\theta$ in prenex form. Use a function for each existential number variable, with arguments the preceding universal variables. Form a tree of simultaneous finite approximations to these functions. At length $l$ check all instances with inputs below $l$ whose required function addresses are also below $l$. Verification of the fixed quantifier-free matrix is primitive recursive. Any branch implies $\theta$ in the theory. In the standard model a true branch exists by successively choosing the least witnesses satisfying the remaining formula.

Record at the same time a finite strict descent and the finite halting traces for its comparisons. Take the Kleene–Brouwer order of the resulting product tree. In the theory an infinite branch would imply both $\theta$ and a descending sequence for $\varphi$, contrary to the minimum principle. Section 5 gives provable well-ordering of this primitive recursive order. Externally fix a true branch of the witness tree and the deterministic computation traces. Every finite descent in the original order lifts to a node of the product tree, preserving extension. The root rank is at least the original order type. Taking suprema proves equivalence.

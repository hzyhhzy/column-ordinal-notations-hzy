# A linear change of input suffices for comparison with FGH · [中文版](uniform.zh-CN.md)

[Growth argument](growth.md) · [Upper bound](../../proofs/paper/wbm/upper.md) · [Lower bound](../../proofs/paper/wbm/lower.md)

Dominating each **fixed** $F_A$ does not imply domination of $F_{S[n]}(n)$. In the latter expression the start term varies with the input. We must control the cost of the proof as $n$ increases. We use two repeated finite derivations, one adding a row count at a time and the other adding a type at a time.

## 1. Quantities to control

Use the [growth argument](growth.md) with natural deduction retaining cuts, so implications can serve as lemmas. Consider a proof of $\exists t\,H(n,t)$ for a given number $n$, with $H$ a fixed primitive recursive predicate. Suppose the following conditions hold.

* The proof tree has height $h$. Each formula has logical depth at most $r$.
* Number terms use variables, zero and successor. Ground numerals come from $\bar 0,\ldots,\bar n$. Successor strings above a variable have a common constant bound. Arithmetic uses a fixed finite set of relations and proved lemmas.
* Logical definitions are expanded, using the membership language without positive-type equality. Section 2 explains the translation.

Then the maximum rank $a$ and initial local allowance $g$ required by the simulation satisfy

$$
                      a\le c_0(r+1),\qquad g\le c_1(h+1).
$$

The constants depend only on the fixed rules. The first bound follows by structural induction on formulas. Atoms have rank zero. Each implication or quantifier adds a bounded number of command levels. The auxiliary types for numerals and induction are fixed. A receiver adds one, a declaration two. The level of a bound name does not affect this count.

For the second bound use induction on the proof tree. Allocating a closure requires enough allowance for both the rest of the current code and the code at entry. Thus one plus the **maximum** of their requirements suffices. A call restores a saved local environment. In implication elimination the receiver of the function is created first. In its body we create the receiver of the argument. The two subderivations sit in separate execution branches, so the maximum plus two allocations suffices. Other logical rules also add only a bounded number of allocations, zeros, packings, declarations and numeral constructions per inference. Comprehension creates two conversions without executing a proof of its defining body. The iterator for induction is a fixed fragment. A ground numeral is available in the initial captures. Successors above a variable are allocated individually. Each inference level therefore adds at most a constant allowance.

If $h,r\le c(n+1)$ and the highest type level is at most $c(n+1)$, take a sufficiently large constant $C$. A triangle of $C(n+1)$ nonempty columns has room for all ground numerals and sufficient rows. By [Section 5.1 of the growth argument](growth.md), we need only

$$
          C(n+1)\ge\max(a+3+g_*+n+1,\ a+3+g).
$$

At the external top also require its colour $C(n+1)-2$ to be at least the required type level. We need no linear bound on the total number of symbols in the proofs.

## 2. Repeating a fixed derivation

A proof template here is a fixed finite derivation admitting predicate letters as parameters. Substitute formulas for the parameters, avoiding capture, with the same underlying derivation tree. Rename variables at quantifiers and comprehension. Substitute long formulas only on variables. If a parameter was applied to a compound number term, first use a new variable and an equality condition for that application. This is done once in the fixed template.

If every stage $i+1$ predicate is obtained from a fixed formula by substituting stage $i$ predicates, its logical depth increases by at most a constant. A root-to-leaf path through a substituted formula enters just one occurrence. Multiple occurrences can increase the total size. If each stage uses a fixed derivation from the previous conclusion as premise, height likewise increases by at most a constant. Implication introduction and elimination allow us to retain cuts throughout.

For terms, use new variables to store intermediates in the templates. In particular use the condition $u'=su$ and pass only $u'$ on to later predicates. Write stage numbers as $\bar i$ or use variables with $u_0=0,u_{i+1}=su_i$, discharging these assumptions successively at the end with given ground numerals and true equations. This prevents arbitrary term depth from accumulating on free number variables as definitions expand. For $n$ stages, ground numerals up to $n$ suffice. A fixed number of further successors can be charged to Section 1's constants.

To account for positive-type extensionality, first work with extensionality and equality, then apply the [membership translation in Section 1.1](../../proofs/paper/wbm/lower.md). At highest type $j$ expanding an extensional equality or membership adds $O(j+1)$ to depth, since the replacements occur at the original atoms. The proofs of equivalence and substitution in the two positions use fixed steps of transitivity and representative choice from the preceding type. With cuts their heights are $O(j+1)$. Prove invariance of a translated formula by induction on the original formula. Along each branch add a constant at each connective and finish with atomic substitution. Deriving a translated comprehension instance from primitive comprehension requires one such branch.

More explicitly, write the proof with equality axioms, extensionality, universal instantiation, comprehension and induction as needed, locating equality substitution and other long formula axioms at leaves. Replacing a rule by the corresponding axiom and implication elimination increases height by a constant without substituting the original premise into the internal proof of the axiom. Equality substitution axioms can also be restricted to atoms. Logical rules and numerical substitution are preserved under membership translation. Supply the extra derivations of translated axioms independently at leaves, adding the maximum of their heights. Induction instances use one number-set comprehension and membership induction. The resulting height and formula depth are both $O(h+r+j+1)$, with uniform constants in a fixed family of templates.

## 3. Certificates for FGH recursion

For a start term $A$ use the tree of actual histories of fundamental-sequence steps. A certificate for $F_B(u)$ at an ordinary term $B$ is a finite ordered tree recording the term, input and answer. An empty-word node checks $u+1$. A successor node checks $u+1$ iterations with each input equal to the preceding output. A limit node checks one call at $B[u]$. Each child must itself have a complete certificate. Coding finite trees and the required single steps by natural numbers gives a primitive recursive verification predicate independent of the size of the start term. Induction gives uniqueness of the answer of a valid certificate.

Given well-ordering of the Kleene–Brouwer order on the histories from $A$, prove along this order in the theory that the endpoint of each history has a certificate for every input. Recursive calls are at strict extensions. For a successor use additional number induction on the iteration count, extending a finite record one step at a time. No infinite choice of witnesses is required. Add arbitrary padding to the certificate code. A fixed primitive recursive predicate $H(n,t)$ can now check that $t$ records the specified $F_A(n)$ and

$$
                         t\ge n+2F_A(n)+1 .
$$

In the applications below the start term $A$ is determined by a primitive recursive algorithm from $n$. All the verification, number induction, padding and determinism arguments use fixed finite derivations.

## 4. Fixed colour and increasing row count

Fix $K\ge2$ and put $S=S_{K+2}$, $A=T_{K,n}=S[n]$. Take the formula operator $\mathcal B$ of [Section 2.2 of the upper bound](../../proofs/paper/wbm/upper.md). It calls its predicate parameter only at strictly smaller row counts. Pass components of assignments as variables. Keep the common row bound for all finite records as a separate number parameter $N$.

Write $P\equiv_i Q$ for agreement on all assignments of admissible records with $q<i$. Substitution gives a fixed template

$$
                   P\equiv_i Q\ \Longrightarrow\
                   \mathcal B(P)\equiv_{i+1}\mathcal B(Q).
$$

Only the test on a new raw link needs the inequality $q_C<q_B<i+1$. Take $D_0=\top$ and $D_{i+1}=\mathcal B(D_i)$. Iterate from $D_0\equiv_0D_1$ for $n$ steps to get $D_n\equiv_n D_{n+1}$. One further application gives agreement of $D_{n+1}$ and $\mathcal B(D_{n+1})$ on $q\le n$.

In the semantic proof with predicate parameter $P$, assume this equation on $q\le N$. The constructions of assignments, induction on natural row counts, descent for whole words and well-ordering of histories in the [upper bound](../../proofs/paper/wbm/upper.md), together with the certificate argument of Section 3, form a fixed derivation. At the highest colour they use only the equation as hypothesis. For the other colours tables for all row counts are collected internally. Put $N=\bar n$, substitute $D_{n+1}$, and discharge the hypothesis with the equation just proved.

This family has proof height and formula depth $O_K(n+1)$. Handle number terms and positive-type equality as in Section 2. Thus Section 1 applies. By [Section 5 of the growth argument](growth.md),

$$
                   F_{S}(n)=F_{T_{K,n}}(n)
                    <D_2(T_{K,C_K(n+1)}).
$$

## 5. The external top and increasing type

Take $A=W[n]=S_n$ and put $j=n-1$. Colours are at most $j$. To obtain constants independent of $j$ use two extra types, build a common carrier and collect all row counts of all colours at once. Write $L_0=\mathbb N$, $L_{i+1}=\mathcal P(L_i)$. Use types through $L_{j+2}$ in $Z_{j+3}$.

### 5.1 Adding one level at a time

At each stage $i$ give formulas for the following three relations.

1. An injection $\tau_i:\mathbb N\times L_i\to L_i$.
2. Nonempty classes $D_i(r)$ of representatives in $L_i$ for values of level $r$, $0\le r\le i$, with $D_i(0)$ a singleton.
3. For $1\le r\le i$, a reading $E_i(r,v,u,z)$ saying that level $r$ value $v$ applied to a value $u$ one level lower contains data code $z$.

Require the following representation property. For $r<i$ and $B\in L_{i+1}$ there is $v\in D_i(r+1)$ such that

$$
 \forall u\in D_i(r)\ \forall z\quad
 E_i(r+1,v,u,z)\ \longleftrightarrow\ \tau_i(z,u)\in B .
$$

Write $\tau_i$ by its graph. At stage zero use ordinary numerical pairing, $D_0(0)=\{0\}$ and an empty reading relation. To pass from $i$ to $i+1$, let $o$ be the sole member of $D_i(0)$ and put

$$
 \tau_{i+1}(z,X)=
    \{\tau_i(0,x):x\in X\}\ \cup\ \{\tau_i(z+1,o)\}.
$$

Tags distinguish the two parts, giving injectivity. Lift every old representative $x$ to its singleton $\{x\}$ and read old levels by this correspondence. Use all of $L_{i+1}$ for $D_{i+1}(i+1)$ with

$$
       E_{i+1}(i+1,V,\{u\},z)
           \ \longleftrightarrow\ \tau_i(z,u)\in V .
$$

Set readings on ill-typed inputs to false. Given $B\in L_{i+2}$, use comprehension to make

$$
               B'=\{\tau_i(z,u):
                   u\in D_i(r),\
                   \tau_{i+1}(z,\{u\})\in B\}.
$$

Here $r\le i$. For $r<i$ apply the old representation property to $B'$ and lift the resulting value to a singleton. For $r=i$ take $V=B'$ directly. Injectivity of the two stages of tags gives the new representation property. The singleton at level zero and nonemptiness of all levels persist. This proof uses only adjacent stages and hence a fixed template. Use variables supplied by comprehension for singletons, the empty set and tagged images. All higher-type arguments can be variables.

### 5.2 A single derivation for all colours

Stop at stage $j$ and use $L_j$ as common carrier. A set in $L_{j+1}$ stores a whole finite assignment, tagging each value in $D_j(r)$ with a natural number coding its position and level. With $\tau_{j+1}$ encode a row count, a control record code and an assignment together as an element of $L_{j+1}$. This needs just one more tagging construction for the final type. Now $L_{j+2}$ can collect the $\Gamma$ relation with all these parameters. Take unions of finite initial segments by number induction as in [Section 2.2 of the upper bound](../../proofs/paper/wbm/upper.md), treating every finite row count.

The right side of a mark equation gives a definable relation at the indicated input level. Use comprehension into $L_{j+1}$ for its tagged set and the representation property for the required mark value. Number induction handles the finitely many levels in one column. The assignment proof needs existence and the use of the same value at matching positions. It needs no uniqueness of a representative with given readings. The singleton at level zero transmits argument-free evidence automatically.

The rest uses three adjacent types in fixed roles, for the carrier, the assignment codes and the relation table. Levels and colours become numerical variables. The single-column semantics, descent by colours and the certificate proof of Section 3 form a fixed template assuming the representation property of Section 5.1. The uniform termination argument for ordinary matrices stays fixed in $Z_3$. A one-column triangle of colour $d=j$ is exactly $S_n$, giving the desired $\exists t\,H(n,t)$.

Repeating the template of Section 5.1 for $j$ steps uses highest type $j+2$ with depth and height $O(j+1)$. Some templates use two consecutive increasing type indices, but each step simply shifts all the relevant sorts of one proof up one level. Apart from the extensional translation accounted for in Section 2, increasing the sort index introduces no extra logical nesting. Section 1 therefore gives an absolute constant $C$. With $m=C(n+1)$ we have $m-2\ge j+2$, and $T_{m-2,m}=W[m][m]$ suffices for the proof. Hence

$$
                    F_W(n)=F_{S_n}(n)<D_2(W[m][m]) .
$$

Combining greedy coverage with the elementary reverse inequalities gives both comparisons at the [start of the growth argument](growth.md). The proof gives existence of constants without optimizing them or estimating ratios at equal inputs. This is a paper proof. The Lean project does not formalize the logical compilation or the estimates of proof height.

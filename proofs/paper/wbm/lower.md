# How WBM represents the provable well-orders of finite-order arithmetic · [中文版](lower.zh-CN.md)

[Rules](../../../notations/WBM/definition.md) · [Upper bound](upper.md) · [Overview](../../../research/wbm/README.md)

For each fixed $K\ge2$, with the conventions of the upper bound, we prove

$$
                   |Z_{K+1}|_{\rm WO}\le |S_{K+2}|.
$$

We use an adversary who answers requests for longer finite descents, following [Adam P. Goucher's lower-bound argument for BMS](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z#518402). Numerical values are tracked outside WBM. The expansion rule contains no adversary, proof codes, type checker or query instructions. We must show that each logical action used here costs at least one genuine expansion step. The delicate case is reading a higher-order comprehension instance whose argument was created later than its definition.

## 1. Start with a proof of well-ordering

Take a finite proof in $Z_{K+1}$ that a primitive recursive linear order $R$ is a well-order. Write $R(j,n)$ if $j$ precedes $n$. Use the minimum principle. If well-ordering was expressed as absence of an infinite descent, a nonempty subset without a minimum would yield a descent by taking its numerically least member and repeatedly taking the numerically least eligible predecessor. Conversely use the range of a descent. Number recursion, least number search and comprehension for sets of numbers suffice for these implications.

Add a set parameter $E$ and temporarily allow two requests.

1. Obtain some $n$ with evidence of $n\in E$.
2. Given evidence of $n\in E$, obtain $j$ with evidence of $j\in E$ and $R(j,n)$.

For an order on a subdomain include the appropriate true domain assertions with each answer. These requests may occur at any point and any legal answer is allowed. The first gives nonemptiness, well-ordering gives a minimum, and the second refutes minimality. Thus we have a finite derivation of a contradiction. Formally each request amounts to local existential elimination with a fresh number variable which cannot occur in the external conclusion. At this point we make no assumption of an adversary capable of answering infinitely often. Section 6 constructs the answers one by one under the hypothesis that the ordinal of the notation is too small.

### 1.1 A sufficient logical language

Use variables as arguments of positive type. Work in classical natural deduction with $\bot,\to,\forall$, expanding other connectives in the usual classical way. Allow defined primitive recursive functions and relations. We explain how to deal with full extensionality without primitive equality atoms of positive type.

Let $\sim_0$ be numerical equality and $M_1(n,X)$ primitive membership. Set recursively

$$
 X\sim_k Y\ \Longleftrightarrow\
   \forall u\,(M_k(u,X)\leftrightarrow M_k(u,Y)),
 \qquad
 M_{k+1}(X,F)\ \Longleftrightarrow\
   \exists Y\,(X\sim_k Y\land Y\in F).
$$

Replace membership in the proof by $M$ and equality of positive type by $\sim$. Induction on types gives equivalence relations and invariance of translated membership under replacement in either argument. Structural induction gives invariance of every translated formula. Primitive comprehension on the translated defining formula produces an object with exactly the desired translated membership predicate. Use invariance in one direction and the argument itself as representative in the other. Extensionality follows by definition and induction is preserved. Thus it suffices to handle primitive membership and full comprehension with no higher equality. The translation fixes $n\in E$.

Use comprehension locally. Introduce a fresh name, both directions of the defining equivalence, and continue the derivation. The name cannot escape its scope. This proves the usual existential form by taking the fresh name as witness and introducing the existential immediately. Comprehension at type 1 also reduces induction on an arbitrary formula to induction on membership in a set of numbers.

Give number terms their ordinary natural-number values. We may use defining equations for primitive recursive functions, substitution of numerical equals, injectivity of successor, separation of zero from successors and the usual arithmetic axioms. True numerical atoms have a single contentless piece of evidence. False ones and $\bot$ have none. Substitution of equal numbers works because the actual numerical values agree and erasing them below leaves the same types. Supply evidence directly for a true basic equation. For axioms with atomic premises, receive evidence of those premises and supply evidence of the true conclusion. Impossible premises have no legal inputs. If the language explicitly requires a predecessor witness for a positive number, take its standard predecessor. Graphs of primitive recursive operations can also be handled by their equations and induction. The numerical computations in this paragraph are metatheoretic choices of the next move in a given derivation.

## 2. A finite repertoire of actions

We introduce temporary bookkeeping for the proof. Only the annotated runs generated in Section 3 will be used.

**Names.** Formal names have levels $1,\ldots,K$. There is also a level 1 constant $e$ for $E$. In each environment a formal name denotes an actual identity. Several names may denote the same identity. Each execution of a comprehension introduces a fresh identity.

**Public types and ranks.** Atoms are a level 1 name $X$ or a pair $F(Y)$ of names on consecutive levels. Their rank is zero. Commands have types $[A_1,\ldots,A_l]$ or $[z;A_1,\ldots,A_l]$. They take finitely many ordinary inputs, at most two here and at most three in the [growth argument](../../../research/wbm/growth.md). The latter form also binds one fresh formal name $z$ of any positive level. The rank is one plus the maximum of zero and the ranks of the inputs. Write $K'A=[A]$, using a prime to distinguish this abbreviation from $K$.

**Private declarations.** A declaration has form $X:=D$ or $F(Y):=D(Y)$. The right side is a public type using only old names and the explicit parameter. Its rank plus two is the rank of the declaration. The level of $Y$ is one less than that of $F$. The name itself may be passed as an argument. Only the creating environment and environments that captured the declaration may use it. A declaration cannot be passed as an ordinary argument.

An environment keeps names, declarations, values with public types and a remaining allowance $g$. Initially it has just $e$ and an allowance $d$ to be fixed below.

**Actions spending one unit.** Require $g>0$, retain the old environment and reduce the allowance to $g-1$.

* Add a zero. Supply a contentless datum of type $e$. Requests also use this action.
* Introduce one private declaration.
* Pack. Given a visible declaration, relabel a value of type $D$ or $D(Y)$ as $X$ or $F(Y)$, retaining its contents.
* Allocate a batch of commands. Create any finite number of command values in order. Each stores its formal type, the entire environment just before its creation and an initial allowance at most $g-1$. In particular, later commands in a batch capture earlier ones. We call such a value a closure.

**Actions without a charge against the current allowance.** These are available even when $g=0$. They still require actual ordinal descent.

* Call. Supply the arguments of a command. If it binds a name, match the public input types in the caller after substituting the chosen current name. Enter the captured environment with the stored allowance. Add the ordinary argument data labelled with the original formal input types of the closure. For a binder, introduce a fresh formal name there with the identity of the supplied actual name. Private declarations of the caller do not accompany the arguments.
* Open. Given a visible private declaration, the corresponding atomic value and a receiver $K'D$ or $K'D(Y)$, deliver the packed contents to that receiver. This includes the case where the contents themselves are atomic.

The external annotations give numbers their actual values. A package records the identity of the declaration, the actual argument if any and the packed evidence. A closure carries its original annotations and a finite derivation fragment to execute. Free names in type labels may change in transit. Binding structure is preserved. Erasing numerical values and proof contents from labels gives no licence to substitute evidence for unrelated propositions.

### 2.1 Erasing a formula

Let $V(A)$ be the value type of a formula $A$. The symbol $e$ doubles as the contentless label for pure numerical atoms.

| Formula | $V$ |
| --- | --- |
| Numerical atom, $\bot$, $n\in E$ | $e$ |
| $n\in X$ | $X$ |
| $Y\in F$ | $F(Y)$ |
| $A\to B$ | $[V(A),K'V(B)]$ |
| $\forall n\,A$ | $[K'V(A)]$ |
| $\forall z\,A$ for a positive-level name $z$ | $[z;K'V(A)]$ |

The type 1 argument $E$ erases to $e$. Substituting positive-level variables changes only free names. Substituting numbers leaves all labels fixed. Instantiation therefore cannot increase the rank. Actual propositions remain in the annotations. For instance the zero datum for a true equation cannot be used as evidence of $n\in E$.

## 3. A fixed rank and allowance for a whole proof

A fragment takes evidence of its current hypotheses and a receiver $k:K'V(A)$ for its conclusion $A$. Use only the actions of Section 2. Creating a command captures the current environment for its later use. Calls are tail calls. The actual receiver supplied in a call determines what happens to its result.

* Pass a hypothesis directly to $k$. For a true numerical atom add a zero and pass it to $k$. Handle arithmetic axioms as in Section 1.1.
* For implication introduction make a command taking an antecedent and a receiver for the consequent. Its body runs the subderivation of the consequent. For elimination first create a receiver for the function and run its derivation. On receiving it, create a receiver for the argument and run the argument derivation. On receipt, pass the argument and the original receiver to the function.
* For universal introduction make a command accepting a receiver for the instance. A numerical variable acquires an actual number externally. A variable of positive type remains a fresh name in the formal body. For elimination receive the universal command and call it with the specified instance and the original receiver.
* To infer $A$ from $\neg\neg A$, receive the double negation command $f$ and let $k$ be the original receiver. Supply $f$ with a $\neg A$ command and a $K'V(\bot)$ command. On receipt of $A$ and a contradiction receiver, the former sends $A$ straight to $k$. The latter could need a body only on receipt of impossible evidence of contradiction. Elimination of $\bot$ likewise uses a receiver with no reachable input.
* For comprehension introduce a private declaration whose right side is the value type of the definition. Make two conversion commands. One packs evidence of the body and delivers it. The other opens a package into the supplied receiver. Quantify the argument as above. Both conversion commands may travel through normal calls. The declaration remains in their captures. At an opening, the atomic value arose by packing for the same actual declaration and the same actual argument, so the restored annotations implement the defining formula.
* Answer a request at the add-zero action supplying membership evidence. Add further zeros for true numerical assertions if needed. A single action can receive at most one answer.

**Induction.** Write $X_i$ for $i\in X$. Suppose we already have $v_0:X_0$ and $f:\forall i\,(X_i\to X_{i+1})$. To deliver $X_n$ to $k_n$, make one batch of receivers $k_j$ for $j=n-1$ down to 0. All have type $K'X$, initial allowance 1 and captures including $f,k_{j+1}$.

On receipt of $v_j$, receiver $k_j$ allocates a receiver $h_j$ of allowance zero capturing $v_j,k_{j+1}$. It calls $f$ with $j,h_j$. On receipt of a command for $X_j\to X_{j+1}$, receiver $h_j$ passes it $v_j,k_{j+1}$. Once the outer batch is allocated, pass $v_0$ to $k_0$. For $n=0$ send it directly to $k_n$. The extra allowance is at most two units. If the base and step are given by derivations, obtain them first with temporary receivers.

**Finite bounds.** Assign allowances from the finite derivation. Before a normal allocation take one plus the maximum of the allowance required by the continuation of the current code and those needed by the newly created bodies. Calling a previously captured or supplied command needs zero, without expanding its body anew. The induction fragment uses the constant just computed. Charge one for each other spending action. Number instances affect annotations, answers and lengths of induction batches. We obtain a common finite initial allowance $d$ and a common finite rank bound $m$ on public types, declarations and auxiliary commands.

**Progress.** After every step the actual proposition of each value agrees with the one at its creation. This invariant is about agreement of syntactic instances. It presupposes no truth of the conclusion. A command carries a fragment checked against its formal inputs. Restoration just supplies evidence to those inputs. Name substitution preserves the actual instance and all old captures. An atomic datum for a defined name traces back to a package bearing that declaration's identity. Two executions of the same declaration code have distinct identities. Neither false numerical atoms nor $\bot$ have constructors, and evidence of membership in $E$ originates only in answers. Each action preserves these properties. For a command we check its next piece of code and the captured data, with no assumption about the completion of future runs.

Start the contradiction derivation with a receiver for $\bot$ that has no further action. Include its allocation in $d,m$. Its formal input is impossible. Every reachable fragment performs an action or reaches one after finitely many syntactic transitions. These transitions can be inlined during compilation. The variable-length part of induction has already been implemented by allocation and calls. Consequently there is always a next action as long as the requested answers exist.

## 4. Realizing the actions in WBM

Use active columns of colour $K\ge2$. Set $N=m+d+3$ and start with $T_{K,N}=S_{K+2}[N]$. Here $d$ still denotes the initial allowance. Level 1 of column 1 represents the constant $e$. At a normal execution point the last column $x$ and the environment satisfy

$$
                         q_x\ge m+3+g.                   \tag{1}
$$

We may temporarily go below this bound during the simulation of an action. It must hold again when the action is complete. We can ignore unneeded columns, positions and table entries. Each actual expansion writes them all.

### 4.1 Selecting columns

To lower $q$ to any $r\ge2$, repeatedly take $[1]$ and truncate everything to the right of the original address. For $q\ge2$ the parent list has at least two entries. The rewritten column retains its colour, base, source and table, with $q$ reduced by exactly one.

From a last column with $q\ge2$, take $[j+1]$. Denote the first columns of the matrix blocks, beginning at the original address, by $B_0,B_1,\ldots,B_j$. Each has $q-1$ available rows. For $i\ge1$, $B_i$ is a mark inheriting all the raw links of $B_{i-1}$, together with a raw link

$$
                    B_{i-1}\ \longrightarrow\ B_i
$$

which is the identity at all levels on $V_{B_{i-1}}$. This holds even when the columns are separated. The next ordinary column of this colour after $B_{i-1}$ creates the link and the intervening chain passes it on to $B_i$. Intervening ordinary columns may have very few rows. The **source** of the link is still $B_{i-1}$ with its full allowance. Returns and columns of the other colour are skipped by this chain. Truncate after $B_j$ to stop there. Likewise after $[1]$ we may truncate down to any selected return.

### 4.2 Positions and paths

Assign each formal name a position in $V_x$ at its own level. Distinct formal names may use the same position at the same level. Actual identity, formal name and physical position are tracked separately. The name of a private declaration uses a fresh mark $p$ from its creation. Old free names in its defining body have positions in $V_{b_p}$. Restoring that declaration always uses its own $p$ and those old positions.

Commands may contain binders. Track the position of **each free occurrence**, counting $e$ as free, and retain the internal binding structure. Use these invariants.

* A command of rank $s\ge1$ has a nonempty raw path $B\to\cdots\to x$. Column $B$ stores its creation environment. The **source of every raw link** on the path has at least $s+1$ available rows. Every free occurrence in its public type can travel from the position at creation to its current position through these same tables. Distinct occurrences may use distinct pairs. Inputs and internal bindings are preserved.
* An atomic package also has a nonempty raw path $B\to\cdots\to x$. Column $B$, just before packing, has at least $m+3$ available rows and stores the representation of the contents. The same path carries the declaration mark $p$ to the current principal position and, if applicable, the actual argument position $u$ at packing to its current position $v$. There is **no row condition on intermediate sources** for an atomic path.
* Numerical atoms and evidence for $E$ need only their annotations. They never need to be opened. For a formal parameter, its actual identity determines which case applies.

We may temporarily label free occurrences in an argument type separately during transport. At delivery, each must agree with the corresponding occurrence of the receiver's formal input. This allows one actual name at different positions while preserving the common-path requirement.

Lowering the last row count changes the endpoint of the path without changing any of its sources. Inheritance redirects the final link to the inheriting column. Both operations preserve the invariants.

### 4.3 Actions spending allowance

Suppose $g>0$. By (1) every $B_i$ from Section 4.1 has at least $m+3+(g-1)$ available rows.

* To add a zero, lower the count once.
* To introduce a declaration, move to $B_1$. Its mark supplies a fresh $p$ at the desired level, preceded by all old free names.
* To pack, save the contents at $B_0$ and stop at $B_1$. The identity link $B_0\to B_1$ preserves both $p$ and the possible $u$. It gives the atomic path.
* For a batch of $j$ commands move to $B_j$. The $i$th command uses $B_{i-1}$ to save its creation environment and $B_{i-1}\to B_i$ as its initial path. Later columns inherit these links. Each saved environment contains the previous records of this batch and has enough rows for its assigned initial allowance. The empty batch just lowers the count.

The WBM columns themselves require no annotations.

### 4.4 Reversing a link

Given a link $t\xrightarrow{M}x$ with $q_t,q_x\ge r\ge2$, first lower $q_x$ to $r$. Column $t$ and the proposed link are unchanged.

If we only need coverage of $M$, the directory contains an entry from $t$ with a table $M'\supseteq M$. This follows from finiteness and removal by inclusion. For a raw link the table itself survives and is treated as raw. Select the corresponding return $y$. The expansion writes

$$
 \begin{aligned}
  q_x&=r-1,\qquad q_y=q_t,\quad b_y=t,\quad a_y=x,\\
  M_y&=(M')^{-1}\cup\{(l,z,y):1\le l\le K\}.
 \end{aligned}
$$

Thus all old paths at $t$ can be inherited into $y$, and paths arriving at $x$ can be extended along the new raw link. For each needed $(l,i,j)\in M$ its inverse takes $j$ back to $i$. To extend a path for a command of rank $a$ it suffices that $a+1\le r-1$.

**A raw link can also carry an arbitrary argument.** Suppose the current argument is at $v$ on level $l$. If $(l,u,v)\in M$, choose any return keeping that table and use the inverse to reach $u$. Otherwise the directory specifically includes a return with $z=v$ and the argument can move to the new position $y$. A destination therefore always exists. In the former case it can coincide with an old position. The formal parameter remains fresh and acquires no private declaration. Only reversal of raw links requires this freedom.

### 4.5 Calls

Let the command rank be $s$ and take $r=s+1$. Starting from the current column, reverse the raw links of its command path one by one using Section 4.4. Each step restores exactly the row count of the old source, enough for the next step. The next required link has been inherited.

For each old free occurrence choose its forward trajectory along the given path. The inverse pairs successively align that occurrence in the supplied inputs with its position at creation. If there is a bound name, handle all its occurrences together by the carrying rule of Section 4.4. The first reversal carries the actual name's position. Each further reversal carries the last destination. All occurrences coming from the binder thus land at a single position. An actual name used as both an old name and an argument may follow these two different sets of pairs.

Every ordinary argument has rank $a<s$. Each new reverse link has a source with $s$ rows, so $a+1\le s$. A command or atomic path for each argument extends to the end. The principal and argument positions have travelled on the same path. At the final receiver the inputs are aligned occurrence by occurrence. In its restored environment the new formal name takes the final carried position, with the actual identity of the supplied argument. The last reversal restores enough rows for the initial allowance in (1). There is at least one reversal because a command path is nonempty.

### 4.6 Opening a package

Open a level $k+1$ atom $F(v)$ whose current argument position is $v$. We have private access to $F(Y):=D(Y)$ with mark $p$. Let the rank of $D$ be $s$. The receiver has rank $s+1$ and the declaration has rank $s+2\le m$. For level 1 omit the argument.

By the atomic invariant there is a nonempty raw path from the packing site $B$ to $x$ simultaneously realizing

$$
              p\longmapsto p,\qquad u\longmapsto v.
$$

The first pair has the same physical mark at both ends because opening uses the declaration's own original formal name, and the annotations guarantee that the same actual declaration was used to pack. Separate executions of one comprehension create different identities. Formal parameters acquire no private access. Physical coincidence alone would not justify opening.

Lower to $r=s+3$. Since $q_B\ge m+3$ we may use a link from a mark. It contains the identity at every level on $V_{b_p}$ and, if there is an argument, $(k,u,v)$. Select a return covering that table. The receiver's path can extend along the new raw link since the source has $s+2$ rows. Old names of its input coming from the defining environment stay fixed. Occurrences coming from the parameter move from $v$ back to $u$. This works even if $u$ was created later than the definition. The receiver's input now agrees with the saved $D(u)$ at $B$.

Call that receiver by Section 4.5. If $D(u)$ is itself atomic, its saved representation is already available. Nothing in this procedure needs the caller's declarations in the restored environment at $B$. This explains why a derived link needs no free choice of a carried position.

## 5. Consistency over a finite history

Choose the birth column and first raw link of each command at its allocation, and likewise at packing. Thereafter use only inheritance and the addition of reverse links. Saved environments refer to earlier history or earlier entries of the same batch. Moving between actions never deletes previously retained columns. Truncation discards only the surplus suffix just written. A retained address can lose rows as the current endpoint but its colour and base chain are unchanged.

Thus for every history already constructed and every legal next action, the present labels extend to a strictly smaller standard word with the same invariants. Section 4.3 uses induction on positions in a batch, Section 4.5 induction on an existing finite path, and Section 4.6 uses the already established call construction once more. We choose a batch length only after the actual answers on which it depends are available.

## 6. The ordinal lower bound

Suppose $\theta=\operatorname{ot}(R)\ge|S_{K+2}|$. Our fixed starting term $W=S_{K+2}[N]$ has position strictly below $\theta$.

Follow the annotated run of Section 3. Each action moves to a strictly smaller standard word by Section 4. At each request choose the element of $R$ whose position is exactly the **current position of the word**. Such an element exists at the first request. Every piece of evidence for $E$ came from an earlier answer. The current position is therefore strictly less than the $R$-position of every member already supplied. The second kind of request always has a legal answer, even after many transmissions, packings and openings of the evidence authorizing it. The request itself costs another strict descent.

Thus the contradiction derivation will never lack an answer and cannot reach its final receiver with evidence of contradiction. This gives an infinite strict descent, contrary to [well-ordering](upper.md). Every $Z_{K+1}$-provable well-order therefore has type strictly below $|S_{K+2}|$. Taking the supremum and applying the upper bound gives

$$
                   \boxed{|S_{K+2}|=|Z_{K+1}|_{\rm WO}} .
$$

Each proof in $Z_\omega$ uses only finitely many orders. All ordinary standard words come from these seeds. Their whole order type, excluding the external top, is $|Z_\omega|_{\rm WO}$. This argument uses neither the order-type calculation for BMS nor the unboundedness of Laver table periods. It needs no additional large cardinal assumption.

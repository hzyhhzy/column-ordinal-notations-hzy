# Why the number of deletions at a fixed index is large · [中文版](growth.zh-CN.md)

[Overview](README.md) · [Simulation in columns](../../proofs/paper/wbm/lower.md) · [Linear overhead](uniform.md)

We compare SGH and FGH at the same endpoint, using the same fundamental sequences. The key is an incremental implementation of number induction with single command allocations. Once the initial large indices have been chosen, the constructed path uses only $0,1,2$. A deterministic computation always taking $[2]$ suffices to bound its length.

## 1. Conventions and results

Let $G$ denote the slow-growing hierarchy and $F$ the fast-growing hierarchy. Here $G$ counts successor steps and keeps its input fixed. A limit is denoted by $\lambda$. A successor $\alpha+1$ has an empty last column whose removal leaves $\alpha$.

$$
 \begin{array}{ll}
 G_0(t)=0, & F_0(t)=t+1,\\
 G_{\alpha+1}(t)=G_\alpha(t)+1,
   & F_{\alpha+1}(t)=F_\alpha^{\,t+1}(t),\\
 G_\lambda(t)=G_{\lambda[t]}(t),
   & F_\lambda(t)=F_{\lambda[t]}(t).
 \end{array}
$$

Put $D_2(A)=G_A(2)$. Fix $S=S_{K+2}$ with $K\ge2$. This paper and its [companion on linear overhead](uniform.md) establish three results.

1. The function $n\mapsto D_2(S[n])$ eventually strictly dominates each recursive function provably total in $Z_{K+1}$. In particular, it eventually strictly dominates $F_A(n)$ for each fixed $A<S$.
2. There is a positive integer $C_K$ depending only on $K$ such that for $n\ge2$ and $m=C_K(n+1)$,

$$
 \boxed{\quad G_S(n)\le F_S(n)<D_2(S[m])\le G_S(m).\quad}
$$

3. For the external top $W$ there is an absolute positive integer $C$ such that for $m=C(n+1)$,

$$
 \boxed{\quad G_W(n)\le F_W(n)<D_2(W[m][m])\le G_W(m),\quad n\ge2.\quad}
$$

The top requires two initial indices because the first chooses a colour and the second produces its triangle. Results 2 and 3 compare growth after a linear change of input. Pointwise equality and extension to arbitrary internal terms are separate questions.

## 2. The greedy path visits every restricted path

Fix $b>0$. From an ordinary standard word $A$ always take $[b]$ until empty. Consider any finite path from $A$ whose indices are at most $b$. The greedy path visits its nodes in order. Indeed, $A[i]$ at its first step is a prefix of $A[b]$. A nonempty suffix to its right protects the prefix. The greedy path terminates, shortening the word by at most one column per step, so it must first reach $A[i]$. Repeat the argument. Paths stop at the empty word. At the external top the seeds need not extend one another, so a seed must be chosen before applying this argument.

In particular $D_2(A)\le G_A(b)$ for $b\ge2$. Each successor step must appear verbatim on the greedy path. Let $L_2(A)$ count all steps of the repeated $[2]$ computation. Every limit step writes at least two columns in place of one, gaining at least one. Only successor steps lose one. Thus for ordinary words

$$
 L_2(A)\le 2D_2(A)-\operatorname{len}(A).
$$

A path using just $0,1,2$ for $l$ steps therefore implies $2D_2(A)\ge l+\operatorname{len}(A)$. This converts action counts into bounds on the actual SGH.

In the other direction $F_A(t)\ge t+1+G_A(t)$ for $t\ge1$ by well-founded induction on $A$. At a limit take the same approximant. At a successor the first iterate already gives the lower term's bound and the remaining iterates increase the value at least once more. No monotonicity of $F$ in the ordinal argument is needed.

## 3. Accounting for the origin of each number

Use the names, packages, commands and receivers of the [lower-bound argument](../../proofs/paper/wbm/lower.md), writing $K'X=[X]$. This time we dispense with the descent adversary. We want to extract a numerical witness from an existence proof and bound the number of actions needed to reach it. Externally computing an unrestricted primitive recursive term in one step would defeat this argument.

Write arithmetic using only variables, zero and successor $s$ as number terms. Represent addition, multiplication and the primitive recursive operations used by their graphs. Allow universally true atoms and sound arithmetic rules from finitely many atoms to an atom or contradiction, introducing no new numbers. For example the addition graph starts with $P(x,0,x)$ and uses $P(x,y,z)\to P(x,sy,sz)$. The multiplication step uses its previous value and the addition graph. Graphs for composition and primitive recursion work the same way. Uniqueness can be given by true universal conditions and existence proved by composition and induction. These are fixed finite proofs for any fixed finite set of functions. Substitution of numerical equals changes annotations only. Ordinary terms can thus be replaced one at a time by their unique graph values. No axiom supplies an unconstructed number.

Attach a command $N_i$ of type $U$, called a numeral, to every number $i$ in use. Its type is independent of $i$. For a formal level 1 name $Y$, put

$$
      \operatorname{Step}(Y)=[Y,K'Y],\qquad
      U=[Y\,;\,Y,\operatorname{Step}(Y),K'Y].
$$

The name to the left of the separator is bound. The three ordinary inputs are an initial value, a step command and a final receiver. The annotation $Y_i$ just indicates the current numerical instance of a $Y$ value. The step command is to move from the instance at $j$ to the instance at $j+1$. The index $j$ may be a numerical annotation of that call. The step itself takes no input of type $U$.

* The zero command $N_0$ sends the initial value directly to the receiver.
* Given $N_i$, create a new command $N_{i+1}$ capturing $N_i$. Given $(Y,v,f,k)$ the new command creates a receiver $h$ which on receipt of $w:Y_i$ calls $f(w,k)$. It then calls $N_i(Y,v,f,h)$.

This is a Church encoding with one level 1 name parameter. Induction on the construction shows that with an initial value and the indicated step, delivery to the final receiver by this iteration passes through the prescribed $i$ steps. This assertion concerns transfers of control and instance indices. It does not assume a step that switches to a different continuation will eventually return. Each successor command captures only earlier data and needs a bounded number of local operations at creation and entry. The definition of $U$ contains no reference to $U$ on its right side.

Change the interpretation of numerical universals from $[K'V(A)]$ to

$$
                     V(\forall i\,A)=[U,K'V(A)] .
$$

Introduction receives a numeral, elimination supplies it. Variables reuse existing numerals. Zero and successor create the commands above. Higher universals, implication, double negation, comprehension and identity annotations remain as before. Permitting three ordinary arguments changes no expansion rule. Transport still uses one binder and one command path, extending the paths of all the arguments individually.

## 4. Induction without recursive types

Suppose we have $v_0:X_0$, the formal step $f:\forall i(X_i\to X_{i+1})$, a numeral $N_n$ and a receiver $k$ for $X_n$. Using $f$ directly as the step of $N_n$ would leave it short of $N_i$. Introduce a private level 1 name $Y$ with declaration

$$
                     Y:=Q,\qquad Q=[[U,X]] .
$$

A $Q$ value is a command taking a binary receiver. To provide a pair $(N_i,v_i)$, allocate a closure capturing both data and calling $l(N_i,v_i)$ when supplied with $l:[U,X]$. Pack this closure as $Y_i$. Conversely open $Y_i$, deliver the resulting $Q$ to a receiver and supply a binary receiver to obtain both values together.

Use the following iteration.

1. Build the initial $Y_0$ from $(N_0,v_0)$.
2. Make a step command taking $Y_i$ and $k':K'Y$. Unpack to get $N_i,v_i$ and allocate $N_{i+1}$. Pass $N_i$ and a receiver to $f$. On receipt of the implication command pass it $v_i$ and the next receiver. On receipt of $v_{i+1}$ build $Y_{i+1}$ from $(N_{i+1},v_{i+1})$ and send it to $k'$.
3. Make a final receiver which unpacks $Y_n$ and sends only $v_n$ to $k$. Call $N_n$ with $Y$ and these three values.

The step and final receiver are allocated in the environment that created $Y$ and have private access to its declaration. The body of $N_n$ sees only the formal parameter $Y$. The auxiliary commands need no test on $i$. Existing numerals and package annotations keep actual numbers consistent with evidence instances. The entire induction fragment is finite fixed code. The existing numeral determines the number of iterations. For induction on an arbitrary formula first apply level 1 comprehension as before.

This removes the need for a batch of length $n$. All allocations may be singletons. By [Section 4 of the simulation](../../proofs/paper/wbm/lower.md), one allocation, declaration or packing needs only $[2]$ followed by truncation to the second seam. Any return needs $[1]$ and truncation. Lowering and truncation use $[1]$ and $[0]$. Every action still costs at least one step of descent.

## 5. From provable totality to a deletion count

Let $f$ be recursive and provably total in $Z_{K+1}$. Fix its deterministic program. Let $H(n,t)$ be the primitive recursive predicate checking that $t$ codes a correct halting computation on $n$ and

$$
                         t\ge n+2f(n)+1 .
$$

Checking the right side reads only the output in the supplied record. Pair the record with padding using a pair code at least as large as each component. Totality in the theory gives $\forall n\exists t\,H(n,t)$. Express the existential as $\neg\forall t\neg H(n,t)$.

Fix $n$ and a triangle with enough rows. The environment already supplies $N_n$. Run the indicated proof instance with a special $\forall t\neg H(n,t)$ command and a receiver unable to accept a contradiction. On receipt of a numeral $N_t$ the special command delivers a command for $H(n,t)\to\bot$. On receipt of evidence for $H(n,t)$ the latter stops and outputs the observed $t$. This special exit is taken only on receipt of a **true numerical atom**.

As in [Section 3 of the lower bound](../../proofs/paper/wbm/lower.md), check the annotations for each reachable finite history. True numerical atoms follow from sound arithmetic rules. False atoms and contradiction have no constructors. Comprehension and calls transmit evidence for the same actual instance. Numerals originate from zero, successors or existing numerals, and induction unpacking preserves this condition. The only exceptional behaviour is exit on a true $H(n,t)$. The command never supplies a contradiction. If the exit were never taken, we would get an infinite descent. Well-ordering thus forces such an exit.

Suppose the initial numerals have indices at most $n$. After $l$ steps from the initial triangle to this exit every numeral index seen is at most $n+l$. Only allocation of a successor numeral can increase the maximum, by at most one, and every allocation costs at least one genuine step. Consequently

$$
              n+2f(n)+1\le t\le n+l,\qquad
                    2D_2(T_{K,m})\ge l>2f(n).
$$

This is a lower bound on actual deletions. It uses the restrictions on the origin of numbers, the step cost, and coverage by the greedy path.

### 5.1 Fitting the input into the initial term

Let $a$ be the maximum rank used and $g$ the initial allowance. The entry allowances of $N_0$ and all successor numerals have a common constant bound $g_*$. This excludes the running time of commands they capture. Put $b=a+3+g_*$. We can place all numerals $0,\ldots,u$ directly on the triangle provided

$$
                       m\ge\max(b+u+1,a+3+g).
$$

Choose column $b+i$ as the birth column of $N_i$ and the identity link to the next column as its first raw link. Each later triangle column directly inherits it. The preceding numeral captured by a successor numeral is already available at its birth column. Both the birth column and each command source have the necessary rows. This is initial labelling of a given triangle, at no cost in later expansion steps.

To use $m=n$ take the fixed $a,g,g_*$ for a totality proof, initially place numerals up to $u=n-b-1$, and begin with $b+1$ single successor allocations to complete $N_n$. For sufficiently large $n$ the second requirement still holds after allowing for this extra initial expense. The command bodies are fixed, so $a$ and $g_*$ remain unchanged. This proves result 1. A fixed $A<S$ is a descendant of some fixed triangle. Induction on the provable well-order of the [upper bound](../../proofs/paper/wbm/upper.md) gives provable totality of $F_A$. The [companion paper](uniform.md) describes explicit recursion certificates.

The same initial labelling works at any higher colour using just the first $K$ levels. All marks support those levels and the derived links cover the required pairs. A carried position with a preimage at that level can follow it back. Otherwise it still has a dedicated return. Consequently $n\mapsto D_2(W[n][n])$ eventually dominates each fixed recursive function provably total in $Z_\omega$.

For a moving endpoint $S[n]$ or $W[n]$ one essential estimate remains. We must bound $a,g$ in terms of $n$. The [next paper](uniform.md) proves the estimate and results 2 and 3.

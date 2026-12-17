# A well-founded subtree at height 3 · [中文](lower.zh-CN.md)

[Labelled moves](graded.py) · [Unrestricted rule](notes.md) · [Numerical program at height 4](../README.md) · [Detailed argument](lower.zh-CN.md)

Here the label depends on the final batch length. The height-4 program instead uses the index within a batch, allowing growth by appending just one row at a time. Both use the theory $T$ below.

## Fixed labels

New rows born from height 3 receive the top label $(2,0)$. In a batch of length $m\ge3$ from height 2, give the first row label $((m-3)\bmod2,\lfloor(m-3)/2\rfloor)$ and give all remaining rows the bottom label. Other births receive the bottom label as well. Preserve labels on copies and restore exactly those positions after a cut whose source labels are strictly lower. The [position and assignment argument](../proof.md) works for this well-order of labels independently of physical height. ZF proves well-foundedness.

## Dynamic levels and the interpretation of Z

Use classical arithmetic with full induction. Numbers have level $(0,0)$, and names have positive levels $(b,m)$ in lexicographic order with $b\in\{0,1\}$. A name can have members only at strictly lower levels. At any positive level, including a variable level, comprehension forms a name representing a given formula on all lower objects. Formulas can quantify over the entire domain.

Take objects of finite level, with children of a number $n$ given by $m<n$ and children of a name given by its members. Use level $\omega=(1,0)$ to code definable relations on these objects. Pair codes use a common higher finite level. Quotient by bisimulation. Matching all children makes the roots equivalent, giving extensionality. Children strictly lower the measure $(0,n)$ for numbers and $(k,0)$ for positive finite levels $k$. Full induction gives Foundation. All numbers form a level-1 object representing internal $\omega$. Pairing, Union and Separation require finite bounds. For Power Set, bound the children of a root strictly below $c$ and represent each subset by comprehension at $c$ on those children. Collect the representatives at $c+1$.

Level $\omega$ can also encode finite-depth satisfaction relations over finite-level assignments. Induct on depth and combine the compatible tables by comprehension. This gives uniform soundness for $Z$ proofs. The sum, in proof-code order, of the primitive recursive well-orders proved in $Z$ is provably well-ordered in $T$. Invalid proof codes contribute empty blocks. Attach finite computation records to obtain a primitive recursive presentation. Adjoining a last point yields $|T|>|Z|$ under the convention that $|T|$ is the supremum of order types of primitive recursive linear orders proved well-ordered in $T$.

## Rank lower bound

Place all public cuts and static entries in the initial top batch. A declaration at logical level $(b,n)$ uses a batch of length $3+2n+b$ from height 2. Its first row is the private cut, followed by the packing and opening commands. Lower-level arguments are restored at that cut. Packing and the auxiliary step of number induction each need one further growth. See the [original translation](../../zw-design/07-related/free-return/lower.zh-CN.md) and the [height-3 argument](lower.zh-CN.md).

For any $T$-provably well-ordered primitive recursive order, simulate the refutation of a nonempty subset without a least element. If the order type were at least the root rank, answer each request with the element whose index is the current node rank. Initialization has already taken a tree edge and each new request follows another edge, so valid smaller answers are always available. Continuing the simulation contradicts well-foundedness. With $R_*$ the subtree rank and $L_*$ its Kleene–Brouwer order type after deleting the root, the paper bounds are

$$
     |Z|<|T|\le R_*\le L_*<|\mathrm{ZF}|.
$$

ZF proves the Kleene–Brouwer order well-founded by stabilization of successive child indices. These bounds apply to this subtree. The [growth proof](../proof.md) supplies the additional argument needed for an actual counter.

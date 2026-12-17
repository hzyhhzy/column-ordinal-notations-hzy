# Arbitrary choices on return · [中文](notes.zh-CN.md)

[Single step](step.py) · [Enumerator](returns.py) · [Checks](check.py) · [Chains](chains.md) · [Height-3 subtree](lower.md) · [Height-4 program](../README.md)

Start at $(H,[])$. A row $(k,B,f)$ remembers an earlier table $B$, a target height $k$ and an injection from positions in $B$ into earlier positions in the current table $A$. Indices start at zero.

* When $h>0$, growth lowers the height by one and appends any finite number of rows $(h-1,A,\mathrm{id})$, taking $A$ just before each append.
* A return selects a row $(k,B,f)$ and a position $i=f(i)$ whose own saved table in $B$ has length $i$. Select any subset $S$ of the positions $j>i$ with $f(j)>i$. Keep $x<i$ fixed, send $f(j)$ to $j$ for $j\in S$, and send all other $x$ to $|B|+x$. Restore height $k$ and append a copy of $A$ to $B$, changing only the outer maps of the copied rows by this remapping.

Even at height zero, returns are allowed. A path records all choices, including distinct subsets producing the same result. To order children one can sort returns by row, cut and subset bit mask, then growth by batch size.

The [original Free Return](../../zw-design/07-related/free-return/children.py) restores the lower heights. The [new numerical program](../F.py) compares height and birth index together. The position lemma makes both subsets legal. If the full tree is well-founded, it has at least the ranks of the embedded subtrees. Global well-foundedness and comparison with ZF remain open.

## A conflict between two choices

From height 2, grow three rows $a,b,c$. Return through $c$ at $a$ with $S=\{1\}$. Grow one row $d$, then return through $d$ at $b$ with $S=\{2\}$. The first choice would force $b<a$ in any strict ordering of birth identities that explains all restored pairs. The second forces $a<b$. The resulting tables differ. The [local termination argument](chains.md) rules out an infinite extension of this example.

Run `python -B -S check.py` in this directory. It matches 1,461 original edges at height 3 with batch cap 2 through depth 5. Exhaustive counts for the unrestricted rule include the root.

| Height | Batch cap | Nodes | Maximum depth |
|---:|---:|---:|---:|
| 1 | 3 | 24 | 5 |
| 1 | 4 | 121,693 | 17 |
| 2 | 1 | 8 | 3 |
| 3 | 1 | 1,743 | 9 |

For height 2 and batch cap 2 see the [compressed count](chains.md).

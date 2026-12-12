# StepMS (staircase matrix system) · [中文版](definition.zh-CN.md)

The repository owner @hzyhhzy and fable5.2 co-created StepMS.

A StepMS term is a finite word of columns. A nonempty column says which earlier column supplies each interval of rows. The upper endpoint of an interval is itself a word, and may refer back out of its enclosing column. This last feature distinguishes the rule from using independent ordinal labels for the rows.

## Reading a term

A segment is a pair $(p,H)$ consisting of a parent address and a nonempty endpoint word. Write $0$ for the empty word and $O$ for the word consisting of one empty column. In a column the parents strictly decrease and the endpoints strictly increase. Segment $i$ covers the half-open interval from the preceding endpoint (initially $0$) to $H_i$. The outer column addresses start at zero. In an endpoint belonging to column $t$ they start at $t+1$. Every parent is strictly earlier on the visible path.

The default pointer view displays parents **from one**. `(0)` and `()` denote an empty column, while `0` denotes an empty word. A superscript is the segment endpoint. A positive integer $k$ represents $O^k$, and the superscript 1 is omitted. Thus `()(1^(1))(2)` has three outer columns. The last has one unit segment pointing to the second column. In the middle column the endpoint contains one unit segment pointing all the way back to the first outer column. The NER also offers a read-only level view and an address-annotated input/output view. Braces delimit a nested superscript when needed. [Original NER script](StepMS.ne-rewritten.js)

## Comparison and standard terms

Compare words by columns from left to right, with a proper prefix smaller. At bases $a,b$, compare parents by their keys $(0,p)$ if $p<a$ and $(1,p-a)$ otherwise, and analogously on the other side. For equal parents compare endpoints recursively, **keeping these same bases**. When reading segments by row, advance the side whose interval ends first, or both on a tie. Since parents in a column strictly decrease, this gives the same order as comparing its successive (parent, endpoint) pairs lexicographically. Whole terms use base zero. When comparing rows at two different columns, use the two owners as bases.

The external `Limit` has zeroth term $O$. For $n\ge1$, start with $H=O$, replace $H$ by the single-column word with single segment $(p,H)$ for $p=n-1,n-2,\ldots,0$, then prepend an empty column. Standard finite terms are all finite descendants of these seeds. A syntactically legal input to the parser need not be standard.

## Fundamental sequences

An outer final empty column is deleted at every index. Zero stays zero. Otherwise descend through the last segment of the last column until its endpoint ends in an empty column. Write that segment as $(r,\rho O)$ in the **control column** at address $t$. The stride is $L=t-r$. Let $P$ be its earlier segments, followed by $(r,\rho)$ precisely when $\rho$ exceeds their last endpoint (or zero if empty). From the root column $r$ one may inherit the segments whose endpoint, compared at base $r$, exceeds $\rho$ at base $t$.

For copy $i$ use the shift $\sigma_i(p)=p+iL$ for $p\ge r$, fixing the other parents. Apply it recursively to complete columns and endpoints. A seam at $r+iL$ consists of $\sigma_{i-1}(P)$ followed by the retained donor segments under $\sigma_i$. To normalize a column, read from the beginning: discard a segment whose endpoint is no higher than the last retained endpoint (initially zero); merge adjacent equal parents by keeping the higher endpoint. Compare at the new column address.

Delete the control column from its list and put the $n$ copies in the vacated position. The following describes the single position where the next copy goes. Treat the suffix after copy $n$ as an empty list.

- **Root in the control list.** Each copy writes its seam, then the shifted siblings strictly between root and control. Append the next copy there.
- **Root in an outer list.** Start with the shifted siblings before the control in its own list, followed by the remaining copies. Work outward to the root list. At each intervening level copy the preceding siblings, then its last column with the newly built list substituted for its last endpoint. Shift its parent and earlier segments, and normalize.
- **At that root list.** If the root precedes the opened last column, write its seam and the shifted siblings between them, then the opened last column with the substituted endpoint. If the root *is* the opened column, use its complete earlier segments as donors. When its open last segment passes the same endpoint test, append it to the seam with its original parent and the substituted endpoint, then normalize. Otherwise write the seam followed by the substituted list.

Finally put the result back through the original enclosing rightmost branch, normalizing each enclosing column. Index zero makes zero copies; normalization can propagate out of the control list. The rules above also cover raw legal trees; the proof of well-ordering concerns standard terms. [Executable Python definition](open_stepms.py)

## Small examples

| Term | Selected basic terms in the pointer view |
|---|---|
| `Limit` | `[0] = (0)`, `[1] = (0)(1)`, `[2] = (0)(1^(2))` |
| `(0)(1)` | `[0] = (0)`, `[1] = (0)(0)`, `[2] = (0)(0)(0)` |
| `(0)(1^(2))` | `[0] = (0)(0)`, `[1] = (0)(1)`, `[2] = (0)(1^(1))` |
| `(0)(1^(1))(2)` | Its $n$th term is an empty column followed by $n+1$ copies of `(1^(1))`. |

For example `python -B notations/StepMS/open_stepms.py 2 3 1 1 1 2 1 1 0` follows the displayed indices from `Limit` and prints the last example. The comment about well-ordering at the top of the original JS predates the comparison proof. The order embedding into BBMS transfers well-ordering to the standard StepMS terms. [Whole-system comparison](../../research/stepms/comparison.md) · [SRD inside StepMS](../../research/stepms/srd-cut.md)

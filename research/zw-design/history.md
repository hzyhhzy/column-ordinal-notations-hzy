# From column maps to parameter returns · [中文版](history.zh-CN.md)

[Overview](README.md) · [Cases](cases.md) · [Versions](browse.md) · [Sources](sources.md)

Several lines of inquiry ran concurrently. Each directory defines its own symbols.

## 1. Higher-order information in a finite parent table

[MCS](01-matrices/MCS/README.zh-CN.md) equips a parent pointer with a finite correspondence between addresses. Copying renames a group of addresses at once. Variants tried a [fixed domain](01-matrices/MCS/fixed-domain.zh-CN.md), [shared targets](01-matrices/MCS/mcs-fan.zh-CN.md) and [grouping](01-matrices/MCS/grouped-e0-bound.zh-CN.md). In [MCSω](01-matrices/MCS-omega/README.zh-CN.md) the current alignment can control copies one level lower. The [well-ordering argument](01-matrices/MCS-omega/well-order.zh-CN.md), [layer comparisons](01-matrices/MCS-omega/layers.zh-CN.md) and [third-order simulation attempt](01-matrices/MCS-omega/third-order-game.zh-CN.md) leave its target calibration open.

[WCSω](01-matrices/WCS-omega/README.md) stores a height, level, two pointers and a pairing table. The height count alone determines comparison. The [WBM-C proposal](01-matrices/WBM-CNF/README.zh-CN.md) makes each 1 start an independent summand. This exposed the delays and strides [inside a single summand](01-matrices/WBM-C-steps/README.zh-CN.md). See the [landmark table](01-matrices/locations/README.zh-CN.md).

## 2. How a copy uses the preceding one

[GWC](02-gwc/GWC/README.zh-CN.md) passes parameters through graded wires. Its [order type](02-gwc/GWC/序型.zh-CN.md), [finite fragment bounds](02-gwc/GWC/片段下界.zh-CN.md) and [adjacent levels](02-gwc/GWC/相邻级.zh-CN.md) became premises for several later manuscripts.

| Variant | Change and limitation |
|---|---|
| [L](02-gwc/GWC-L/README.zh-CN.md) | Connect adjacent copies. Agreement for one or two steps from a seed can conceal a first copy doing almost all the work |
| [B](02-gwc/GWC-B/README.zh-CN.md) | Return a whole block. Equal widths can still advance two BMS intervals at a time |
| [R](02-gwc/GWC-R/README.zh-CN.md) | Remember predecessor and copying unit separately. A deeper parameter still advances three steps |
| [I](02-gwc/GWC-I/README.zh-CN.md), [J](02-gwc/GWC-J/README.zh-CN.md), [M](02-gwc/GWC-M/README.zh-CN.md) | Follow the first wire, align packet positions or use a local parent matrix. Stability under fixed further moves leaves the ordinal stride to check separately |
| [D](02-gwc/GWC-D/README.zh-CN.md), [P](02-gwc/GWC-P/README.zh-CN.md) | Keep low matrix copying while adding high parameters. A three-column P term changes levels at its eighth term |
| [Φ](02-gwc/GWC-Phi/README.zh-CN.md), [ΦR](02-gwc/GWC-Phi-Return/README.zh-CN.md) | A gap between SGH and FGH in Φ motivated returns based on parent-chain length. See [what the change establishes](02-gwc/GWC-Phi-Return/回传与增长.zh-CN.md) |

Further [wire experiments](02-gwc/experiments/README.md) include uncalibrated code.

## 3. Shortening the rules

[ZW](03-compact/ZW-simple/README.zh-CN.md) → [ZW-s](03-compact/ZW-s/README.zh-CN.md) → [ZW-h](03-compact/ZW-h/README.zh-CN.md) → [ZW-r](03-compact/ZW-h/regular/README.zh-CN.md). The last three cores take 19, 16 and 17 nonblank lines. Order the reachable words lexicographically, excluding the external top. The change from h to r concerns the choice of cut during growth. The r manuscript obtains

$$
S_H=(1,2,\ldots,H),\qquad \rho(S_H)=\mathrm{PTO}(Z_{H-3})\quad(H\ge5).
$$

[Lean](03-compact/ZW-h/regular/lean/README.zh-CN.md) covers well-ordering. The calibration uses separate [upper](03-compact/ZW-h/regular/upper.zh-CN.md) and [lower](03-compact/ZW-h/regular/lower.zh-CN.md) bounds. Even identical digits can differ in value at the [fourth seed](03-compact/ZW-h/S4.zh-CN.md).

The [11-line call tree](07-related/free-return/children.py) allows a return to any available original position. Its height convention differs from r. The [numerical recursion](07-related/free-return/free.py) and [Busy Beaver application](07-related/bb-zw/FGH.zh-CN.md) use this tree.

## 4. Looking inside an apparently regular sequence

[Δ1](04-variants/ZW-Delta/README.zh-CN.md) tests the lengths of successive multiples and keeps lexicographic counting. The [intrinsic comparison](04-variants/ZW-Delta/internal.zh-CN.md) uses the order alone. [V](04-variants/ZW-V/README.zh-CN.md) exposes Veblen parameters in tree form and supports [translation](04-variants/ZW-V/gwc.zh-CN.md), at the cost of recursive comparisons and difficult control indices.

[Ψ](04-variants/ZW-Psi/README.zh-CN.md) returns to counts and uses frozen wires. A [seven-column expression](04-variants/ZW-Psi/interval.zh-CN.md) already contains a complicated composition. [Θ](04-variants/ZW-Theta/README.zh-CN.md) switches from simultaneous maximization to changing the last row, repairing a family of delayed switches. [Γ](04-variants/ZW-Gamma/ZW-Gamma.ne-rewritten.js) survives as an experiment without a full calibration.

## 5. Π-BMS and Π-U

This branch studies $\Pi^2_1\text{-}\mathrm{CA}_0$ under the fragment arguments of the GWC manuscripts.

- [I](05-pibms/PiBMS/README.zh-CN.md) revealed a stagnant zero-chain distance. [II](05-pibms/PiBMS2/README.zh-CN.md) introduced starred two-column matrices. [III](05-pibms/PiBMS3/README.zh-CN.md) retained single-column truncation for single sources.
- [IV](05-pibms/PiBMS4/README.zh-CN.md) separated ordinary and starred matrices. [V](05-pibms/PiBMS5/README.zh-CN.md) used one column for every internal limit row. [VI](05-pibms/PiBMS6/README.zh-CN.md) paired adjacent batches, yet a [small target required 28 columns](05-pibms/PiBMS6/bands.zh-CN.md).
- [VII](05-pibms/PiBMS7/short.zh-CN.md) introduced a separate index tree and [feedback analysis](05-pibms/PiBMS7/feedback.zh-CN.md). [Π-U](05-pibms/PiU/short.zh-CN.md) tried to retain only tables, brackets, growth and returns.
- [Π-U II](05-pibms/PiU2/short.zh-CN.md) drops the wire just followed. The inner exponents at `3[2]` through `3[5]` change from 2, 9, 41, 152 to 1, 2, 3, 4. [Π-U III](05-pibms/PiU3/README.md) composes a round of returns in wire order, removing the split by strength. Some low coefficients still have offsets that depend on the parent length.

## 6. Designing copies before calibrating the order

[Fold-BM](06-fold/Fold-BM/README.md) gradually activates more rows and raises each active row again. The paper comparison gives `()(1^(2,1))(1,1)(3^(4,1))(3)` in [BTBMS](06-fold/Fold-BM/BTBMS.md) and the upper bound `1,2,4,8,15,17` in [SRD](06-fold/Fold-BM/SRD.md). It leaves the conjectured identification with iterated row-index fixed points separate.

[Fold-P](06-fold/Fold-P/README.md) lets a record recognize lower-level arguments created after its birth. [P2](06-fold/Fold-P2/normalization.md) removes accumulated finite offsets. [P3](06-fold/Fold-P3/witness.md) saves the whole preceding copy, removing an infinite tail in an eight-digit example. [P4](06-fold/Fold-P4/README.md) restricts the reuse of zero-height records, making one exponent sequence linear and changing another parent ordinal.

The investigation paused at [two P4 repetitions](06-fold/Fold-P4/repetition.md). The first failure and its scale remain open.

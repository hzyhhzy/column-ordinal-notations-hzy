# Worked cases of irregularity · [中文版](cases.zh-CN.md)

[History](history.md) · [Criteria in Chinese](criteria.md) · [Two unresolved repetitions](06-fold/Fold-P4/repetition.md)

Read successive indices from left to right. Write $\lambda=\lim(\mathrm{BMS})$. A change in visible counts, a change in the hidden parent table and a change in ordinal value are different observations.

## 1. How much of a limit do the first terms reveal?

In WBM-C, `1,4` has the paper calibration $\mathrm{PTO}(Z_3)$. Its fifth term is `1,3,4,8,16,32`. With $\beta_4$ the four-row BMS limit, the [landmark table](01-matrices/locations/README.zh-CN.md) records
$$
\lambda\beta_4\le\rho_C((1,4)[5])\le\lambda^2.
$$
The [pointwise argument](01-matrices/locations/fifth-square.zh-CN.md) gives a strict bound for each fixed next index. Taking their supremum leaves a weak inequality. The [stronger draft](01-matrices/locations/fifth-strict.zh-CN.md) ends before a uniform treatment of arbitrarily many initial marks. The weak bound already illustrates the slow start.

## 2. What does a new copy contribute?

In +1ΔBMS the first new copy receives a lift. Later copies simply repeat that one. The [intrinsic comparison](04-variants/ZW-Delta/internal.zh-CN.md) uses $F_0(x)=\omega^x$, the enumeration of additive principal ordinals. For inputs of width $w\ge2$ below $\varepsilon_0$, ordinary BMS always produces width $w+1$. In +1ΔBMS every width from $w$ through $2w$ occurs. A general SGH-scale lower bound on translation costs remains unproved.

In [GWC-B](02-gwc/GWC-B/整齐性.zh-CN.md), `124456776455` has equal copy widths and a persistent double step against BMS. The [22-column GWC-R case](02-gwc/GWC-R/深层跨步.zh-CN.md) adds one visible digit at a time while an inner parameter takes triple steps.

For GWC-Φ, take $A=$ `1,3,4` and $P=A[3][1]=$ `1,3,3,5,8`. Under the [manuscript's comparison](02-gwc/GWC-Phi/SGH.zh-CN.md), SGH and FGH at $P$ catch up under linear changes of argument. The SGH at $A$ reaches the FGH at $P+1$ and falls short at $P+2$. Here $+1$ adds an empty root. In [ΦR](02-gwc/GWC-Phi-Return/README.zh-CN.md), after removing 21 from `1,3,3,5,8,11,14,17,18,21`, the continuation changes from `20,23,27,32,…` to `20,24,30,38,…`.

## 3. Where does a short term change behavior?

In GWC-P, fix `A = 1,3,4` and write $\rho(A[n])=\varepsilon_{\lambda+\omega^{\omega^{a_n}}}$.

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|
| $a_n$ | $1$ | $\omega$ | $\omega^2$ | $\omega^3$ | $\omega^4$ | $\omega^\omega$ | $\omega^{\omega^2}$ |

The first five entries suggest $\omega^5$ next. The eighth term reaches the limit of the entire extrapolated sequence because [level 4 can first reach level 6](02-gwc/GWC-P/前九项.zh-CN.md).

For the same parent ordinal `X10` in two Θ trials, the [moving parameter](04-variants/ZW-Theta/switch.zh-CN.md) behaves as follows.

| Rule | `[7]` | `[8]` | `[9]` |
|---|---|---|---|
| Simultaneous maximum | $\omega^9\cdot8$ | $\omega^9\cdot9$ | $\omega^{10}$ |
| Last row | $\omega^8$ | $\omega^9$ | $\omega^{10}$ |

The old rule increases a coefficient before it changes the exponent. The new one increases the exponent throughout. Ranking only by the size of the fifth term would favor the old rule.

The ZW-r case is subtler. Start at `S4 = 1,2,3,4`.

~~~text
S4[8][9][1][1][0][0][0][0][0][0][0][0][1][1]
S4[9][9][1][1][0][0][0][0][0][0][0][0][1][1]
~~~

Only the last move writes blocks of widths 36 and 8. The lengths change from 55 to 90 and from 59 to 66. Replace 9 by $k$ and use $k-1$ deletions, and the boundary moves with $k$. This leaves open the question of a late switch in a single expansion of a short word. [Counts](03-compact/ZW-r-counts.txt) · [Cuts](03-compact/ZW-r-vs-PhiR.zh-CN.md) · [One-step bounds](03-compact/ZW-r-short.zh-CN.md)

## 4. Persistent tails and short names

In Δ, `1,2,3,3,2` denotes $P=\omega^{\omega+1}$. Δ0 appends `2` for two copies and `2,3,2` for three. Δ1 appends `2` and `2,2`. See the [source tables](03-compact/ZW-study.zh-CN.md) and [finite multiples](04-variants/ZW-Delta/omega.zh-CN.md).

In Ψ, the discussion identified `1,3,6,8,9,11,13,14,16,18` with $\Gamma_1$. One exceptional first term was considered tolerable. A [seven-column composition](04-variants/ZW-Psi/interval.zh-CN.md) raises a deeper issue. The “Christmas tree” effect occurs when extra lower-order corrections recur at every term or every level. Context matters. A term $\varepsilon_{\lambda+\omega^\omega}$ can be natural when approaching $\varepsilon_{\lambda+\omega^{\omega^2}}$.

In Π-BMS VI, $F_\omega$ and $F_{\omega+1}$ take two and three columns. The [next point](05-pibms/PiBMS6/bands.zh-CN.md) takes 28 columns ending in 201853. See [the index tree in VII](05-pibms/PiBMS7/indices.zh-CN.md).

In Π-U, `2,3,4` denotes $\varepsilon_1$ in the II manuscript and is labeled $\varepsilon_{\omega^2}$ by III. Both use `3` for $\varepsilon_{\omega^\omega}$, yet `3[5]` changes from `2,4,6,8,10` to `2,3,4,5,6`. See [the two return rules](05-pibms/PiU3/README.md).

In the Fold-P series, put $u=\omega^\omega$ and $d=\varepsilon_0+\omega^{\omega+1}$. For `A = 4,3,3,2,1,1,1,2`, all four versions print `4,3,3,2,1,1,1,1` followed by $n$ copies of 2. Writing the value as $U_{d+\alpha}$ reveals the difference.

| Version | $\alpha$ for $A[n]$ | $\alpha$ for $A$ |
|---|---|---|
| P and P2 | $u(n-1)+\omega$ | $\omega^{\omega+1}$ |
| P3 | $un$ | $\omega^{\omega+1}$ |
| P4 | $\omega n$ | $\omega^2$ |

[P3](06-fold/Fold-P3/witness.md) removes the tail. [P4](06-fold/Fold-P4/witness.md) also changes the parent. Its former value moves to `4,3,3,2,1,2`.

## 5. Repetitions

[The last two P4 examples](06-fold/Fold-P4/repetition.md) separate repeated `[2]` moves from one expansion at a large index and from parsing a manually extended word. The earlier numerical estimates were withdrawn.

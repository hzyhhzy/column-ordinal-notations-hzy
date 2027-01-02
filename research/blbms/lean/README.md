# BLBMS v2, the BTBMS embedding and iBLP bounds in Lean · [中文](README.zh-CN.md)

[Strict bound](Bound/Strict.lean) · [Whole order](Bound/Conclusions.lean) · [Presentations](Certificate.lean) · [BTBMS embedding](Compare/Strict.lean) · [iBLP bounds](Interval/Bounds.lean)

This development uses Lean 4.33.1. The standard domain of @142857cs's BLBMS v2 consists of every seed and all its finite descendants under the default fundamental sequences. It includes zero and omits the formal top. Normalize by clearing stars on the rightmost branch after each step. Ignore stars when comparing terms.

The [direct argument](../proof.md) proves $\lim(\mathrm{BLBMS\ v2})<\mathrm{PTO}(\Pi^2_1\text{-}\mathrm{CA}_0)$. [Placement](Bound/Placement.lean) then identifies the upper bound as $R(0302)$. The [comparison argument](../interval.md) yields

$$
R(030111)<R(030112000111111111120001)<\lim(\mathrm{BTBMS})<\lim(\mathrm{BLBMS\ v2})<R(0302).
$$

Read iBLP paths one digit at a time from the original top. The new lower bound is also below $R(03011)$. Neither explicit limit address nor either comparison with $\mathrm{PTO}(\mathsf{KP}_\omega+\exists\omega_1)$ follows from these results.

## Theorem index

Names in the table omit the namespace `BLBMS.`.

| Statement | Lean entry point |
| --- | --- |
| Completion terminates uniquely on coherent graphs. Every nonzero standard term has a unique next term at each index. | [`Coherent.total`, `Standard.total`, `Standard.eval`](Bound/Total.lean) |
| Adding proper normalized truncations leaves the standard domain unchanged. Strict order agrees with reachability. | [`standard_iff`, `Standard.path_iff`](Bound/Conclusions.lean) |
| Mixed descent terminates and the entire lexicographic order is well-ordered. | [`termination`, `wellOrder`](Bound/Strict.lean) |
| The bound holds for recursive and primitive-recursive presentations. | [`limit_lt_pi21`, `limit_lt_pi21Primitive`](Bound/Strict.lean) |
| The supremum of the seed ranks gives the same limit. | [`limit_eq_iSup`, `iSup_lt_pi21`](Bound/Conclusions.lean) |
| A primitive-recursive presentation with provable well-ordering has exactly this order type. | [`Number.exact_provable`](Certificate/Exact.lean) |
| The least-history presentation has the exact type. Its derivation uses finitely many additional true arithmetic sentences. | [`Number.codes`, `Number.exact_type`](Certificate/Canonical.lean), [`Number.named_finite`](Certificate/Named.lean) |
| The BLBMS limit lies below a finite child of iBLP `0302`. There is a unique diagram of its rank below `0302`. | [`Placement.bounded_child`, `Placement.exact_point`, `Placement.cut_equivalence`](Bound/Placement.lean) |
| The whole BTBMS order embeds below BLBMS `()(1^(2)())`. | [`Comparison.bt_wellOrder`, `Comparison.belowShell`, `Comparison.bt_lt_bl`](Compare/Strict.lean) |
| The BTBMS cut at `3211` realizes the weak $\omega$-Y limit. | [`Comparison.omega_eq_cut`](Compare/Placement.lean) |
| Prefixing in BTBMS gives lower bounds for sums and products by powers of $\omega$. | [`Interval.sum_le`](Interval/Sum.lean), [`Interval.power`](Interval/Power.lean) |
| One actual BTBMS term bounds every finite iteration of the next epsilon number. | [`Interval.limit_le`](Interval/Limit.lean), [`Interval.witness`](Interval/Witness.lean) |
| Both the order types and the keys of the iBLP diagrams satisfy the stated comparisons. | [`Interval.interval`, `Interval.keys_interval`, `Interval.below03011`](Interval/Bounds.lean) |

The [three-sorted calculus](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ThreeSort/Tower.lean) is `Tagged.T 1`. Its comprehension formulas allow one universal block of family quantifiers, arbitrary quantification over the two lower sorts in the matrix and free parameters. The two presentation conventions are `Fragments.size convention` and `Fragments.size Primitive.reading`.

## Reproduce the direct proof

Run the commands in this directory. The finite rules and the executable for cross-checks can be built independently of the research checkouts.

```sh
lake build BLBMS
lake build audit_blbms
```

For the comparison, use Python 3.9 or later, Git, Lean and Lake as specified in `lean-toolchain`. These commands keep the dependencies outside this repository. You can supply existing pinned checkouts instead.

```sh
deps=$(mktemp -d)
git clone https://github.com/Phyrion1343/WO-PTO-Lean.git "$deps/pto"
git -C "$deps/pto" checkout --detach b4dc2463930f30eea58652e6055ad94e9380e1be
git clone https://github.com/zball-bz/IBLP-PTO-Lean.git "$deps/gap"
git -C "$deps/gap" checkout --detach 22a16f5008816ea8c52de9e37b3748202c3b0102
curl -fL -o "$deps/IBLP030.lean" https://raw.githubusercontent.com/hzyhhzy/laver-table-results/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean
(cd "$deps/pto" && lake exe cache get)
python3 verify.py --pto "$deps/pto" --gap "$deps/gap" --iblp "$deps/IBLP030.lean" --prepare --jobs 4 --with-upstream
```

- `--direct` verifies the direct proof and the presentation results without the separate ordinal calibration. The proof uses model and calculus modules, including basic iBLP dependencies. This mode excludes `ZThree.Equality`.
- `--list` checks the source versions and prints the external Lake targets. Omit `--prepare` when those targets are already built. Use `--temp` to choose the parent directory for a fresh build.
- The driver normalizes CRLF to LF, checks the source digests and compiles the local modules and the IBLP-PTO-Lean dependencies in a fresh directory. It invokes the pinned `Replay.lean` from WO-PTO-Lean. `--with-upstream` adds a second replay that includes the imported WO-PTO-Lean declarations. The prebuilt Lean and Mathlib environments remain trusted.
- The terminal axiom reports may contain only `propext`, `Classical.choice` and `Quot.sound`. The replay driver lists compiler-generated `_unsafe_rec` execution copies separately. Their logical recursive definitions and proofs are checked by the kernel.

## Reproduce the BTBMS and iBLP comparison

Keep the preceding shell variable `deps`. The full comparison also uses ordinary BTBMS, TBMS-1Y-Lean and the weak $\omega$-Y cut theorem.

```sh
git clone https://github.com/zball-bz/btbms-formalization.git "$deps/btb"
git -C "$deps/btb" checkout --detach 4f31c78af5b13e779a2a98c2e93db511be2ef83d
git clone https://github.com/Phyrion1343/TBMS-1Y-Lean.git "$deps/tb1"
git -C "$deps/tb1" checkout --detach be6ab829f27091d9d98b2e09d3d5532cc7a159e2
git clone https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211.git "$deps/weak"
git -C "$deps/weak" checkout --detach af781a53d4b69c981321c2ca445356931ba1903e
python3 verify_chain.py --pto "$deps/pto" --gap "$deps/gap" --iblp "$deps/IBLP030.lean" \
  --btb "$deps/btb" --tb1 "$deps/tb1" --weak "$deps/weak" --prepare --jobs 4
```

- `verify_chain.py` includes `Compare` and `Interval` and compiles the imported WO-PTO-Lean modules from source. The complete closure consists of 5,623 modules, including 466 from this repository.
- `--bt-only` verifies the strict embedding with the ordinary BTBMS finite lemmas and without a Mahlo assumption or `ZThree.Equality`. In this mode `--tb1` and `--weak` may be omitted.
- `--keep <new-directory>` retains a fresh build. `--jobs` sets the number of concurrent Lean processes. The driver compares the inputs before and after compilation and submits the modules in topological order to the same kernel replay. A file supplies the names to avoid the Windows command-line length limit.
- The proof only needs $R(030111)\le\lim(\text{weak }\omega\text{-Y})$. The reverse inequality and the [exact cut at `()(1^(2))(2)`](../btbms-cut.md) remain paper results.

## Check the implementation against NER

The [fixture generator](checks/fixtures.cjs) uses the [archived NER script](../../../external/BLBMS/BLBMS-v2.ne-rewritten.js). On Windows, `.lake/build/bin/audit_blbms.exe` can also be run directly.

```sh
node checks/fixtures.cjs 5000 36 fixtures.txt
lake exe audit_blbms fixtures.txt
```

The [checker](checks/Replay.lean) compares scan tables, vertices, depths, parent references, stars, normalization and forced insertions for nine seeds and 20,000 fundamental-sequence operations. These are finite tests. The formalized semantics are those of [Completion](BLBMS/Completion.lean). The correspondence with JavaScript has been checked on samples only.

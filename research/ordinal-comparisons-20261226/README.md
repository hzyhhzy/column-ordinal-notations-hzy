# Ordinal comparisons across notation systems · [中文](README.zh-CN.md)

[Comparison table](ORDINALS.md) · [Searchable HTML](ORDINALS.html) · [Excel workbook](ORDINALS.xlsx) · [Proof guide in Chinese](README.zh-CN.md) · [Pinned sources](sources.json)

Each row gives the same order type across systems, or explicit lower and upper bounds. The two chains above iBLP `030112000111111111120001` are ordered separately. Download the HTML to filter the table offline. The proof links in the HTML use the directory layout of this repository.

## Results and scope

The comparisons concern strict initial-segment order types on the generated standard domains. Limits exclude the external top. SRD denotes SRPD with the implicit root. Y denotes 1-Y and ω-Y uses weak magma without extraction. BTBMS uses one-based column addresses. In the iBLP column, `0221` abbreviates `initial[0][2][2][1]`. Brackets group a multi-digit index.

| Comparison | Result in the manuscripts | Derivation |
|---|---|---|
| ARD and ARD2 | lim(Y) < lim(ARD) < lim(ARD2) < ω-Y(1,5) < lim(ω-Y) | [Lower bounds](papers/ard/G-mixed.md) · [Two-band upper bound](papers/ard/ARD-two.md) |
| Y(1,4) | BTBMS `()(1^(2,2),1^(2))` | [Upper](papers/y_btbms/upper.zh.md) · [Reverse](papers/y_btbms/reverse.zh.md) |
| lim(Y) | BTBMS `()(1^(2,2)(2))` | [Integer terms and supremum](papers/y_btbms/integers.zh.md) |
| lim(SRD) | Y(1,3,4,2,5,8,10,4,9,14,17,10) | [Strict tables](papers/srd/reflection.md) · [Interpretation](papers/srd/compiler.md) · [WO spectra](papers/iblp/weak-bridge.md) |
| lim(TBMS), lim(Y), lim(ω-Y) | iBLP `0221`, `02`, `030111` respectively | [0221 lower](papers/iblp/0221-lower.md) · [0221 upper](papers/iblp/0221-upper.md) · [02, upstream Lean](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/OneYExact.lean) · [030111](papers/ard/IBLP.md) |
| lim(BTBMS), lim(BLBMS v2) | iBLP `030112000111111111120001` < lim(BTBMS) < lim(BLBMS v2) < iBLP `0302` | [Endpoint and proof](../blbms/interval.zh-CN.md) · [Lean](../blbms/lean/Interval/Bounds.lean) |

**Open comparisons.** The [reverse lookup](papers/iblp/leaf.md) for BTBMS `()(1^(2,2))` and the [BTBMS value](papers/y_btbms/owner.zh.md) of Y(1,3,4,3) have bounds only. [SRD(1,2,4,8,4,2) lies above the Y term ending in 8](papers/srd/two.md) and [at or below the one ending in 9](papers/srd/lower-E-to-A.md) on the same prefix as the SRD limit. The [single-rank criterion](papers/srd/cover.md) leaves the equality open. The iBLP locations of the SRD, e0MN, BTBMS and BLBMS limits and of PTO(KP + ω₁) are intervals. The new lower bound is the supremum of the finite iterations of next epsilon, starting at `030111`. It is also strictly below `03011`.

The [BTBMS embedding and both iBLP bounds](../blbms/lean/README.md) have Lean proofs. The [precise cut equality](../blbms/btbms-cut.md) remains a paper result. The other new paper arguments await independent review. The Chinese manuscripts retain intermediate bounds and hypotheses. Some inputs are upstream Lean results. The scripts in this directory check finite instances and source identities.

## Reproducing the checks

Run in this directory with Python 3.10+, Git and Node.js 24. The first two commands work offline with this repository alone. The third fetches the two pinned dependencies for the table and integer checks into the ignored `tmp/refs` directory. Run `python -B prepare.py --fetch all` for all six external test dependencies. Omit `--fetch` to check existing copies only.

```sh
python -B table/rows.py
python -B papers/srd/cover.py 360
python -B prepare.py --fetch table
node table/view.cjs
node table/check-interval.cjs
python -B table/check_xlsx.py
node papers/y_btbms/integers.cjs
```

`table/view.cjs` rebuilds the Markdown and HTML from [the common data](table/ordinal-data.cjs). The workbook is an export of the same rows. With the full dependency set, `python -B audit_sources.py` checks the pinned iBLP source closure. This operation does not invoke Lean. See the [manuscript inventory](manuscripts.txt) for SHA-256 digests of the Chinese papers after LF normalization.

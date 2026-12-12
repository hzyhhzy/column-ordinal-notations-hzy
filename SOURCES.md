# Sources, versions and licenses · [中文版](SOURCES.zh-CN.md)

## WBM-C (2026-12-13)

[WBM-C](research/wbm-c/README.md) adds whole-segment copying and local addresses to this project's WBM. The Python and NER implementations run independently. The NER registration ID is `wired-bashicu-matrices-cantor-20261213`, so it can be installed alongside WBM. The three fundamental-sequence hooks use one function. The [integration test](tests/wbm-c/ner.cjs) uses the same NER revision as below.

The [separate Lean entry point](lean/WBM-C/README.md) imports 28 original WBM modules. See the [full inventory and axiom reports](lean/WBM-C/audit.json). The [order-type proof](proofs/paper/wbm-c/order.md) uses the WBM matrix and finite-order arguments, with the same external BMS references as WBM.

## WBM (2026-12-13)

[WBM](research/wbm/README.md) is a new notation developed for this project, with original Python, NER and Lean sources and bilingual papers. The NER registration ID is `wired-bashicu-matrices-20261212`. All three fundamental-sequence hooks use the same function. The [integration test](tests/wbm/ner.cjs) exercises registration, trees and expansion on [the pinned NER revision](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62).

- The underlying parent matrices use whole-block BMS. See [Rachel Hunter's Lemma 2.5](https://arxiv.org/html/2307.04606v3#S2).
- The BMS limit identification and the idea of a descent adversary in the lower bound come from [Adam P. Goucher's proof](https://github.com/apgoucher/z2_eq_bm4) and his [MathOverflow answer](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z#518402). The exact finite-row identification uses the [open-forest proof](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/FORESTS.md).
- Higher WBM levels transport a pair on one path to handle higher-order comprehension. Their finite-order bounds are independent of the cited BMS order-type equalities. Lean uses the 4.33.1 standard library with a [separate source and axiom receipt](lean/WBM/audit.json).

## StepMS and the branching matrix systems (2026-12-09)

The repository owner @hzyhhzy and fable5.2 co-created StepMS.

The [StepMS expander](notations/StepMS/StepMS.ne-rewritten.js) is a byte-for-byte copy of the supplied `StepMS.ne-rewritten.js`, registration ID `stepms-open-v01`. This release uses the pointer view and default `FS`. Both `FS_short` and `FS_alter` alias that same function. The status comment in the original JS predates the comparison proof. The [Python implementation](notations/StepMS/open_stepms.py) is a port prepared for this repository.

The [whole-system comparison](research/stepms/comparison.md) uses the default NER rules in [BBM.ts](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/BM-like/BBM.ts) (Branching BMS) and [BTBM.ts](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/BM-like/BTBM.ts) (BTBMS). The underlying BTBMS well-ordering result is credited to @Asheep233. The paper specifies which finite structural properties it uses. The [SRD localization](research/stepms/srd-cut.md) uses the repository's [implicit-root SRPD expander](notations/SRPD/SRPD.ne-rewritten.js). Both comparisons are paper proofs.

## BLBMS v2 and BTBMS (2026-12-07)

- **@142857cs introduced BLBMS.** The [BLBMS v2 expander](external/BLBMS/BLBMS-v2.ne-rewritten.js) is the supplied `blbms_v2 (1).js`, registration ID `blbms-v2`. The filename changed, and the bytes and line endings are preserved. Its SHA-256 is `cbc903b931f08dda752dfa0e09738ca50d8c68b3eb75283315183dfcca77c7e6`. No separate redistribution license was identified in the supplied script.
- **@Asheep233 wrote the underlying BTBMS well-ordering proof.** The [BLBMS volume](research/blbms/well-ordering.md) draws on its ordinal labeling and reflection methods. Reference [3] of Part A refers to the supplied `BTBMS_Z4_upper_bound.pdf`. Fixed targets and truncations also draw on the independent reconstruction `BLBMS-v2-independent-reconstruction-2026-11-08.pdf`. The two external manuscripts are cited without bundling them.
- The [comparison volume](research/blbms/btbms-cut.md) uses default `FS` from `BTBM.ts` and cites finite combinatorial lemmas in a [pinned revision of zball-bz/btbms-formalization](https://github.com/zball-bz/btbms-formalization/tree/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS). Part E, Section 10 provides source locations. Those Lean results do not certify the cross-system proof in this repository.

The papers consolidate the 2026-12-07 research manuscripts from `blbms-zfc`, `blbms-pi21` and `btbms-into-blbms`. The well-ordering volume includes the finite arguments and the third-order interpretation. The comparison volume arranges the proofs by dependency. Part D extracts the two lemmas used from Section 4 of the terminal-column manuscript. Exploratory runs and unresolved neighboring equalities are excluded.

## BTnSS fixed-row BMS comparison (2026-10-22)

The [BTnSS/BMS collection](research/btnss-bms/README.md) imports the completed paper comparison and its finite-combinatorial dependencies from the local `bt3ss-bms-comparison-20261019` and `btnss-wellorder-20261013` research snapshots. The [manifest](research/btnss-bms/MANIFEST.json) records original/collected hashes and the exact sections 1–3 excerpt from the earlier main paper. Its later model interpretation and large-cardinal proof are not imported or used as premises. The English main proof is a translation of the collected Chinese proof; local supporting manuscripts retain Chinese. Navigation, display-math delimiters and superseded project-status wording are adapted explicitly.

Both rule sources match NER commit `c539d8f68c5553da2d681c1251ea443b6b735e62` (ignoring line endings), with hashes and permanent source links in the manifest. Hunter's BMS well-ordering paper is cited, not redistributed. The historical finite-audit receipt is retained with LF line endings and is not a new mathematical certificate. No private PDF, external implementation, experiment suite, notation kernel or Lean project is added. The included collector and integrity validator only support provenance and packaging checks; no new license for external material is inferred.

## Laver lower-bound Lean formalization (2026-11-06)

[laver_table_lower_bounds/lean](laver_table_lower_bounds/lean/README.md) imports the completed direct Lean proof of the conditional original-BM4 bound `q(5) exists => q(5) > F_(lim(BMS)+omega+1)(3)`. Mathematical source files are unchanged apart from LF normalization; [provenance](laver_table_lower_bounds/lean/PROVENANCE.json), source-hash verification and portable bounded build tools are included. Eight finite BM4 combinatorics modules originate in EgoFakeFantasy/BMS-Well-Ordering-Lean; their exact source/package hashes and attribution are recorded [separately](laver_table_lower_bounds/lean/YesMetaZFC/VENDORED.md). No upstream abstract well-ordering or set-theoretic interface is assumed. This certifies neither the archived stronger bounds nor an encoded ZFC syntactic derivation. It adds no license grant for upstream material.

## Laver lower-bound collection (2026-10-18)

[laver_table_lower_bounds](laver_table_lower_bounds/README.md) collects the three requested research routes and their local proof dependencies. Its manifest records original and collected hashes, relocated links and the line ranges of obsolete prescribed-input paragraphs omitted from the reading editions. The three main papers derive the natural-input statements explicitly. Original research files remain outside the repository unchanged. The original user-supplied IBLP kernel and the local parent-table BMS reference are pinned for bounded replay; no external PDF or new Lean theorem is imported. See the collection's [bibliography and attribution](laver_table_lower_bounds/BIBLIOGRAPHY.md).

## CDMN naming, rule revision and source scope (2026-10-10)

CDMN means **Compact Deep Mountain Notation**, the strict-guard candidate previously named **CDM** in the `compact-fs-design-20261008` research snapshot. Names, filenames, registration ID, displayed top and JS factory are now consistently CDMN; the former name is recorded here only as provenance. The original research files are preserved outside the package.

[Provenance](notations/CDMN/provenance.json) pins the local JS core, adapter, bundle builder, independent Python core, generated NER file and regression fixtures. The current rule is the `cdmn-prefix-fs-20261009` prefix-zero revision: JS and Python delete the active copy layer's last column at index zero, while all positive-index operations, canonical strings and strict source thresholds remain unchanged. This is a mathematical zero-index change, not just renaming or presentation. Historical zero-labelled fixture paths have been replaced by paths under the current rule without changing their target graphs. Four views remain: BTBMS-style (default), List, Full List and natural-row Count Sequence. The deterministic bundle uses the new prefix-rule registration ID; Python requires only the standard library.

The bilingual definition and [finite-properties manuscript](proofs/paper/cdmn-properties.md) collect the current rule, a finite old/new reachability simulation from `cdmn-localization-20261009`, retreat/order/size arguments and the paper BMS lower bound. The [research index](research/cdmn/README.md) also includes the exact BMS sibling-code comparison from `cdmn-s2-bms-20261009` and the minimum-depth and local well-ordering manuscripts from `cdmn-four-hour-bounds-20261010`, with English companions and explicit unresolved comparison boundaries. The older dilation proof is version-labelled: its short zero-only macros apply to the legacy rule; only existence of a finite simulation transfers to the current rule, not that path-length bound. Four older JSON reports and recent historical verification receipts are separated from current bounded tests. No global well-ordering proof, Lean proof, independently audited weak-KP bound, public-browser validation or whole-system embedding is added. No new license is inferred; other notations and existing proof snapshots are unchanged.

## DQDN packaging (2026-10-06)

[DQDN](notations/DQDN/README.md) preserves the 2026-10-05 `zomega-column-research-20261005` incremental-generator edition. [provenance.json](notations/DQDN/provenance.json) lists 34 imported implementation, test and Chinese-manuscript files with original/package hashes and adaptations. The NER file is unchanged byte for byte, including ID, defaults and four views. The Python helper `lambda_columns.py` is included locally; the only runtime dependency adaptation is removal of `lcdn.py`'s old sibling-directory path injection. Test NER imports are repository-relative. One witness-range error message was clarified without changing formulas or rules.

New material consists of the validated `standard.py` frontend, a bounded replay runner and frontend tests, bilingual usage/definition/proof/index documents and English research companions. The full Chinese mathematical derivations are retained; status banners and references are updated rather than presenting old future-work notes as current instructions. The long location manuscript's English companion is explicitly condensed. No original research file is moved or deleted, and no recovery script, private PDF, huge default example or obsolete notation frontend is included.

Mathematical sources are linked where used: Girard and related functional-interpretation work; Hunter's BM4 argument; Montalbán–Shore conservativity; the cited System T dialogue-tree result; and Buchholz's original tree/rank conventions. Their papers are not redistributed. The collected DQDN results are paper arguments, not independent referee or Lean certification; the existing weak-KP upper bound is not asserted for DQDN. No new license is inferred. Other notations, Lean projects and PDF snapshots are unchanged.

## CTN naming and source boundary (2026-10-01)

[CTN](notations/CTN/definition.md) means **Comprehension Table Notation**. It packages the linear-limit research edition previously named CTN2. The original CTN frontend is retired and not included as a competing definition. Original research files outside this repository were not deleted or overwritten.

The source snapshot is `ck-pseudo-notation-20260927`, with small-ordinal work updated on September 28. [provenance.json](notations/CTN/provenance.json) records the six original/package implementation and fixture hashes and every adaptation: renamed JS labels/ID/help, the former CTN2 Python frontend renamed `ctn.py`, and extraction of the unchanged common logical checker as `ctn_table.py`. The obsolete frontend following that checker is excluded. The sparse generator/helper only change their imports and names; the exact numeric ω^ω certificate is retained in compact JSON. No approximately 70 MB raw word, ZIP, temporary output or private path is included.

Bilingual definitions combine the finite checker and current frontend into a self-contained account. The [CK initial-segment manuscript](proofs/paper/ctn-well-founded-part.md) combines the existing logical-tree and padding arguments; the small-ordinal documents preserve the earlier paper calculations. This is packaging and translation, not independent referee certification. Harrison's theorem and the hyperarithmetic closure of ω-models are credited in the paper; their PDFs or source code are not vendored. CTN is globally ill-founded and has no Lean project. No new license is inferred by this addition; the repository's license boundary below remains unchanged.

The [finite-validation receipt](tools/ctn-validation.json) pins the actual packaged code and tests. The test fixtures/grammar oracle no longer import an obsolete CTN expander or a private NER checkout. A standalone registration stub replaces the historical local-host harness; this run therefore makes no live-browser integration claim. Other notation and Lean source files are unchanged.

## SRPD and TBMS research packaging (2026-09-28)

[SRPD](notations/SRPD/definition.md) is a parent-list coordinate presentation of an existing RPD segment, also presenting ordinary e0MN below `1,3`; it is not a claim to have reinvented e0MN. Both e0MN editions remain credited to @test_alpha0. NER and Python come from the local `m13-lists-20260926` research snapshot, with their rules and UI unchanged. The [provenance manifest](notations/SRPD/provenance.json) pins the original and packaged hashes of both implementations and two regression fixtures.

The bilingual rules and [common-segment argument](notations/SRPD/correspondence.md) explain the implicit root, finite bottom and top-index shift. The [SRPD/TBMS summary](research/srpd-tbms/README.md) organizes the two final carrier routes rather than independently re-auditing the simulation. The [final-route material](research/srpd-tbms/archive/README.md) retains 25 required proof/lemma manuscripts, 39 runtime/checking files, 2 route-specific verification records and 7 upstream source/compiled files: 73 individually pinned items, plus bilingual guides and replay tools. [Source records](research/srpd-tbms/source-records.json) and the [manifest](research/srpd-tbms/archive/manifest.json) distinguish original and packaged hashes.

Pruning removes unrelated historical copies from Git; original research files remain outside it. The required truncation lemma retains original §§1–3 only; optional obstruction and candidate-search sections are explicitly omitted. Each edit is recorded in the manifest. Retained lemma bodies, mathematical kernels and budget assertions are unchanged; earlier banners, link relocation, private-path redaction and portable-loader edits remain documented. Third-party code retains its [attribution and unresolved licensing boundary](research/srpd-tbms/archive/vendor/README.md). Other notation kernels, papers, Lean sources and receipts are unchanged; no certificate scope is added.

## FMP addition (2026-09-23)

FMP is a project-authored research notation, not a renamed copy of IBLP or deferred DMP. The [provenance manifest](notations/FMP/provenance.json) pins the selected 2026-09-20 full-completion implementation and the packaged hashes. Both Python modules are byte-identical to that snapshot. NER changes are confined to the display name, proof-status help and two initial examples; its mathematical functions, five views and resource guards are unchanged. Its original registration ID is retained for saved-data compatibility.

The bilingual definitions and [well-ordering paper](proofs/paper/fmp-well-ordering.md) are new publication editions of the existing research arguments, with the later internal-extension and minimum-bad-cap details incorporated. The proof is in ZFC + I3 and is not Lean-certified or independently refereed. It does not enlarge any existing Lean receipt or claim a weak-KP proof. The paper cites the IBLP manuscript, Dougherty and Goldberg with public source links; no third-party PDF or private manuscript is redistributed. Existing project-license boundaries remain unchanged.

## BMS lower-bound source (2026-09-23)

The separate 2026-09-23 [BMS-to-FMP comparison](proofs/paper/bms-le-fmp-12242444.md) republishes the eight-column carrier argument directly for original FMP, with a new five-raw-column/full-completion calculation and closed-band proof. No output-length reindexing or private deferred-completion dependency is imported. Its numerical BMS test reference is newly written from the mathematical rule, not copied from an unlicensed external implementation. The already collected BMS parent lemma remains an explicit mathematical dependency; no new Lean theorem or optimality claim is added.

## Comparison and expander import (2026-09-20)

The [comparison catalogue](research/order-comparisons/README.md) packages selected pre-existing paper manuscripts in their original language. Their links and private machine paths were normalized; historical evidence and conditional hypotheses remain explicit. [The import manifest](research/order-comparisons/import-manifest.json) records original and packaged hashes. External supplied source PDFs and unrelated PPS4S material are not bundled.

ACD, CSD and ICP are local research designs, supplied here with bilingual Markdown rules and their existing NER/Python kernels. No global well-ordering theorem is added for ACD or CSD. ICP is known non-well-ordered: its packaged Python docstring and NER help were updated to state the existing counterexample, without changing executable mathematical rules. The CSD local-clock module has only a documentation-reference update. The ICP counterexample manuscript's original hashes identify the pre-packaging version, while the manifest records both versions.

**e0MN and strong e0MN were invented by @test_alpha0.** Their [external directory](external/README.md) contains the 2026-09-17 ordinary fast-counting release and the 2026-09-19 new-strong fast-counting release. Original `Made by test_alpha0` credit remains, and a header clarifies authorship. Counts/acceleration are local additions; the original expansion, comparison and geometry functions are unchanged. The new strong input was `strong_e0MN (1).js`, not the older `strong_e0MN.js`; implicit coefficient 1 participates in its transport. No source-folder absolute paths are published.

**License boundary:** these e0MN artifacts were provided for research and are now included at the user's request. This import establishes attribution and version identity, not a redistribution license. No applicable license for the supplied originals was confirmed; permission must be checked before public redistribution. This step does not choose a license, commit, or push. Existing third-party cautions below continue to apply.

2026-09-17: default ARD2 is now the skyline edition. The 21 original mathematical modules moved to `lean/ARD2-legacy/src/` without source-hash changes; seven new modules explicitly reuse that semantic backend. Legacy/new exact closures are 51/57; the aggregate contains 338 modules. Old manuscripts, programs and five displays are retained, with unchanged provenance boundaries. See the [new project](lean/ARD2/README.md); exact isomorphism remains a paper result.

## CWY-family addition (2026-09-17)

The three NER files are byte-identical copies of the selected local releases:

| Script | SHA-256 |
| --- | --- |
| `notations/CWY/wY-CWY.ne-rewritten.js` | `c2c1c3c9f83d7b69588e95b53503e6d42c86c092aac170c2db6ffce2d5ca61f5` |
| `notations/CWY2/CWY2.ne-rewritten.js` | `02b4f334f4c84d5c088a740d0f0a33fee1e1821105bb1dc8baf9228ca0a1a3ee` |
| `notations/Omega-CWY/Omega-CWY.ne-rewritten.js` | `4750912d8fb926c05f49476ba5408bb7a51e444849509411bf4e377423429414` |

CWY's file retains original wY expansion and adds the root-stretched CWY view; it is not an implementation of the shifted-seed, finite-bound CWY rule. The two included standard-library Python modules implement that mathematical version. CWY2's direct core and optional geometry views are distinct: expansion does not reconstruct a mountain. Its frozen “equivalence pending” comments predate the included [equivalence manuscript](proofs/paper/cwy2-equivalence.md). Ω-CWY retains the approved D[b+1] rule, three views, partial exact count prefixes and complete diagrams; its readable modules and local-only builder reproduce the bundle exactly. It has no whole-domain well-ordering theorem.

CWY and CWY2 contain source adapted from [ne-rewritten](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62), local base revision `c539d8f68c5553da2d681c1251ea443b6b735e62`, particularly `src/notations/Y/Omega_Y.ts`, `src/notations/draw_mountain_util.ts`, and utilities. The working source had local adapter changes; the bundle hashes, not a claim of an untouched upstream checkout, pin these artifacts. Original wY credit remains Yukito/Naruyoko as recorded by NER. The old build-path comments identify historical provenance, not public build instructions. No full host application, user data, browser state, dependencies or private research checkout is included.

**Redistribution caution:** the inspected upstream tree has no LICENSE, COPYING or NOTICE file, and its package manifest declares no license. Retaining attribution is not a license grant. These requested local artifacts include upstream-derived code; verify permission or an applicable license before public redistribution. This integration does not select a license or push anything.

The CWY definition packages the existing highest-profile, root-stretch and internal-bound paper arguments. The CWY2 paper packages the existing termwise equivalence proof and its explicit finite-lemma dependencies on the user-supplied *Well-foundedness of the Weak-Magma omega-Y System in KP with an Uncountable Ordinal* (`omega-Y-Weak-Magma-KP.pdf`). That private manuscript is not redistributed, newly independently audited in full, or relabeled as a Lean certificate. Ω-CWY includes only its existing rule and local-fragment arguments. None adds to the seven Lean-certified systems.

2026-09-16 update: default ARD is the skyline simplification; the old kernel remains in ARD-legacy. The new Python and seven private Lean modules are newly authored; its well-ordering closure has 56 modules. Earlier unchanged-core ARD notes below refer to ARD-legacy. Current rules and proof scope are in [ARD](notations/ARD/definition.md).


This package is the 2026-09-14 source snapshot for [column-ordinal-notations-hzy](https://github.com/hzyhhzy/column-ordinal-notations-hzy). Source and proof boundaries are part of the package, not claims removed for presentation.

## Notation implementations

LRD and Ω-LRD3 remain byte-identical to their selected working versions. RPD and ARD now add text and triangular-table adjacency displays and updated registration metadata. Each embeds its entire previously published script from commit `542d47a` unchanged (verified after line-ending normalization); expansion, comparison, existing displays and original resource guards are preserved. The new views have their own complete-output guards. The hashes below pin the delivered bytes.

| Script | SHA-256 |
| --- | --- |
| `notations/WBM-C/WBM-C.ne-rewritten.js` | `9118c48b0f279974afa9d3ff17b615237f0951d44ecab042d7e0a416a510e685` |
| `notations/WBM/WBM.ne-rewritten.js` | `2cf1ecbd4dd7a97840e3b9363acba4a94132aac707f334cb72521984731fc5b1` |
| `notations/StepMS/StepMS.ne-rewritten.js` | `8fee0cf9c15a6244fab3a1c755a6c158323120d3904619bd4e73291ad40eda06` |
| `notations/RPD/RPD-mountain.ne-rewritten.js` | `447eaed4e88604a29ba4ccef329b05c57ef30d935b0a31166ff519805e352026` |
| `notations/LRD/LRD.ne-rewritten.js` | `394fe4763e82708a99d66c2d88d3926c86c4be92ec35174b9205a292550740b1` |
| `notations/Omega-LRD3/Omega-LRD3.ne-rewritten.js` | `fe33b1a35891e9efb9eb5932ab94456053769b6b58df41ea9f36eb57a262f3ab` |
| `notations/ARD-legacy/ARD-arcs.ne-rewritten.js` | `1b80215f80c7797c1891e0c197c4ca8470cd43e9ed86d68cfb7b2b760e8d7930` |
| `notations/ARD/ARD.ne-rewritten.js` | `7cf745079c90e0f127b06c50c8082f81c16600aa9a76fb712f50cfa8d2b955b0` |
| `notations/IPD/IPD.ne-rewritten.js` | `acc1a1c2ae260da9be7d13e14ac17d84a92679f82efe97aa85cd0e3b072f6011` |
| `notations/ARD2/ARD2.ne-rewritten.js` | `e0d4eb14056ee54a6d4a8d2475241469ba33f07d38c406cfa9b20c648407380d` |
| `notations/SPD/SPD.ne-rewritten.js` | `d693c23564a766ecbbe3072cd200632c49b490d47d18428e1310ea438e85f266` |

RPD is the current column-comparison version with mountain and adjacency displays, not the earlier history-ordered notation. Its browser menu name is `RDP`; the notation and file names remain RPD. LRD uses its fixed ordinal polynomial rows. Ω-LRD3 uses the inclusive packet through index `b` and its single-column seed tower. No other Ω-LRD implementation is included.

ARD means *Anchored Row Diagrams*. It uses earlier-column addresses as row anchors and moves all four edge coordinates. The selected standalone browser script is the arc-view version, including circled/capsule root labels; its mathematical rules and resource guards were not changed for this addition. Its Python module retains the readable `AnchoredRows` class and maximum-root compression. The earlier mountain-only ARD renderer is not included as a duplicate implementation.

IPD means *Iterated Profile Diagrams*. Its zero-start JS and readable Python are byte-identical to the proved reference versions. `notations/IPD/ipd.py` has SHA-256 `12d3f08fd38fc51aa78b9972bae2d5e02fc8efc09de085a9b1752880948ebab1`. It relocates ROOT/SELF references inside all nested heads, retains list/count/complete-tree displays, and uses identical `FS`, `FS_alter` and `FS_short` rules. Frozen historical comments are superseded by the current paper. No experimental TPD or wY comparison draft is included.

ARD2 is the full-context variant of Anchored Row Diagrams. The new readable `ARD2` Python class and NER script use both row and root SELF coordinates and generate roots through the seam itself. They retain exact list/count/arc/text-adjacency/table-adjacency displays; the local counter is specific to the two-SELF rule, not the old ARD shortcut. Neither older notation sources nor their rules were changed. During the Lean subproject reorganization, two explanatory source paths in the NER script and one docstring path in Python were updated; the mathematical and rendering algorithms were not changed. ARD2's implementation files are therefore not byte-identical to commit `e2bdd08`. The Python file now has SHA-256 `05a9b14d9897db8e64e2c907eb3d3e326e6768600e1c7fcb27cd336990fb2e68`; the other five notation implementations and the twenty earlier PDFs remain byte-identical to that commit.

SPD means *Slot Profile Diagrams*. The fixed 2026-09-14 version uses four-integer relations, highest visible head fibers, LATENT low packages, a strictly guarded connector, typed carry only after the first block, and complete pure-source copies. The shared recursive heads are derived from actual earlier columns, not supplied as additional tree fields. Neither the experimental refresh/splice variants nor the non-strict connector variant is included. The standalone JS changes only its introductory documentation link relative to the fixed research version; its rules, two displays and resource guards are unchanged.

The SPD Python core and separate standard-count decoder are byte-identical to that fixed version. Their SHA-256 values are `c3f72538aa71f8b4f43cf593d00731bfff38cafa3705462d1736de203591b826` (`spd.py`) and `34e8a7a26a225c3d2dbd837baad3805fd02436b071faa356852524e5d0fdf075` (`spd_count_decode.py`). The decoder can decide standard membership when its budget suffices; it never treats a timeout as a negative answer. The published tests use a self-contained tuple oracle, not imports from a private research directory. All six earlier notation implementations and all seven Lean projects are unchanged by this addition.

The Python files expose independent standard-library mathematical cores. RPD and LRD were adapted from existing simple cores; Ω-LRD3 was packaged from its rules and independently checked against the earlier finite-tuple reference in `tests/omega3_tuple_reference.py`. Those three implementations do not contain truncation rules or decide standard-domain membership. Bounded tests are evidence about implementation agreement, not a universal interpreter-equivalence theorem or a substitute for well-ordering proofs.

The host application is [ne-rewritten](https://smilelee-lyx.github.io/ne-rewritten/). Apart from the specifically disclosed CWY/CWY2 derived snippets above, its application source, user data, and browser state are not copied into this package. Test registration stubs do not constitute a new full browser-integration test.

## Proof sources

The joint paper is a full bilingual presentation of the four-system weak-KP argument, not merely a translated abstract. Its source-manuscript reference is *A Short Proof of 1-Y Well-Ordering in KP with ω₁* (the user-supplied simplified manuscript). The manuscript is **not redistributed**; its identifying hash and the public background references are in the [paper bibliography](proofs/paper/well-ordering.md). Readers do not need a path on the original author's computer.

The separate [ARD paper](proofs/paper/ard-well-ordering.md) extends the finite-demand method to dynamic row references. It includes the guarded relation, closed-height supply, four-coordinate splice, standard-domain argument and weak-theory axiom accounting. Both language versions are full papers. The ordinary Lean implementation constructs the required relation and initial supply rather than taking them as assumptions. The finite-union specification and compressed/full-root comparison bridges are explicit additional theorems, not claims inferred from interpreter tests.

The [IPD paper](proofs/paper/ipd-well-ordering.md) includes the complete direct KP tree-rank argument, bounded recursion, both elementary-height and explicit Bad/Ext witness-closure routes, the actual whole-graph splice and transfer of a set rank out of L. The [correspondence audit](proofs/paper/ipd-fidelity.md) distinguishes the ordinary-Lean mathematical algorithm from the paper source-language and exact JS-pruning proofs. The 40 IPD modules use their existing `IPD...` import names; source normalization is recorded in the manifest. Existing proof modules remain unchanged.

The [ARD2 paper](proofs/paper/ard2-well-ordering.md) gives the bounded pair-priority recursion, four top predicates, pointed-pair endpoint agreement, strong supply, the actual two-SELF splice, and an absolute set rank. Its 21 new Lean modules construct the real relation and witness closure; the joint seven-system audit additionally imports the compressed/full-root bridge. Ordinary Lean is not an object-language KP proof or a proof that ARD2 is larger than ARD or IPD.

The finite Y geometry is pinned to [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/tree/1689b21131b488ec2ba2515bd630360371a2389d), revision `1689b21131b488ec2ba2515bd630360371a2389d`. The package preserves the inherited-ancestry Y definition and explicitly does not claim global equivalence with Naruyoko's original JavaScript. The ordinary Lean proof and the restricted-axiom paper proof have different verification scopes.

The seven Lean proofs now have independent subprojects in the same repository. Their exact source-import manifests are [Y](lean/Y/sources.json) (189 modules), [RPD](lean/RPD/sources.json) (36), [LRD](lean/LRD/sources.json) (41), [Ω-LRD3](lean/Omega-LRD3/sources.json) (44), [ARD](lean/ARD/sources.json) (50), [IPD](lean/IPD/sources.json) (55), and [ARD2](lean/ARD2/sources.json) (51). These are complete per-project closures, including shared dependencies and the extra compressed-root or tree-comparison entry points where applicable, not seven copies of the aggregate closure. Only Y includes the 12 pinned external BMS modules.

The [shared package](lean/shared/sources.json) owns 35 source modules. Its physical source files are reused without duplication; each notation imports only its required subset. Some shared filenames retain historical RPD/LRD/ARD prefixes because those files contain reused finite lemmas alongside their original declarations. File prefixes are therefore not a project-ownership rule. The [layout manifest](lean/layout.json) records each module's owner and repository-relative file; `source` in a source record remains provenance, while `file` identifies the current bundled location.

The [aggregate manifest](lean/sources.json) still covers all 322 modules, and `lean/src` retains only the four joint audit entries. Relocating 306 source files did not change any of the 310 bundled Lean files' bytes or module names. The 161 upstream Y modules are now under `lean/Y/src`; the external BMS sources remain unbundled. Normalized source hashes and original upstream records are preserved. Dependency pins, verification status and the final theorem index are in [lean/README.md](lean/README.md).

The bilingual [SPD manuscript](proofs/paper/spd-well-ordering.md) consolidates the fixed rule's local-rank interface, positive new-parent clause, endpoint agreement and closed-height supply, exact connector splice, minimum-last-label rank, and standard-cone argument. It refers to the included IPD paper for the existing KP rank and witness-closure machinery. **There is no SPD Lean formalization or kernel receipt.** This paper-level addition does not enlarge the scope of the seven-system Lean audit and does not claim an order-type comparison with ARD, ARD2, wY or the whole IPD notation.

## License boundary

- No public license has yet been chosen for this project's original notation code, Python code, papers, or packaging tools. Publishing a repository does not by itself grant an open-source license.
- The 161 unchanged bundled Y modules retain upstream Apache-2.0. A copy is included at [lean/licenses/1Y-Apache-2.0.txt](lean/licenses/1Y-Apache-2.0.txt), and source notices are preserved.
- The separate [BMS repository](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/tree/bae7e3d741f24a56d80da9b99c1345562cd10c2d) has no `LICENSE` or `NOTICE` file in the inspected pinned tree. Its source is **not vendored**; the build fetches the pinned dependency. Do not redistribute it under an inferred license.
- Mathlib and document-rendering packages are external dependencies with their own licenses. Their installed packages, fonts, and compiled caches are not release source files.

No project-wide license has yet been selected. Public availability is not a blanket license grant: preserve the third-party notices above, and review licensing before redistributing additional source material.

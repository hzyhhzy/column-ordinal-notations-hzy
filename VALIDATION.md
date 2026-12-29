# Snapshot validation · [中文版](VALIDATION.zh-CN.md)

## 2026-12-29 · Strict BLBMS v2 bound and iBLP comparisons

- The [direct proof](research/blbms/lean/Bound/Strict.lean) compiled and replayed 654 modules in a fresh directory, including the exact presentation. This route excludes `ZThree.Equality`. The [iBLP calibration](research/blbms/lean/Bound/Placement.lean) uses that equality separately.
- The [full comparison](research/blbms/lean/README.md) includes 466 modules from this repository. The Lean 4.33.1 joint replay reported 5,623 modules and 135,979 distinct declarations. All 546 entries listed outside replay were compiler-generated `_unsafe_rec` execution copies. Kernel replay passed. The terminal axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.
- The [cross-check](research/blbms/lean/checks/Replay.lean) against the original NER implementation covered nine seeds and 20,000 fundamental-sequence steps, with 687,707 output cells. The [endpoint test](tests/blbms.cjs) checked the upper term of the embedding and the smaller term from the cut paper. The [table check](research/ordinal-comparisons-20261226/table/check-interval.cjs) read the two paths from Lean, reproduced the BTBMS witness and children 0 through 16, and checked the three iBLP cells.
- The [Chinese proof PDF](research/blbms/proof.zh-CN.pdf) has 17 pages. Formula rendering and page bounds were checked. The [workbook checks](research/ordinal-comparisons-20261226/table/check_xlsx.py) include leading zeros in addresses.

The finite samples check implementation and notation conventions. The [formal bounds](research/blbms/interval.md) do not use the exact cut equality of the paper. The two explicit iBLP limit addresses remain open here. The repository-wide check still reports 637 existing documentation issues. Its output is byte-for-byte identical to that at commit `0d34093`.

## 2026-12-13 · WBM-C

- [Lean 4.33.1](lean/WBM-C/README.md) compiled 38 modules sequentially in a fresh temporary directory and checked [27 axiom reports](lean/WBM-C/audit.json). Both zero laws are axiom-free. All other reports use only `propext`, `Classical.choice` and `Quot.sound`.
- [Python](tests/wbm-c/check.py) checked 2,452 words and 9,808 expansions with independent forward transport, explicit paths and whole copies. Additional checks covered 18 colour cases and 1,000 associativity cases. Of 1,296 short inputs, 293 were accepted and 1,003 rejected.
- The [cross-language test](tests/wbm-c/check.cjs) checked the same expansions, 20,320 return entries, 2,452 list round trips and 430 KaTeX renderings. The [NER integration](tests/wbm-c/ner.cjs) used the actual registrar and expansion loop for 108 expansions and 21 standardness checks across the three hooks.
- All six pages of the [Chinese definition PDF](notations/WBM-C/definition.zh-CN.pdf) passed bounds checks and were rendered for visual review. See the [bilingual guide](research/wbm-c/README.md) for the paper results on ordinal values and growth.

The release check still reports the same 637 older documentation issues. Comparing its full output with the preceding WBM release leaves one added line, the successful WBM-C receipt check.


## 2026-12-13 · WBM

- [Fresh Lean build](lean/WBM/README.md) passed. Lean 4.33.1 compiled 29 modules sequentially from an empty temporary directory. The 26 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. Theorems include `WBM.strict_well_order`, `WBM.compare_digits` and `WBM.display_injective`.
- [Python checks](tests/wbm/check.py) covered 2,246 reachable words, 8,984 expansions and 10,520 numerical BMS comparisons. Of 1,296 short inputs, 327 were accepted and 969 rejected. Independent forward computation and explicit paths also checked the pairs.
- [Cross-language checks](tests/wbm/check.cjs) compared 8,984 expansions, 12,148 return entries, 2,246 list round trips and 388 KaTeX renderings on the same sample.
- [NER integration](tests/wbm/ner.cjs) verified five source blobs and exercised 96 expansion operations, 15 input checks and all three fundamental-sequence hooks in the actual registrar and expansion loop.

The repository-wide release checker reports the same 637 earlier documentation diagnostics as before this addition. Its only extra output is the successful WBM receipt check.

The finite checks and the [Lean receipt](lean/WBM/audit.json) have separate scopes. The order-type and growth arguments are in the [bilingual papers](research/wbm/README.md).

## 2026-12-09 · StepMS

- `python -B tests/stepms.py` checks 500 reachable terms, 2,000 one-step outputs, 1,000 raw or relative comparisons, and round trips for both input views.
- `node --max-old-space-size=192 tests/stepms_srd.cjs` replays seven distinct diagonal seeds (2 through 8) and 115 SRD source expansions using the packaged expanders. For 75 edges every right cut is also replayed natively. The run used 16,195 native StepMS steps and used the paper's right-cut lemma for 468 other trims.
- `node --max-old-space-size=192 tests/stepms_limits.cjs <NER-checkout>` uses the pinned NER checkout and its TypeScript dependency. It checks four source Git blobs, 10 seed indices and 48 shifted-seed identities. It replays 27 complete target paths for each of StepMS→BBMS, BBMS→BTBMS and BTBMS→BBMS, totalling 190 target steps.

The repository-wide release check reported the same 637 documentation diagnostics before and after this addition (language counterparts, title links and existing broken links). The StepMS additions passed the checks that apply to them.

These are bounded checks. The [comparison paper](research/stepms/comparison.md) and the [SRD localization](research/stepms/srd-cut.md) state the universal arguments and the well-ordering input.

## 2026-12-07 · BLBMS v2

The [collection](research/blbms/README.md) contains two paper proofs. Run `node --max-old-space-size=256 tests/blbms.cjs` from the repository root. The test replays all 23 steps to `()(1^(2))(2)`, checks its children at indices 0 through 8, distinguishes the two displays of the first positive child, and checks raw versus completed copies in the star example. It passed with the original script whose SHA-256 is pinned in `tools/check_release.py`. The test does not establish a transfinite result.

The Chinese PDFs contain 23 and 36 pages respectively. The build rendered 1,234 distinct formulas. All 59 pages were rendered for review and passed the page-boundary checks. To regenerate just these papers, run

```sh
python tools/render_pdfs.py research/blbms/well-ordering.zh-CN.md research/blbms/btbms-cut.zh-CN.md
python tools/qa_pdfs.py research/blbms/well-ordering.zh-CN.pdf research/blbms/btbms-cut.zh-CN.pdf
```

The full release checker also reports older bilingual-heading, counterpart and link issues under `research/btnss-bms` and `research/srpd-tbms`. Running the same check on a clean export of `dd652ae` produced the same diagnostics. No archive exemptions were added.

## 2026-10-18 Laver lower-bound collection

Run the scoped read-only check with:

    python -B laver_table_lower_bounds/tools/validate.py

The [receipt](laver_table_lower_bounds/validation.json) records 100 pinned files, 423 local links, six exact tower terms, 25 small two-step original IBLP entries and 18 one-row BMS/index checks. The run used 53 original basic steps, peaked at 94 rows and 1,021 fields, and finished in under two seconds. No large hierarchy or Laver table was evaluated. This validates packaging and finite syntax, not the ZFC + I3 paper proofs or a Lean theorem. See the [collection's validation scope](laver_table_lower_bounds/VALIDATION.md).

## 2026-10-10 CDMN prefix-zero revision

CDMN is a **globally well-ordering-open candidate**, not an additional Lean-certified system. JS and independent Python now share the prefix-zero rule; positive indices remain unchanged. The four-view NER file is rebuilt from local sources and uses a separate rule-version registration ID. Its default BTBMS-style view, List, Full List and natural-row Count Sequence view are retained. Three historical fixture paths were migrated without changing their target graphs.

```sh
python -B tests/cdmn.py
python -B tools/check_release.py
```

The [finite-validation receipt](tools/cdmn-validation.json) records six completed bounded commands: bundle consistency, NER/property checks, independent count replay, six Python unit tests, vector generation and **6000 independent Python/JS expansion comparisons**. NER checks cover **7296 expansions, 21888 reversible-display round trips, 7296 new-zero/legacy-trim certificates and 1612 outer-prefix pairs**. They replay **800 adjacent retreat witnesses** (no budget misses) and **1000 current-rule dilation witnesses**, with a further **118 dilation cases budget-unknown**. The old pure-zero dilation macro is not claimed for the new rule. The main NER run has no engine-resource or size stops; vector generation separately reports 29 resource stops and 7 size skips, which are not passes. Node heaps are capped at 256 MiB; observed main-suite RSS is about 226 MiB.

Both JS and Python independently replay the current seed entrance to `A=()(1^(1)())`, the formula `A[n]=C_n` for `0≤n≤8`, and the 32-step `C2→T` and 40-step `C2→R∞` paths, checking exact target graphs, legality and strict decrease. Seven exact plain/HTML/LaTeX display examples, invalid syntax, optional exponent braces and existing-input compatibility are also checked. These finite path checks are not proofs of minimum depth, full-cone well-ordering or embedding. Historical research reports remain separate in the [research index](research/cdmn/README.md).

New count checks cover 1200 legal natural-row graphs, independent first-seam replay for 5900 columns (24459 steps), 3600 positive-index count-minus-one checks and 1200 strict zero-index count decreases, without replay step stops. Additional tests check closed formulas for constant-height chains, integers beyond $2^{63}$, nested-row/resource fallback in all three output modes, and FS remaining unaffected by count limits. The count view has no inverse parser and is not counted as a reversible-display round trip; finite local counts do not imply global well-ordering.

The repository-wide release check is **not fully passing**: its remaining 583 diagnostics concern existing files under `research/srpd-tbms/continuation` (582 missing-language-pair/link diagnostics and one H1-format diagnostic). All affected files are tracked and unchanged from HEAD. No CDMN error remains in that check; no historical document or existing validation requirement was changed to suppress those diagnostics.

No live-browser/visual review, new PDF, Lean kernel compilation or well-ordering certification is claimed. Existing notation code and all Lean source/receipt files are untouched.

## 2026-10-06: DQDN

[DQDN validation](research/dqdn/validation.md) records 84 passing Python tests, 1,504 Python/JS expansion comparisons, 1,614 local construction records covering all 28 generator operations, 106 minimal-path/growth round trips with 665 checked steps, 12 requested power paths and 41 table rows. The complete local Python dependencies and validated standard-domain frontend are included. Seven bounded commands exited; observed Python peak RSS was below 156 MiB.

The [receipt](tools/dqdn-validation.json) pins 30 checked code files, and [provenance](notations/DQDN/provenance.json) records 34 imports. The NER file is byte-identical to the current research version: four views and the six small default entries remain. No old 880-column default, live-browser test, new PDF or Lean theorem is added. Paper ordinal claims are separately indexed and are not certified by these tests. Run `python -B tests/dqdn.py` and `python -B tools/check_release.py` from the repository root.

## 2026-10-01: CTN, formerly CTN2

The linear-limit edition is now packaged as [CTN](notations/CTN/definition.md), with six-view NER, Python frontend, extracted logical checker, bilingual definition/proof and small-ordinal documents, sparse ω^ω fixture/generator, and portable tests. The original CTN frontend is not included. This changes names and packaging, not the former CTN2 mathematical rule. No Lean source, proof receipt, existing notation implementation or PDF was changed.

Reproduce from the repository root:

```sh
python -B -m unittest discover -s tests -p 'ctn_*.py' -v
node tests/ctn.cjs --print-reference-script | python -B - | node --max-old-space-size=256 tests/ctn.cjs --fixtures-stdin
python -B notations/CTN/locate_omega_omega.py
python -B tools/check_release.py
```

- **25 Python tests passed**, including 947 legal samples across five checker/tree cases, 722 bounded reachability pairs (maximum 13 rewrites; each search capped at 120), table clauses and exact ω²/ω³ addresses. The seven ω^ω checks regenerated all 4,352 nonzero fields, checked lengths 23,191,452 / 69,593,927, audited active formula addresses and tested the independent finite-fragment evaluator without materializing the raw word. Python reported 1.155 seconds for the suite.
- JS agreed with Python on **8,191 input classifications, 1,093 table cases, 3,660 expansions of 305 terms and 24 sparse logical clauses**. Passed 1,830 display checks, 7,023 count checks and all six registered views. This was a standalone VM registration test, not a new live NER session. Node reported 386.2 ms and 56 MiB RSS, with a 256 MiB heap ceiling, 512 MiB RSS checkpoint and 45-second suite checkpoint.
- The 355,021-column large sample was correctly refused by JS's existing 200,000-column guard. This **one guarded input is not a completed JS expansion**; Python's corresponding finite case completed. The 33,010-column table sample and 100,001-column open block completed in JS. No resource thresholds were raised.
- Direct Node-to-Python child spawning was refused by the sandbox. The documented stdin-fixture pipeline completed without escalation; it preserves the same reference cases. Every launched test command exited; there is no background search.

[provenance.json](notations/CTN/provenance.json) and the [run receipt](tools/ctn-validation.json) record hashes and scope. Finite testing does not establish the CK theorem, full source equivalence, or a new ε₀ location. The paper's global ill-foundedness and exact well-founded-part claim are distinct from the existing whole-system Lean proofs. No new PDF or browser visual review is claimed.

Release checking passed: **195 Markdown files (114 bilingual, 81 individually listed historical archives), 50 existing PDFs, 2,023 local links and 20 pinned NER snapshots**. All 11 existing Lean receipt scopes / 338 modules remain current; 12 pinned external BMS source entries still await fetching for a fresh build. This is source/receipt checking, not a new Lean compilation. Git whitespace checking passed.

## 2026-09-28 supplement: final-route SRPD/TBMS pruning and replay

At the user's request, the [dedicated directory](research/srpd-tbms/archive/README.md) retains only actual dependencies of the two final carrier routes. The imported inventory was reduced from 607 to 73 files: 25 original-language proof/lemma manuscripts, 39 research runtime/checking files, 2 route-specific verification records, 4 upstream sources and 3 compiled text modules. The 534 removed items were archival copies in Git; original research files outside it were untouched.

This is not a new proof or Lean certification. The required truncation lemma retains original §§1–3; separate obstruction/candidate-search sections are explicitly marked as omitted. Other retained arguments and simulator kernels are unchanged. Bilingual guides, provenance indexes, hashes and links are updated accordingly.

The [post-pruning replay receipt](research/srpd-tbms/archive/ARCHIVE-VALIDATION.json) is separate from the original case records:

- All 14 weak-archive cases, one paid local case and the common-gate check completed. The fixed ε bank completed 10 cases and hit its original 160,000-column guard in 2. Total: **26 completed checks and 2 guarded cases**, not 28 fully completed source paths.
- Entire returned records match all 28 original cases after excluding only elapsed time, RSS and machine-specific exception stacks. Shared patches and seed stages deduplicated in the old weak receipt are restored before comparison. Guarded cases retain exit code 1.
- Children ran sequentially with 512 MiB Node heaps and 30-second outer timeouts, retaining the original time, width, step and 650 MiB RSS checks. Maximum reported RSS: **380.71 MiB**; all children exited.
- The [integrity checker](research/srpd-tbms/archive/verify_archive.py) verifies the exact inventory, LF hashes and lengths of all 73 imported files. Only the 25 individually pinned original-language papers receive a bilingual-counterpart exemption, not their whole directory.

Reproduce from the repository root:

```sh
python -B research/srpd-tbms/archive/verify_archive.py
python -B research/srpd-tbms/archive/run_checks.py --suite current
python -B tools/check_release.py
```

These checks cover package integrity and bounded implementation behavior, not formal certification of the universal paper arguments. Existing public expanders, other notations and Lean sources/receipts remain unchanged.

Release checking passed: 187 Markdown files (106 bilingual files and 81 individually pinned original-language archives), 50 existing PDFs, 1,937 local links and 19 pinned NER snapshots. Existing source/receipt scopes still match for 11 Lean projects / 338 modules. Syntax parsing passed for the 43 retained JS/CJS files, and all 18 summary-provenance entries match manifest hashes. No new Lean build was run.

## 2026-09-28: independent SRPD implementation and TBMS summary

Added SRPD's existing NER/Python kernels, bilingual rules, a common-segment / well-ordering transfer argument, and a bilingual TBMS research summary. Both implementations match the selected research snapshot exactly; the [provenance manifest](notations/SRPD/provenance.json) pins their hashes. The [run record](tools/srpd-validation.json) records the initial packaging tests, which did not yet rerun historical recursive TBMS simulations. The later archive replay is recorded separately in the supplement above; do not combine their scopes.

From the repository root:

```sh
node --max-old-space-size=512 tests/srpd.cjs
node --max-old-space-size=512 tests/srpd.cjs --python-cases | python -B tests/srpd_python.py
node --max-old-space-size=512 tests/srpd_tbms_bounds.cjs
python -B tools/check_release.py
```

- Passed **1,200 standard states / 3,857 expansions** and **1,024 four-column raw graphs / 4,096 expansions**, checking parent-list projection, exact counts, prefixes, order and nonmutation. Also passed 4,000 order pairs, 3,849 low-cone steps each for ARD and ARD2, and 52 endpoint-FS pairs. The 943 width skips and 500 still-queued states are not counted as passes.
- The BMS-style height view passed 5,057 round trips. Of the 1,024 raw graphs, 388 supported lossless height reconstruction and 636 were intentionally rejected; those refusals are not mathematical counterexamples or a proof of unique height decoding for every standard term. The two historical regression paths have 99 and 26 indices.
- Python/JS differential checks passed **150 states / 463 steps** and independent unit checks. The main JS test took about 1.97 seconds with reported RSS 181.19 MiB; streamed Python comparison took about 1.94 seconds.
- The native-path test actually constructs W, W[1], Qw, V, Cε, Z and the open candidate rather than guessing graphs from counts. It completed **4,391 bounded events** (including 8 candidate-formula checks) and **1,143 local decreases**, in about 0.017 seconds with reported RSS 43.14 MiB. This checks target reachability and finite FS formulas, **not the TBMS rank inequality itself**.
- Explicit time, queue, width and work limits apply. Node uses a 512 MiB heap ceiling; the main test also checks 650 MiB RSS. There is no unbounded iterate-to-zero search. All processes completed.

No new browser visual test, PDF generation or Lean kernel compilation was performed. The seven systems and two legacy backends retain their Lean sources and receipts; release checking still validates the original 11 scopes / 338 modules. SRPD has no new Lean theorem. Finite testing does not replace the universal paper arguments for common segments or TBMS simulation.

Release checking passed **158 Markdown files (102 bilingual files, 56 historical originals), 50 existing PDFs, 1,678 local links and 19 pinned NER snapshots**. Existing Lean receipts remain valid; a fresh build still needs 12 pinned external BMS source files. Language, link and earlier-proof checks were not relaxed for these additions.

## 2026-09-23: BMS below the eight-column FMP carrier

Added a complete bilingual [comparison manuscript](proofs/paper/bms-le-fmp-12242444.md) and PDFs proving the paper-level lower bound $\Theta_{\mathrm{BMS}}\le o_{\mathrm{FMP}}(1,2,2,4,2,4,4,4)$. It uses original FMP's actual copy index, includes a direct five-column/full-completion calculation, and separates a branching simulation from its finite-representation/minimum construction of an order embedding. The companion ZFC + I3 paper supplies the ordinal interpretation. No equality, minimality, independent referee approval or Lean comparison certificate is asserted.

- `python -B tests/fmp_bms_comparison.py`: all formulas at **12 parameters**, **114 directed macros** (rows 0 through 12 and deletion), and **1,742 random macros** passed. The 2,000 random attempts also included 152 width skips and 106 empty-state skips, neither counted as passes. Peak width **1,297**, retained states **112**, final full run **7.492 seconds**. The test directly checks the numerical BMS rule against actual packaged FMP steps, including all tables and marks of the preparation formula. Limits: 20 seconds, 1,600 columns and 2,000 attempts; no private imports or persistent process.
- Reran the 11 kernel tests, five-view NER test and 1,000-fixture Python/JS differential test below: all passed with the same mathematical counts. This rerun's fixture time was 1.766 seconds; Node reported 3.142 seconds and final RSS 224.46 MiB.
- New comparison PDFs: **6 English + 5 Chinese pages**. Updated definition PDFs: **4 + 4 pages**. All **19 final pages** were Poppler-rendered and visually reviewed, with full-page formula checks; zero programmatic bounds issues. The 18-page FMP well-ordering PDFs and all pre-existing PDFs were unchanged by this comparison addition.
- README, the comparison catalogue, provenance notes and release/PDF inventories now link the result. The earlier source-import manifest and all notation kernels and Lean projects remain unchanged. Publication includes the preceding FMP integration, not a new theorem in the existing Lean receipts.
- Final release check passed: **152 Markdown files (96 bilingual, 56 explicit historical archives), 50 PDFs, 1,590 local links and 18 pinned NER snapshots**; existing Lean receipt/source scopes remain 11 / 338. The 12 external BMS source entries still require fetching for a fresh Lean build; this is not a new Lean compilation.

## 2026-09-23: original full-completion FMP

Added the standalone [NER script](notations/FMP/FMP.ne-rewritten.js), unchanged [Python kernel](notations/FMP/fmp.py) and [helpers](notations/FMP/fmp_tools.py), bilingual rules and [well-ordering manuscript](proofs/paper/fmp-well-ordering.md), four PDFs and bounded tests. The selected mathematical rule is copy-indexed full completion, not output-length reindexing or delayed DMP completion. Both Python files are byte-identical to the source snapshot; comparison of the NER prefix through its function definitions confirms those mathematical/display bodies unchanged. Only name/help/initial examples differ; hashes are in the [provenance manifest](notations/FMP/provenance.json).

Proof status is **author-audited paper work in ZFC + I3**, without Lean formalization or independent final review. Tests do not establish the theorem or any order-type equality. No existing notation implementation, paper, Lean project, lock file, module or verification receipt was changed.

- `python -B tests/test_fmp.py`: **11 tests passed**, including zero/successors, seed and binary-block counts, real effects of stars, the missing-image and mixed-star branches, fixed-context counts, standard paths and prefixes. Additional tests reach the seven/eight-column initial examples by genuine seed expansion/cut paths and check the full port-band formula at indices 0 through 12, including all edges and stars.
- `node --max-old-space-size=512 tests/fmp_ner.cjs`: registration, five views without duplicate list labels, FS aliases, exact/partial counts, resource-error behavior, JSON persistence, list/full/adjacency round trips and complete triangular-diagram metadata passed. This is an API/SVG-structure check, not a fresh interactive-browser visual test.
- `python -B tests/fmp_fixtures.py | node --max-old-space-size=512 tests/fmp_cross_language.cjs`: **1,000 matched expansions, 1,000 comparisons, 105,540 exact count values and 650 nested-prefix checks**; zero unknown counts and zero JS guard skips in this run. **59 oversized Python candidates were excluded**, never counted as passes. Maximum tested width: 200 columns.
- The differential run used fixed seed 2026092307. Fixture generation took 1.745 seconds; Node's timer, including input wait, reported 3.101 seconds and final RSS 222.1 MiB. Limits are 1,800 attempts / 1,000 accepted fixtures, 200 columns, 15 seconds and 20,000 local count states in Python; 30 seconds, 512 MiB V8 heap and 768 MiB RSS in Node. Neither test launches a persistent child process.
- New PDFs: English/Chinese definitions **4 + 4 pages**, English/Chinese proofs **10 + 8 pages**, **26 pages total**. Formula rendering and Poppler rendering succeeded; bounds checks found no overflow. All final pages were reviewed on contact sheets, with technical formula pages also inspected at full-page resolution. Existing PDFs were not regenerated.
- `tools/check_release.py` checks the added bilingual links, four PDF/source pairs, PDF report hashes, FMP provenance and the 18th pinned NER snapshot. Existing source/receipt checks still cover **11 Lean scopes / 338 distinct modules**, with 12 pinned external BMS source entries awaiting fetch in this checkout. This is not a new Lean kernel run and adds no FMP Lean receipt.
- Initial integration inventory, before the comparison addition above: **150 Markdown files (94 bilingual, 56 explicit historical archives), 48 PDFs and 18 pinned NER scripts**. Git whitespace checks passed; commit/push was deferred at that stage.

## 2026-09-20: comparison archive and five NER imports

Added the bilingual comparison catalogue, 34 original-language comparison/support manuscripts, the separate ICP counterexample manuscript, ACD/CSD/ICP bilingual Markdown rules and Python/NER implementations, and @test_alpha0's ordinary/new-strong e0MN fast-counting NER editions. No PPS4S, new PDF, Lean theorem, commit or push is part of this integration. The import manifest records source/packaged hashes; only explicitly listed manuscripts receive the requested monolingual exception.

- `python -B tests/imported_notations.py --fixtures | node --max-old-space-size=256 tests/imported_notations.cjs`: **1,425 Python/JS expansion comparisons**, 2,352 exact count-value comparisons, 48 display calls; 120 input states for each of ACD, CSD and ICP. Fifteen oversized ICP outputs were excluded and seven Python count computations were unknown; no skip was counted as a pass.
- The same suite checked **960 e0MN/new-strong expansion cases**, 120 fast-count results against bounded literal local descent, distinct registration IDs, author credit and preservation of separate default/short FS entry points. Forty naive count computations exceeded their bound and remained unknown. All five exact e0MN target lists in the comparison table had their displayed counts checked.
- ICP's JS completed 100 steps of the known regenerating standard chain. `python -B notations/ICP/check_infinite_chain.py` separately checked **100 standard-chain steps and 192 arbitrary-prefix instances** of the closed reflection formula. Infinite descent is justified by the archived symbolic induction, not by these finite runs.
- The JS suite took about 1.6 seconds with a 256 MiB heap ceiling and about 254 MiB final RSS. It enforces a 35-second deadline, 512 MiB RSS ceiling and 2-second VM-call ceiling; Python fixtures use a 25-second deadline and explicit state/width/work bounds. No persistent search process was launched.
- The release checker passed bilingual/archive inventories, local-link/private-path checks and all **11 existing Lean receipt scopes / 338 distinct modules**. This was a source/receipt check, not a new Lean build; 12 pinned external BMS source entries still await fetch in this checkout.
- Source comparison confirmed all five imported JS mathematical bodies unchanged after removing only header/help text; all five Python files preserved their executable AST after excluding the module docstring. The eight new bilingual definition/comparison documents passed **307 formula syntax checks** with the locally available KaTeX parser. This is not visual PDF/browser QA.
- Final release inventory: **146 Markdown files, 44 existing PDFs, 1,492 local links and 17 pinned NER snapshots**. Source hashes retain original bytes; packaged provenance hashes normalize CRLF to LF, consistently with Git text checkout rules. NER byte-exact pins remain separate. `git diff --check` passed.

This is packaging and bounded implementation verification, not a fresh independent audit of all archived mathematical proofs. No graphical browser interaction was used for this import.

## 2026-09-17: ARD2 skyline migration

Default ARD2 now computes with a skyline and one moved-controller predecessor. The original full-package NER/Python rules, bilingual definitions and paper, and independent Lean project are preserved as **ARD2-legacy**. The 21 legacy mathematical source files have the same Git blob hashes as the preceding ARD2 sources. NER registration IDs are distinct, so the two editions can be imported together. Other notations' implementations and private Lean projects were not modified.

The [new paper](proofs/paper/ard2-well-ordering.md) proves exact commutation with column compression for all structurally legal legacy inputs, then standard-domain order isomorphism, preservation of the same fundamental-sequence index, and equality of local counts. The predecessor borrows against the new child position, not the parent; both source SELF coordinates move to the next block. The existing [ARD bound](proofs/paper/ard-le-ard2-13.md) transfers through this isomorphism. These exact-equivalence and comparison results are **paper proofs, not Lean-certified comparisons**.

- [New Python regression](tests/test_ard2.py): 809 raw and 1,200 standard graphs, 7,916 commuting expansion steps, 276 independent atomic checks, 2,009 local-step checks, 5,907 prefixes and 1,199 standard-order pairs. Literal local counting agrees on seed counts `1,5,55,969,23751`. Runtime 5.359 seconds, reported peak RSS 70.67 MiB; 2,002 queued states remain unexplored. Limits: 35 seconds, width 48, 3,500 stored states and 512 MiB RSS.
- [NER regression](tests/ard2_ner.cjs): 249 graphs / 996 independent atomic steps, 720 Python-vector expansions, 150 comparisons and two count checks; also distinct old/new registrations and 24 legacy-seed projection checks. Runtime 5.599 seconds including waiting for Python vectors, final RSS 82 MiB with a 256 MiB Node heap. Python was piped to Node; no persistent process was started.
- [Display audit](tests/ard2_display.cjs): eight samples, 39 arc groups, 26 table entries, seven round trips and five guard checks, in 1.137 seconds / 49 MiB RSS. This is an audit of native NER primitives and SVG structure, not a new live-browser screenshot test.
- The preserved [legacy Python suite](tests/test_ard2_legacy.py) passed 37,044 graphs / 111,301 full-root atomic expansions. The ARD comparison and threshold-forest suites passed with their explicit bounds and unknown exclusions retained; their complete-package oracle now explicitly imports ARD2-legacy. All nine independent-Lean-verifier regressions passed.

Current Lean 4.33.1 receipts:

| Project | Exact closure | Axiom reports | Freshly compiled | Explicitly reused |
| --- | --- | --- | --- | --- |
| [ARD2-legacy](lean/ARD2-legacy/VERIFICATION.json) | 51 | 160 | 21 | 30 |
| [ARD2](lean/ARD2/VERIFICATION.json) | 57 | 182 | 7 | 50 |
| [Optional aggregate](lean/VERIFICATION.json) | 338 | 928 | 6 | 332 |

The seven new modules define the actual skyline rule and construct a subdiagram bridge to the preserved semantic backend. They prove nonzero expansion well-founded and the reachable column order well-ordered, including the adjoined top, without unproved accessibility or reflection premises. Reported axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or new axiom is accepted. Compilation uses one process/thread at a time, 2,048 MiB per compiler and a 120-second per-module deadline. This is ordinary Lean certification, not an internal KP derivation, a rebuild of Mathlib, or a fresh network bootstrap. Overlapping dependency closures must not be added as distinct modules.

The publication inventory is **101 Markdown files (80 bilingual, 21 historical monolingual archives), 44 PDFs, 12 pinned NER scripts, and 11 Lean scopes / 338 distinct proof modules**. Ten affected PDFs were regenerated: new definitions 3+3 pages, legacy definitions 5+4, new proof 3+3, legacy proof 7+6, and the comparison 6+5 (English+Chinese), **45 pages total**. All were rendered with Poppler; bounds checks and page-by-page visual inspection passed, with key formulas also inspected at full-page size. The other PDFs are unchanged. These checks preceded publication; Git records the commit and remote state. Dated records below describe preceding snapshots.

## 2026-09-17: publication of the existing ARD/ARD2 comparison

This follow-up includes the 13 ARD comparison files/updates that were deliberately excluded from the preceding CWY-only commit: the bilingual paper and PDFs, two bounded tests, and their README, validation and publication-tool entries. The older local-only status below is historical. The combined release inventory is **95 Markdown files (74 bilingual, 21 historical monolingual archives), 40 PDFs and 11 pinned NER scripts**.

The two tests were rerun successfully: 1,500 source/target pairs and 5,516 simulations in 2.847 seconds; 1,200 raw graphs (694 satisfying the invariant, 2,776 expansions) plus 3,500 standard graphs and 10,280 expansions in 22.897 seconds. Their exclusions and queued states remain unknown, with the same counts recorded below. Release links, PDF hashes and the existing 10 Lean scopes / 330 distinct modules also passed their checks. No notation rule, PDF, Lean source or verification receipt was changed, and the Lean kernel was not rerun. The comparison remains a paper result, not a Lean-certified theorem.

## 2026-09-17: CWY, CWY2 and Ω-CWY integration

Added three unchanged standalone NER snapshots, six bilingual rule PDFs and the existing CWY2/wY equivalence paper in two languages/PDFs. CWY's definition also preserves its earlier representation, root-stretch and finite-bound paper arguments. Its NER file remains a wY display adapter, whereas its two included Python modules implement the independent mathematical version. The difference in pure-seed indices is documented. CWY2's paper status supersedes frozen historical “pending” comments, not the absence of Lean certification. Ω-CWY has no whole-domain well-ordering/cofinality/comparison proof; none was newly attempted.

- [CWY Python checks](tests/test_cwy.py): 80 states, 320 geometric-core expansions, 330 root-stretched/bound expansions, 490 prefix checks, 560 round trips, 310 order comparisons and 2 explicit guard refusals; no resource exclusions, 126 queued states unexplored. About 0.16 seconds.
- [NER family checks](tests/cwy_family.mjs): 80 numeric source states, 960 FS/FS_alter/FS_short comparisons with the preserved wY kernel, 320 direct-column comparisons against the independent Python geometric core, 320 Ω-CWY finite-label agreements and 200 self-indexed source/bundle expansions. Also 520 prefixes, 400 order pairs, 320 view checks, 26 full diagram checks and 7 invalid-input refusals. Direct CWY2 expansion/comparison never invoked its display geometry. Partial count output retained exact prefixes and question-mark suffixes.
- The fixed known decrement input `(1,4,15,51)` is included. Numeric comparisons use safe integers; 15 out-of-range/size candidate branches were excluded and remain unknown. This is not unrestricted numeric JS equivalence or a well-ordering proof.
- The final combined run took 1.995 seconds with reported final RSS 81.8 MiB and a 256 MiB Node heap. Test guards include a 45-second total deadline, 768 MiB RSS check, 1.5-second VM-call limit, bounded queues/widths and a separately bounded Python oracle. On this restricted host, Python fixtures were piped into Node because nested Node subprocess creation was refused; the oracle was not skipped. No persistent process was started. The [machine-readable result](tools/cwy-family-validation.json) records the actual run.
- Ω-CWY rebuilt from the included readable modules to the exact pinned SHA-256. All three NER bundles match their supplied working bytes. No browser UI session was newly tested; these checks load the real standalone registrations with host-interface stubs.
- ReportLab/MathJax generated **8 new PDFs / 42 pages**: CWY 6+6, CWY2 4+4, Ω-CWY 5+4, equivalence 7+6 (English+Chinese). Poppler rendered all current pages; text/image bounds checks passed. Every page was visually reviewed in contact sheets, with the direct-decrement, intermediate-level and exact-copy formulas also checked at full-page resolution. Single-line final pages were eliminated without changing the rules. See the [current PDF QA record](tools/cwy-pdf-qa-report.json). All pre-existing PDFs were left unchanged, including the 30 in the preceding published snapshot.

The CWY-only publication inventory is **93 Markdown files (72 bilingual, 21 historical monolingual archives), 38 PDFs and 11 pinned NER scripts**. The exact release/link/hash checks and existing **10 Lean scopes / 330 distinct modules** remain valid; the Lean kernel was not rerun. Separately uncommitted ARD comparison documents/tests were preserved locally and excluded from this publication. No new Lean project or theorem was added. See [SOURCES](SOURCES.md) for the upstream-derived code's unresolved redistribution-license boundary.

## 2026-09-16: ARD comparison below a fixed ARD2 term

Added the [bilingual paper ARD≤ARD2(1,3)](proofs/paper/ard-le-ard2-13.md) and two PDFs. The entire finite standard ARD domain embeds strictly below `[][(0,0,1)]` in ARD2, hence ARD is strictly smaller than ARD2. Initiality, count preservation and equality with the bound are not claimed. **No Lean comparison theorem was added.** All notation implementations, existing Lean sources and verification receipts remain unchanged.

- [Actual-step simulation](tests/ard_ard2_comparison.py): 1,500 state pairs, 5,516 simulations and 360 preparation steps, at most 4 per preparation; actual `[1]` plus deletion paths, coverage and threshold chains passed. Runtime 2.78 seconds; 480 excluded branches and 2,517 queued states are unknown.
- [Threshold-chain regression](tests/ard_ard2_forest.py): of 1,200 arbitrary small legal graphs, 694 satisfy the invariant, preserved by all 2,776 tested expansions; also 3,500 standard graphs and 10,280 steps. Runtime 18.57 seconds; 3,720 size exclusions and 4,102 queued states are unknown. The test has a 25-second deadline, bounded widths and a 14,000-state storage cap.
- Both tests call the published Python rules and exit unsuccessfully on failed checks. Finite testing is not the paper proof.
- ReportLab/MathJax produced a six-page English PDF and five-page Chinese PDF. Poppler rendered all 11 pages; automatic bounds checks passed, and all pages and key formulas were visually reviewed. The previous 30 PDFs were not rebuilt.

The inventory now has 87 Markdown files (66 bilingual, 21 historical monolingual archives) and 32 PDFs. Both main READMEs, the default PDF build and exact release inventory were updated. The existing 10 Lean scopes, 330 distinct modules and 8 NER snapshots are unchanged. This addition is local only: no new commit or push was made.

## 2026-09-16: ARD skyline migration

Default ARD is now the small skyline rule. The old NER, Python, bilingual definitions/PDFs, bilingual paper/PDFs and all 20 legacy Lean sources remain in ARD-legacy. The new implementation actually computes with skylines and a single predecessor; it does not hide a redundant graph behind its display. Other notation implementations, private Lean sources and receipts are unchanged.

- New [Python test](tests/test_ard.py): 250 graphs (150 standard), 1,000 projected legacy steps and 600 standard-order pairs; the NER cross-check also passed 1,000 expansions and 600 comparisons, in about 0.65 seconds.
- New [NER regression](tests/ard_skyline.cjs): 4,997 steps on 1,000 standard states and 2,472 steps on 500 strongly guarded raw graphs; 1,500 old/new counts, 500 literal local counts, 993 decrements, 3,000 order pairs, 1,000 adjacency round trips and 25 complete diagrams. All passed in 4.89 seconds, reported peak RSS 183 MiB, with a 512 MiB Node heap, a 90-second deadline and explicit width/iteration bounds.
- [Comparison probe](tests/rpd_ard_comparison.py): 275 states, 953 simulations, 15,866 local preparations, at most 966 per preparation, seven same-priority detours and 291 nonunique greatest source priorities. Coverage, V/F invariants and actual paths passed in 8.91 seconds. Caps: 25 seconds, 2,000 preparations/call, source width 10, target width 32, 80 states/seed.
- The [legacy test](tests/test_ard_legacy.py), generic Python tests and preserved arc/adjacency tests were rerun successfully. Old-core hash assertions remain, redirected to the legacy file; new diagrams have their own regression suite.
- The unchanged IPD and ARD2 Python suites also passed: respectively 247 graphs / 988 expansions and 37,044 graphs / 111,301 atomic expansions. Their implementation and proof sources were not edited.
- All nine verifier regressions passed, including rejection of extra axioms, stale receipts and shadowed dependencies, and independence from unrelated project metadata.

Current Lean 4.33.1 receipts:

| Project | Exact closure | Axiom reports | Freshly compiled | Explicitly reused |
| --- | --- | --- | --- | --- |
| [ARD-legacy](lean/ARD-legacy/VERIFICATION.json) | 50 | 156 | 20 | 30 |
| [ARD](lean/ARD/VERIFICATION.json) | 56 | 178 | 7 | 49 |
| [Optional aggregate](lean/VERIFICATION.json) | 330 | 897 | 5 | 325 |

Overlapping closures cannot be added as distinct modules. The new final theorem proves the actual small-rule expansion well-founded, the generated column order well-ordered, and the adjoined top well-ordered. No reflection/accessibility premise remains. Reports contain only subsets of `propext`, `Classical.choice`, `Quot.sound`. Compilers run sequentially with one thread, a 2048 MiB cap and a 120-second per-module deadline. This is not a KP object-theory derivation, a Mathlib source rebuild or a fresh network Lake bootstrap.

The [RPD bound](proofs/paper/rpd-le-ard-a2.md) and [legacy standard isomorphism](proofs/paper/ard-well-ordering.md) are paper proofs. Neither the finite tests nor the Lean axiom reports are formal comparison certificates. The comparison paper states the pinned 1Y convention.

Current publications comprise 32 definition artifacts across eight version directories (including legacy), 28 artifacts for seven bilingual papers, and 30 PDFs total. The ten affected PDFs were regenerated using ReportLab/MathJax, then rendered page by page with Poppler for bounds checks and visual inspection. Other PDFs are unchanged. `tools/check_release.py` checks the complete inventory and hashes: ten Lean scopes, 330 distinct modules and eight NER snapshots. No commit or push was made.

## Historical 2026-09-14 verification below

The old ARD name, old module counts and original display-only changes below refer to what is now ARD-legacy. These paragraphs are not the new source receipt; current status is given above and by each project's actual receipt.


Updated 2026-09-14. This record separates implementation tests, document checks, paper reasoning, and Lean kernel verification. None of these is silently substituted for another.

## Delivered documents

- RPD, LRD, Ω-LRD3, ARD, IPD, ARD2, SPD: seven definitions, each in English and Chinese Markdown and PDF, totaling **28 definition artifacts**.
- Y, RPD, LRD, Ω-LRD3: the original joint proof; ARD, IPD and ARD2: separate complete proofs. The four papers have English and Chinese Markdown and PDF versions, totaling **16 proof-paper artifacts**. IPD's direct KP tree-rank lemma is included as Appendix A, not left as an external research-file dependency.
- IPD additionally has a bilingual definition-correspondence audit.
- SPD adds a bilingual paper manuscript and PDFs: four further artifacts, making **20 proof-paper artifacts** in total. It has no Lean proof or verification receipt; the original seven Lean projects and aggregate theorem are unchanged.
- The main README, Lean instructions, source notes, and this record are also paired English/Chinese Markdown. Every English publication title links to its Chinese counterpart. The separate historical research archives include explicitly listed monolingual originals.
- Other Ω-LRD implementations, historical proof attempts, original private PDFs, installed dependencies, and precompiled proof caches are excluded from the release inventory.

The original joint paper's two languages contain the same 25 display equations and 15 numbered equation tags, in the same order. The new ARD paper has 34 English and 33 Chinese display equations: the sole difference is that the countable-boundedness formula is displayed in English but inline in Chinese. Its 15 numbered formulas agree, as do the six displays in each ARD definition. Mathematical bodies and hypotheses were cross-checked independently. The definition papers were cross-reviewed against the proofs for tuple order, control priority, package bound, seeds, standard domain, and top-element convention. The executable examples in both ARD definitions passed using the published Python module.

IPD's two proof versions each have 31 display equations and the same 12 equation tags, including Appendix A. Its English definition has ten display equations and the Chinese nine: the original-head replacement candidate is displayed in English and written as an inline code tuple in Chinese. Remaining differences concern inline typesetting, not definitions or hypotheses. The packaged Python example was executed successfully.

ARD2's two papers each have 25 display equations and the same 20 numbered equations. Apart from translation of the theory name, all display bodies agree after whitespace normalization. The two definitions have six displays each; one contains translated prose. Their four text examples and Python API example agree; the Python example was executed successfully.

## Expander checks

Command, from the package root:

```sh
python -B tests/test_python.py
python -B tests/test_ard_legacy.py
python -B tests/test_ipd.py
python -B tests/test_ard2.py
python -B tests/test_spd.py
node --max-old-space-size=256 tests/ard2_ner.cjs
node --max-old-space-size=256 tests/ard2_display.cjs
node --max-old-space-size=256 tests/ipd_display.cjs
node --max-old-space-size=256 tests/adjacency_views.cjs
```

The seven test methods passed. The bounded sample included:

| Check | Count |
| --- | --- |
| Python expansion and prefix checks | 608 |
| Cross-language input cases | 160 |
| Python/NER expansion comparisons | 640 |
| Python/NER order comparisons | 400 |
| Ω-LRD3 / independent tuple-reference expansions | 152 |

The test suite has a 30-second overall checkpoint deadline and bounded queues/state sizes. Its Node comparison runs with a 15-second timeout and 256 MiB old-generation heap limit. No iterate-until-zero counterexample search is used. Node.js is optional for the pure Python tests; the JavaScript comparison is skipped if Node is unavailable. The reported snapshot was tested with Node present.

The separate ARD suite passed 120 graph cases and 480 expansions against an independently implemented full-root rule, 7 seeds, 8 invalid graph cases, invalid-index checks, 9 ARD/RPD boundary cases, and 48 common-descendant graphs with 192 expansions. Its cross-language checks covered 216 inputs, 864 expansions, 455 comparisons and 17 exact counts checked against a bounded naive local-count reference. This suite has a 40-second checkpoint deadline; its Node process has a 20-second timeout and 256 MiB old-generation heap limit. The two Python test commands took approximately 0.6 and 2.0 seconds.

The ARD arc-renderer suite additionally passed 240 random cases, 480 expansions, 480 comparisons, 241 counts, 22 drawings with 525 relations/root frames, 2,395 lane checks, 24,601 label-pair checks, 8,710 drawn-segment checks, 17,036 frame-line checks, 6 flip pairs, and 8 guard cases. It ran in approximately 1.1 seconds with a 192 MiB old-generation heap limit and approximately 126 MiB peak reported RSS. The Node limits are not hard caps on total process memory. These are geometry and API checks, not screenshots from a live browser.

The original three Python command-line examples also passed. LRD and Ω-LRD3's NER files remain byte-for-byte unchanged. The updated RPD and ARD scripts embed the entire previously published scripts from `542d47a` unchanged, with registration metadata and two adjacency displays added around them. All delivered SHA-256 values are in [SOURCES.md](SOURCES.md). The Ω-LRD3 tuple reference's separate bounded self-check passed 7 seeds, 37 states, 148 descent checks, and 111 prefix checks.

The portable adjacency suite passed 168 graphs and text round trips, 672 unchanged expansions, 160 comparisons, 498 text-prefix checks, 168 complete diagrams containing 942 relation entries, 420 old-display comparisons and 20 input/resource guards. It pins the embedded old cores by normalized source hashes and checks that both new display helpers agree. Diagram checks cover whole shaded diagonal index cells, the stepped upper-triangular boundary, removal of external axis labels, exact original counts above the tables, and preservation of complete relation tables when counts report a resource limit. It ran in approximately 1.3 seconds with a 256 MiB old-generation heap limit and about 87 MiB reported RSS. Light, dark, empty and multi-digit full previews were rendered offline and visually inspected; this is not a live-browser end-to-end test. The mathematical and proof sources were not changed by this display update.

The new IPD test passed 247 graphs (117 marked standard), 988 Python/JS expansions, 741 full-prefix checks, 500 order comparisons, 231 exact local-count sequences, 453 count-decrement checks, 1,292 larger closed-form count terms, 247 complete tree displays and 22 guards, plus 16 Python seed checks. The bounded oracle explicitly skipped 8 expensive expansion cases and 16 count cases; skipped cases are not successes. This run took 5.56 seconds; Node reported 130 MiB RSS with a 512 MiB old-generation heap limit. The wrapper gives Python 30 seconds and Node 55 seconds, with process-tree cleanup. A separate display regression passed 12 samples, 76 node occurrences, 9 nested-head frames, 51 child links and 2 guards. It requires no NER checkout and makes no live-browser claim. The older Python, ARD, adjacency and arc suites were rerun successfully without modifying their definitions.

ARD2's independent atomic oracle passed 37,044 graphs and 111,301 expansions, including every canonical legal graph of width at most three, seeds and bounded random cases. The Python run took about 11.1 seconds with 25.3 MiB peak RSS. Node passed 996 independent atomic steps, 676 Python-to-JavaScript expansion vectors, 169 comparisons and seven count cases in about one second with 83 MiB RSS. The display suite passed eight samples, 153 complete arc groups, 34 table entries, seven text round trips and five guard cases, including count exhaustion that leaves complete geometry visible. Node used a 256 MiB heap; the tests check 512 MiB RSS and explicit time/work bounds. Seven complete light/dark SVG previews were rendered from the real JS output and visually reviewed; this is an offline rendering check, not a live NER session. The old six test commands were independently rerun successfully, with every previously tracked notation and Lean mathematical source unchanged.

The unified SPD test is self-contained and imports no private research files. It passed an independent tuple oracle on 65 standard states / 260 expansions, 45 raw diagrams / 180 expansions, 100 comparisons and 162 local count decrements, plus 9 invalid-input cases, 4 resource guards and a 1,200-column iterative chain. A separate mixed-parent check passed 160 raw diagrams / 640 expansions / 441 count decrements. The count decoder recovered all 65 standard states and classified all 86 count words of width at most three (43 valid / 43 invalid), including checks distinguishing raw count collisions from standard membership.

SPD's NER test passed 65 standard states / 260 expansions. Python-to-JavaScript vectors agreed on 44 diagrams / 176 expansions / 100 comparisons, and count decoding agreed on 106 inputs (63 accepted / 43 rejected). The unified run took about 18 seconds. Python peak RSS stayed below 35 MiB under a 256 MiB monitored bound; Node used a 256 MiB old-generation heap ceiling and reported less than 130 MiB RSS. The wrapper imposes a 54-second overall checkpoint deadline, caps each child at 50 seconds and terminates and waits for its own direct child on timeout; these children launch no further processes. Allocation, queue and iteration bounds are explicit. The Python examples in the definition were executed separately. These are registration-stub tests, not live NER browser clicks.

During SPD integration, the earlier Python, ARD, IPD, ARD2, display, adjacency and Lean-verifier regression suites were rerun successfully. The six older notation implementations and all Lean sources/receipts remain unchanged. No new Lean kernel compilation is claimed.

These are finite tests. They do not establish equivalence on every input, certify standardness of arbitrary parsed graphs, or replace a well-ordering proof. A full live-browser integration test was not repeated during packaging.

## PDF checks

The release contains **24 PDFs / 158 pages**, generated with ReportLab, MathJax formulas and embedded fonts. All twenty earlier PDFs / 124 pages remain byte-identical and retain their previous visual reviews. SPD adds 8 English-definition pages, 6 Chinese-definition pages, 11 English-proof pages and 9 Chinese-proof pages.

All **34 new SPD pages** were rendered with Poppler and passed text/image bounds checks with zero overflow, then visually inspected in contact sheets. English definition page 4, English proof pages 8–9, and Chinese proof page 7 were also inspected at full-page resolution. The Chinese definition was tightened to avoid a short seventh page; earlier PDFs were not regenerated.

SPD has its own title and 2026-09-14 footer. Each definition has 18 display formulas; each proof has 37 display formulas and the same 20 equation tags. Mathematical expressions and hypotheses were cross-checked across languages. The corrected strict guard and endpoint formulas render without missing symbols or clipping.

[tools/pdf-build-report.json](tools/pdf-build-report.json) records page counts and hashes; [the QA receipt](tools/pdf-qa-report.json) distinguishes this new review from the preserved reviews of the earlier 124 pages. Commands are in the [main README](README.md). Intermediate images and formula caches are excluded from release source.

## Lean source verification

The source union remains **310 bundled modules plus 12 pinned external BMS modules: 322 in total**. The split moves 306 files into shared and seven private notation projects; four aggregate modules remain in place. The exact bytes of all 310 bundled files were compared: mathematical sources and module names are unchanged.

Projects have independent source manifests, Lake configurations, toolchains, lockfiles, outputs and verification receipts. Exact closures are shared 35, Y 189, RPD 36, LRD 41, Ω-LRD3 44, ARD 50, IPD 55 and ARD2 51. These counts include overlapping shared dependencies, not disjoint module sets. Only Y depends on external BMS.

`python lean/ARD2/build.py --check-only` checks only ARD2's exact closure, source hashes and project Lake enumeration, without loading another notation. The root `python lean/build.py --check-only` is an optional repository-wide check.

The pre-split fresh sequential seven-system rebuild genuinely passed **322 modules / 866 axiom reports** in 1638.176 seconds. Its [unchanged archived receipt](lean/verification/SevenNotation-Monolithic-VERIFICATION.json) records that run and is not relabeled as a new-layout build.

Nine regression groups in `python -B tests/test_lean_verifier.py` passed: exact nine-project closures, all five import-artifact fingerprints, per-module cleanup, external-cache shadowing rejection, named/count-checked axiom logs, stale/incomplete receipts, project locks, unrelated-project fingerprint stability, and current import syntax/nested comments. These tests use temporary data and never pass fake artifacts to Lean; the actual kernel checks come from the source compilations below.

The independent projects genuinely passed, with separate receipts:

| Project receipt | Closure modules | Axiom reports | Newly compiled | Explicitly certified reuse |
| --- | --- | --- | --- | --- |
| [shared](lean/shared/VERIFICATION.json) | 35 | 93 | 35 | 0 |
| [Y](lean/Y/VERIFICATION.json) | 189 | 422 | 175 | 14 |
| [RPD](lean/RPD/VERIFICATION.json) | 36 | 91 | 4 | 32 |
| [LRD](lean/LRD/VERIFICATION.json) | 41 | 110 | 10 | 31 |
| [Ω-LRD3](lean/Omega-LRD3/VERIFICATION.json) | 44 | 119 | 13 | 31 |
| [ARD](lean/ARD-legacy/VERIFICATION.json) | 50 | 156 | 20 | 30 |
| [IPD](lean/IPD/VERIFICATION.json) | 55 | 166 | 40 | 15 |
| [ARD2](lean/ARD2/VERIFICATION.json) | 51 | 160 | 21 | 30 |
| [Optional aggregate](lean/VERIFICATION.json) | 322 | 866 | 4 | 318 |

The shared foundation is compiled fresh first; leaves reuse only that newly certified shared baseline, and the aggregate reuses those certified leaf/shared artifacts and compiles four joint modules. The [combined check](lean/verification/IndependentProjects-VERIFICATION.json) compares every module's fingerprint, complete import-artifact hashes and reports, confirming that, in the initial migration verification, **all 322 distinct modules were freshly compiled exactly once, with all 866 distinct axiom reports passing**. Closure sizes overlap; their sum is not a count of distinct modules.

Real Lake passed 18 checks across nine exact configurations for loading, unique ownership, default enumeration and import lookup. The [configuration/migration receipt](lean/verification/ProjectLayout-VERIFICATION.json) distinguishes these checks from a completed `lake build`. Adding an intentionally broken new project and an unrelated broken Y source in a scratch copy left both ARD2 checks passing; loading the broken project itself failed as a negative control.

The final read-only consistency check rehashed the actual compiler, implicit sysroot and external import artifacts, then validated all nine projects' public/local receipts, complete artifact bundles and logs. All passed; this check does not rerun the Lean kernel. During additional `--resume` tests, RPD and ARD2 each encountered a transient Windows file-replacement refusal. Failed checkpoints were correctly marked incomplete, original public successful receipts stayed unchanged, and both retries passed. Initial compilation statistics are recorded separately from these later retries.

The source verifier accepts only reported `propext`, `Classical.choice`, `Quot.sound`, or subsets. Compilation uses existing Lean and pinned Mathlib/auxiliary artifacts, but builds local proofs from checked sources. No fresh network bootstrap or Mathlib source rebuild is claimed. The [Lean guide](lean/README.md) documents resource bounds and cache inputs; generated binaries and local caches are not distributed.

The documentation link migration changes only relative source URLs, not formulas or visible labels. The PDF renderer emits only labels for relative links, so all 20 PDFs remain unchanged. Three old Lean addresses in ARD2's JS/Python explanatory text are corrected separately without changing expansion rules; the other five notation implementations stay unchanged.

## Scope that remains explicit

All four papers argue in `KP_ω + there exists an uncountable ordinal`, with full set induction; the ordinary Lean proofs are not object-language derivations in that system. The finite geometric interfaces used in the papers are linked to their concrete verified source implementations. For ARD, Lean additionally proves equality with an independently defined finite-union expansion rule and standard domain, plus exact agreement of the compressed and full-root comparisons and controllers. This is not a formal verification of every line of the Python or JavaScript runtime.

For ARD2, Lean constructs the actual two-SELF relation and unconditional initial supply, proves the whole staged splice, and identifies the independent paper finite rule and reachable domain. The standard subtype contains neither accessibility nor representability as an assumption. The paper's weak-KP construction is distinct from the ordinary-Lean proof.

For IPD, Lean proves the actual all-position mathematical rule; the source-language correspondence and exact two-position JS pruning are established in the [paper audit](proofs/paper/ipd-fidelity.md), not a JS-VM formalization. IPD's standard subtype does not assume accessibility or representability. Neither comparison with wY/TPD nor cofinality is added as a claim.

The well-ordering conclusions concern the stated standard domains, with the documented top-element conventions, not the column order on arbitrary parsed graphs. The Y theorem is for the fixed upstream inherited-ancestry definition. Full legal-domain equivalence with Naruyoko's original JavaScript remains outside this package's claims. No optimal axiom strength, proof-theoretic ordinal comparison, or relative order-type inequality between the seven Lean-verified systems or involving SPD is established by this packaging task.

Run `python tools/check_release.py` to check language pairing, relative entry links, the twenty-four PDF/source pairs and build hashes, NER snapshot hashes, private-path exclusions, the Lean source closure, and consistency of the public verification receipt with the current manifest, per-module dependency fingerprints, build inputs and final theorem logs. This consistency check does not rerun the Lean kernel.

The final SPD integration check passed **73 Markdown files: 52 bilingual publication files and 21 explicitly listed monolingual archives**, 24 PDFs, seven pinned NER scripts, and all nine existing Lean verification scopes / 322 distinct modules. The old checker had incorrectly required translations for those 21 already tracked, unchanged research originals; its exact-path exception now waives only counterpart and language-link requirements. Heading syntax, formulas, all local links, private-path exclusions, and all Lean checks remain active, and a missing named archive fails validation. No new file is automatically exempted by its directory.

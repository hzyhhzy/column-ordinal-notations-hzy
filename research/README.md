# Research notes / 研究文档

This directory keeps exploratory order-type comparisons separate from the well-ordering proofs in `proofs/paper/` and the Lean theorem collection. A paper argument, a finite program check, and a candidate upper bound are different kinds of evidence; archiving a note does not certify its conclusions.

本目录专门存放推导、比较思路与未完成结论，不与正式良序证明或 Lean 已验证定理混在一起。每份总结区分纸面论证、局部引理、程序核验及未证候选。

## Free Return with batch indices / 带批内编号的 Free Return（2026-12-18）

[English guide](free-return/README.md) · [中文导读](free-return/README.zh-CN.md) · [F.py](free-return/F.py) · [Growth argument / 增长证明](free-return/proof.zh-CN.md) · [Arbitrary returns / 任意接回](free-return/arbitrary/notes.zh-CN.md)

The paper argument places the program between $Z$ and ZF in provable totality. 编号规则选出一棵良基子树。对允许任意接回的整树，另存局部终止论证、有限计数与重放程序。

## WBM-C and Cantor sums / WBM-C 与康托尔和（2026-12-13）

[English guide](wbm-c/README.md) · [中文导读](wbm-c/README.zh-CN.md) · [中文定义 PDF](../notations/WBM-C/definition.zh-CN.pdf) · [Lean](../lean/WBM-C/README.md)

Each 1 starts an independent summand. The order type remains $\mathrm{PTO}(Z_\omega)$. 每个 1 开始一个独立加数。普通标准式恰是按不增次序拼接的标准单段，序型保持不变。

## WBM and finite-order arithmetic / WBM 与有限阶算术（2026-12-13）

$\lim(\mathrm{WBM})=|Z_\omega|_{\rm WO}$. [Results and proofs](wbm/README.md) · [结论与证明](wbm/README.zh-CN.md)

The growth papers compare SGH and FGH after a linear change of input at each high seed and at the external top. 增长率文稿比较同一个端点处的 SGH 和 FGH，并给出线性换元的证明。[Growth](wbm/growth.md) · [增长率](wbm/growth.zh-CN.md) · [Lean](../lean/WBM/README.md)

## StepMS, BBMS and the SRD cut / StepMS 整体比较与 SRD 定位（2026-12-09）

$\lim(\mathrm{StepMS})\le\lim(\mathrm{BBMS})=\lim(\mathrm{BTBMS})$. [English proof](stepms/comparison.md) · [中文证明](stepms/comparison.zh-CN.md)

SRD (implicit-root SRPD) embeds below the standard StepMS term `()(1^(1))(2)`. 该端点能否取等尚未确定；文稿也说明反向严格界所引用的 SRPD 有限行库定理。[Location and proof](stepms/srd-cut.md) · [定位证明](stepms/srd-cut.zh-CN.md)

## BLBMS v2 and the BTBMS limit / BLBMS v2 良序与 BTBMS 极限（2026-12-07）

[English guide](blbms/README.md) · [中文导读](blbms/README.zh-CN.md) · [原版 JS / Original JS](../external/BLBMS/BLBMS-v2.ne-rewritten.js)

The [well-ordering paper](blbms/well-ordering.md) proves the full-domain bound in $\Pi^2_2\text{-CA}_0$. The [comparison paper](blbms/btbms-cut.md) places the BTBMS limit at the strict cut below `()(1^(2))(2)` in BLBMS v2. BLBMS is by @142857cs. The underlying BTBMS well-ordering proof is by @Asheep233.

[良序卷](blbms/well-ordering.zh-CN.md)给出整个归一化标准域的三阶上界。[比较卷](blbms/btbms-cut.zh-CN.md)证明列标版 `()(1^(2))(2)` 的严格初段序型恰为 BTBMS 极限。两项均为纸面证明。

## BTnSS versus fixed-row BMS / BTnSS 的固定行数上界（2026-10-22）

[English overview and proof](btnss-bms/README.md) · [中文总览与证明](btnss-bms/README.zh-CN.md).

For every finite $n\ge2$, the paper embeds the whole standard strong BT*(-1)Y-nSS v2 domain below $U_{n+1}=(0^{n+1})(1^{n+1})(2^{n+1})(3^{n+1})$, giving $\lim(\mathrm{BTnSS})\le|U_{n+1}|<|(0^{n+2})(1^{n+2})|$. Target standardness, finite transport and the fixed uniform ceiling are separate parts of the argument. It uses finite source invariants and the BMS well-ordering theorem, not the older BTnSS large-cardinal interpretation. No equality, indexed-FS conjugacy or Lean certification is claimed.

收录中英双语主证明、26份来源文稿（含主证明及有限依赖）、历史检验记录与哈希清单。结论严格小于标准 $(n+1)$ 行 BMS 上确界；不把任意非标准数值矩阵自动当作该初段的序数。私人 PDF、原研究实验脚本、旧模型论良序证明及既有记号实现均不在此次导入范围内。

## SRPD versus TBMS and Y / SRPD、TBMS、Y 比较（2026-10-06）

[English overview](srpd-tbms/continuation/README.md) · [中文总览](srpd-tbms/continuation/README.zh-CN.md) · [Proof guide / 推导过程](srpd-tbms/continuation/PROOF-ROUTES.zh-CN.md) · [原稿目录](srpd-tbms/continuation/CATALOGUE.md).

The paused research is collected here: tighter whole-TBMS carriers, concrete TBMS/Y rank equalities, successive conditional Y lower bounds for all SRPD, and the last local resource interfaces. The original 73-item runnable archive remains intact. Failed-route notebooks are excluded; hypotheses and open directions are retained. Archival checks do not verify mathematics.

本次整理收录更紧的全体 TBMS 承载、TBMS／Y 的具体秩等号、全体 SRPD 的条件性 Y 下界推进，以及暂停前的共同容量／有限准备引理。最新 S9 下界仍依赖明列历史接口，主候选末尾17,10尚未解决；没有新增 Lean 证明、修改记号或继续研究。原始／整理后哈希及删节位置可查，历史浏览器的映射范围另作说明。

## DQDN collected results and proofs / 结论与证明（2026-10-06）

[English index](dqdn/README.md) · [中文总览](dqdn/README.zh-CN.md). The DQDN archive keeps the complete Chinese small-ordinal derivations, 41-row view table, epsilon-zero/tower proofs, Veblen and Buchholz carrier bounds, the BMS-to-TOP[2] comparison and the global PTO(Zω) lower-bound interface. English companions state the evidence boundary; the long location document is an explicitly condensed reading edition. Bounded portable helpers and tests are included under `dqdn/code/`, with runtime dependencies in `notations/DQDN/`.

DQDN 归档区分纸面等号、承载下界、原型核验和未决 PTO 上界；原 H(31) 更正及 b=32…35 尚未完成的上界状态均保留。新增目录不改变旧记号，也不新增 Lean 证明；整理不会重启已暂停的定时研究。

## 2026-09-14：IPD 与其他记号的比较

For the newer collected results, see the [2026-09-20 bilingual catalogue](order-comparisons/README.md): ordinary e0MN upper bounds, exact low segments, wY→RWD, BMS→ACD/CSD/ICP, and the conditional BMS→IBLP `initial[0][1]` argument. It links the original-language proof manuscripts and states their assumptions and non-Lean status.

较新的已整理结论见 [2026-09-20 双语总览](order-comparisons/README.zh-CN.md)：普通 e0MN 上界、精确低段对应、wY→RWD、BMS→ACD／CSD／ICP，以及有额外假设的 BMS→IBLP `initial[0][1]`。总览引用原语言证明稿，区分前提、全局良序状态与尚未 Lean 化的比较。

The remainder of this index describes the older 2026-09-14 archive. 以下其余说明针对旧的 2026-09-14 档案。

- [总览与结论状态](ordinal-comparisons-20260914/README.zh-CN.md)：所有候选的位置、计数、工作前提和证据等级。
- [IPD 上界候选与 Y≤RPD](ordinal-comparisons-20260914/01-bounds-and-y-rpd.zh-CN.md)：低段标志点，RPD、Y、wY、ARD、TPD 的编码与候选，以及 Y→RPD 纸面比较链。
- [ARD2 与 IPD](ordinal-comparisons-20260914/02-ard2-vs-ipd.zh-CN.md)：中间地址障碍、失败编码、候选 `A3[2]`（计数 `1,4,15`）、实际宏步和缺少的全局封闭性。
- [原稿与数据归档说明](ordinal-comparisons-20260914/archive/README.zh-CN.md)：关键推导原稿、历史核验记录和完整候选数据。

The notes are currently in Chinese. They include a paper-level Y≤RPD argument under its stated premises, not an end-to-end Lean comparison theorem. The proposed IPD bounds for the other systems, including ARD2, remain candidates.

## 阅读与复核边界

先读总结，再读 `archive/` 中的原稿。原稿的证明进展、时间和测试结果是历史记录；与较新总结有区别时，以明确标注的最新结论为准。共同的良序公理上界、局部编码或有限计数，不能代替两个序型的大小证明。

较早的文稿档案只收录研究文档与候选 JSON 数据；较新的可运行材料以各专题导读明确列出的范围为准。不收录私人来源 PDF、机器缓存或后台搜索目录。指向仓库内已有定义的链接使用相对路径；未收录的工作区文件明确标为来源记录，不伪装成下载链接。历史命令若依赖未打包脚本，不能直接在新克隆的仓库中执行。

The older archive did not change notation definitions or expanders. The 2026-09-20 import adds the explicitly listed implementations without changing the existing formal proofs. See the [repository overview](../README.md) or [中文主页](../README.zh-CN.md).

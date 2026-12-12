# 来源、版本与许可证 · [English](SOURCES.md)

## WBM-C（2026-12-13）

[WBM-C](research/wbm-c/README.zh-CN.md) 在本项目的 WBM 上引入完整段复制和段内编号。Python 和 NER 各自独立运行。NER 注册名为 `wired-bashicu-matrices-cantor-20261213`，可与原版同时安装。三个基本列入口调用同一函数。[集成测试](tests/wbm-c/ner.cjs)使用下文同一 NER 版本。

[独立 Lean 入口](lean/WBM-C/README.zh-CN.md) 依赖 WBM 的 28 个原模块，完整文件清单与公理报告见[记录](lean/WBM-C/audit.json)。[纸面证明](proofs/paper/wbm-c/order.zh-CN.md)在原 WBM 的矩阵证明和有限阶算术上下界上证明序型等号，BMS 的外部引用与 WBM 相同。

## WBM（2026-12-13）

[WBM](research/wbm/README.zh-CN.md) 是本项目新设计的记号。随附的 Python、NER、Lean 代码及双语文稿为本次实现。NER 注册名为 `wired-bashicu-matrices-20261212`，三个基本列入口采用同一函数。[兼容测试](tests/wbm/ner.cjs)核对 [NER 固定版本](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62)的注册、树和展开流程。

- 基础矩阵采用整块 BMS 的父项写法，参考 [Rachel Hunter 引理 2.5](https://arxiv.org/html/2307.04606v3#S2)。
- BMS 极限的识别及下界中下降列对手的想法来自 [Adam P. Goucher 的证明](https://github.com/apgoucher/z2_eq_bm4)及其 [MathOverflow 回答](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z#518402)。有限行精确对应的引用为[开放森林证明](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/FORESTS.md)。
- WBM 高层的证明用同一路径上的两项搬运处理高阶概括。其有限阶算术上下界独立于上述 BMS 序型等式。Lean 使用 4.33.1 标准库，源码与公理依赖见[独立记录](lean/WBM/audit.json)。

## StepMS 与两种分支 BMS（2026-12-09）

StepMS 由仓库作者 @hzyhhzy 与 fable5.2 共同创作。

[StepMS 展开器](notations/StepMS/StepMS.ne-rewritten.js)逐字节收录自提供的 `StepMS.ne-rewritten.js`，注册 ID 为 `stepms-open-v01`。本文采用默认指针视图和 `FS`，`FS_short` 和 `FS_alter` 在此文件中均指向同一函数。文件头的「良序性未经证明」写于本次比较证明之前。[Python 参考实现](notations/StepMS/open_stepms.py)为本仓库移植。

[全域比较](research/stepms/comparison.zh-CN.md)对应 NER 固定版本的 [BBM.ts](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/BM-like/BBM.ts)（Branching BMS）和 [BTBM.ts](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/BM-like/BTBM.ts)（BTBMS）的默认规则。BTBMS 标准域良序结果来自 @Asheep233，文稿列出调用的有限结构性质。[SRD 定位](research/stepms/srd-cut.zh-CN.md)以本仓库已有的[隐含首列 SRPD 实现](notations/SRPD/SRPD.ne-rewritten.js)为源。两篇比较均为纸面论证。

## BLBMS v2 与 BTBMS（2026-12-07）

- **记号作者为 @142857cs。** [BLBMS v2 展开器](external/BLBMS/BLBMS-v2.ne-rewritten.js)来自提供的 `blbms_v2 (1).js`，注册 ID 为 `blbms-v2`。只改文件名，保留原文件字节与换行。SHA-256 为 `cbc903b931f08dda752dfa0e09738ca50d8c68b3eb75283315183dfcca77c7e6`。脚本随附的说明未注明独立的再分发许可。
- **作为论证基础的 BTBMS 良序证明由 @Asheep233 给出。** [BLBMS 良序卷](research/blbms/well-ordering.zh-CN.md)借鉴 BTBMS 的序数标记和反射方法。甲篇文献 [3] 对应所提供的 `BTBMS_Z4_upper_bound.pdf`。BLBMS 的固定引用和截断还参考了 2026-11-08 的 `BLBMS-v2-independent-reconstruction-2026-11-08.pdf`。这两份外部原稿未打包。
- [比较卷](research/blbms/btbms-cut.zh-CN.md)采用 `BTBM.ts` 的默认 `FS`，引用 [zball-bz/btbms-formalization 固定修订](https://github.com/zball-bz/btbms-formalization/tree/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS) 的有限组合引理。戊篇第 10 节列出文件、定理名对应位置。外部 Lean 工程的这些引理与本仓库的跨系统纸面证明分开看待。

两卷整理自 2026-12-07 的三组研究稿 `blbms-zfc`、`blbms-pi21` 和 `btbms-into-blbms`。良序卷保留完整的组合论证和三阶核算。比较卷按依赖顺序编排，丁篇选录原终止列稿第 4 节所需的两条引理。早期试算、未决的相邻式等号及不参与证明的实验日志未收入。

## BTnSS 的固定行数 BMS 上界（2026-10-22）

[BTnSS／BMS 专题](research/btnss-bms/README.zh-CN.md)收录已完成的纸面比较和有限组合依赖，来源为 `bt3ss-bms-comparison-20261019` 与 `btnss-wellorder-20261013` 研究快照。[清单](research/btnss-bms/MANIFEST.json)记录原稿／收录版哈希，以及旧主文第1至3节的准确摘录范围；后续模型解释和大基数证明不收入，也不是此次比较的前提。英文主证明翻译自所收录中文主证明；局部引理保留中文全文。导航、显示公式定界符及已过时的总体进度句均记录了改动。

两份规则源与 NER 提交 `c539d8f68c5553da2d681c1251ea443b6b735e62` 相符（忽略换行差异），清单保存哈希和固定版本链接。Hunter 的 BMS 良序论文只引用，不重新分发。历史有限核验收据只统一为 LF 换行，不是新增数学证书。不新增私人 PDF、上游实现、实验套件、记号核心或 Lean 项目；附带收录／完整性检查脚本只核对来源和打包，不给外部材料推定新许可证。

## Laver 下界的 Lean 形式化（2026-11-06）

[laver_table_lower_bounds/lean](laver_table_lower_bounds/lean/README.zh-CN.md) 收录已完成的直接 Lean 证明：原版 BM4 意义下，`q(5) 存在 => q(5) > F_(lim(BMS)+omega+1)(3)`。数学源码只统一为 LF 换行；随附[来源清单](laver_table_lower_bounds/lean/PROVENANCE.json)、源码哈希核验和可移植的限时构建工具。八个有限 BM4 组合模块源自 EgoFakeFantasy/BMS-Well-Ordering-Lean，准确的来源／发布哈希及署名[另行记录](laver_table_lower_bounds/lean/YesMetaZFC/VENDORED.zh-CN.md)。不假定上游抽象良序性或集合论接口。此次形式化不认证归档文稿中的更强下界，也不是对 ZFC 语法推导的内部编码；不为上游材料新增许可授权。

## Laver 下界证明整理（2026-10-18）

[laver_table_lower_bounds](laver_table_lower_bounds/README.zh-CN.md)收录本次指定的三条研究路线及实际局部证明依赖。清单记录原稿与整理版哈希、链接迁移、旧固定输入段落的省略行号；三篇主文明确推导自然输入版本。仓库外原研究文件不变。固定随附用户提供的原版 IBLP 核心及本地 BMS 父表参考，供有限重放；没有导入外部 PDF 或增加 Lean 定理。出处及版本边界见[文献表](laver_table_lower_bounds/BIBLIOGRAPHY.md)。

## CDMN 的名称、规则修改与来源边界（2026-10-10）

CDMN 全称 **Compact Deep Mountain Notation**，对应 `compact-fs-design-20261008` 研究快照里旧称 **CDM** 的严格阈值候选。文件名、NER 注册 ID、显示名称、顶端及 JS 工厂接口现统一为 CDMN；旧称仅在来源记录中说明。仓库外原研究文件保留。

[来源清单](notations/CDMN/provenance.json)固定本地 JS 核心、适配器、构建器、独立 Python 核心、生成的 NER 文件和回归样例。当前采用 `cdmn-prefix-fs-20261009` 的前缀零项修改：JS 与 Python 均在零指标删除活动复制层末列；全部正指标操作、内部规范字符串和严格来源阈值不变。这是数学零项规则修改，不只是改名或改显示。旧回归样例中含零指标的路径已迁移到新规则，目标图保持不变。保留四种视图：默认 BTBMS 式、列表、完整列表及自然数行计数序列。单文件从核心与适配器确定性重建，使用前缀版新注册 ID；Python 只依赖标准库。

双语定义和[有限性质论文](proofs/paper/cdmn-properties.zh-CN.md)整理当前规则、源自 `cdmn-localization-20261009` 的新旧有限可达模拟、回退／比较／规模论证及 BMS 纸面下界。[研究目录](research/cdmn/README.zh-CN.md)另收录 `cdmn-s2-bms-20261009` 的 BMS 精确兄弟编码，以及 `cdmn-four-hour-bounds-20261010` 的最小深度节点与局部良序文稿，附英文配套，明确未决比较边界。旧插空证明加上版本限定：其短零指标宏属于旧规则；新规则只迁移有限模拟的存在性，不继承该步数界。四份旧 JSON、近期历史验收记录与当前有界测试分别标明。本次没有新增全局良序证明、Lean 证明、经独立审计的弱 KP 上界、公开网页验收或整体嵌入，不推定新许可证，不改其他记号及已有证明快照。

## DQDN 整理（2026-10-06）

[DQDN](notations/DQDN/README.zh-CN.md) 沿用 2026-10-05 的 `zomega-column-research-20261005` 增量生成器版本。[来源清单](notations/DQDN/provenance.json) 逐项记录 34 个导入实现、测试及中文文稿的原始／入库哈希和改动。NER 与原文件逐字节一致，包括 ID、默认项、四视图。Python 辅助文件 `lambda_columns.py` 收进本地，运行依赖只删除 `lcdn.py` 原来的相邻研究目录导入注入；测试的 NER 路径改为仓库相对路径。另澄清一处下界见证范围的报错文案，不改公式或规则。

新增内容是检查标准域的 `standard.py`、有界测试入口及其前端测试、双语使用／定义／证明／索引，以及英文研究配套。完整中文数学推导保留，只更新状态开头与引用，不把历史后续计划当作当前指令；长篇定位稿的英文配套明确为缩编。不移动或删除原研究文件，不收录恢复脚本、私人 PDF、超长默认示例或已弃用记号前端。

数学来源在相应正文引用：Girard 及相关函数解释、Hunter 的 BM4 证明、Montalbán–Shore 保守性、所引 System T 查询树定理，以及 Buchholz 原始树与秩约定。不转发这些论文。DQDN 结论按纸面论证标注，不是独立审稿或 Lean 认证；旧弱 KP 上界不套用到 DQDN。本次不推定新许可证，不改其他记号、Lean 工程或 PDF 快照。

## CTN 的命名与来源边界（2026-10-01）

[CTN](notations/CTN/definition.zh-CN.md) 全称 **Comprehension Table Notation**，收录原研究名 CTN2 的线性基本列版。最初名为 CTN 的旧展开前端作废，不作为竞争定义收录；仓库外的原始研究文件没有删除或覆盖。

来源为 `ck-pseudo-notation-20260927` 快照，小序数工作更新至 9 月 28 日。[provenance.json](notations/CTN/provenance.json) 记录六份实现／样例的原始与收录哈希及改动：JS 标签、ID、帮助改名；原 CTN2 Python 前端改为 `ctn.py`；共用逻辑检查器原样抽出为 `ctn_table.py`，不带入其后的废弃前端。稀疏生成器／辅助模块只改依赖和名称，ω^ω 数值证书以紧凑 JSON 完整保留。不加入约 70 MB 的原始串、ZIP、临时输出或私有绝对路径。

双语定义把完整有限检查器与当前列规则整理为独立可读文档；[CK 初始段证明稿](proofs/paper/ctn-well-founded-part.zh-CN.md)合并已有逻辑树与后继填充论证，小序数文档保留原有纸面计算。这是整理与翻译，不是新的第三方终审。Harrison 定理和 ω-模型超算术封闭性在正文中注明来源，不复制其 PDF 或代码。CTN 全局不良序，没有 Lean 项目。本次不推定新增许可证，下述许可边界不变。

[有限验证记录](tools/ctn-validation.json)固定实际收录代码及测试的哈希。语法 oracle 和样例不再导入废弃 CTN 展开器或私有 NER 工作目录；历史本地主站测试改为独立注册桩，所以此次不声称完成网页点击验收。其他记号及 Lean 源文件不变。

## SRPD 与 TBMS 分析整理（2026-09-28）

[SRPD](notations/SRPD/definition.zh-CN.md) 是既有 RPD 低段的父列表坐标化，也是普通 e0MN `1,3` 以下的等价呈现；不是宣称重新发明了 e0MN。e0MN 与 strong e0MN 仍明确归属 @test_alpha0。NER 和 Python 来自本地 `m13-lists-20260926` 研究快照，均保持原数学规则和界面；[来源清单](notations/SRPD/provenance.json)固定两个实现与两个回归样例的原始及收录哈希。

双语定义与[公共初段说明](notations/SRPD/correspondence.zh-CN.md)把隐含首根、有限底部及端点指标偏移写明。[SRPD／TBMS 总结](research/srpd-tbms/README.zh-CN.md)整理既有的两条最终承载路线，不是重新独立审定全部递归模拟。[最终路线材料](research/srpd-tbms/archive/README.zh-CN.md)保留25篇必要证明／引理、39份运行与核验代码、2份路线核验记录和7份上游源码／编译文本，共73份逐项固定的材料；另有双语导读及复现入口。[来源记录](research/srpd-tbms/source-records.json)与[清单](research/srpd-tbms/archive/manifest.json)区分原始和发布哈希。

本次精简移除无关历史探索的仓库副本，原始研究文件仍在仓库外。必要的截行引理只保留原 §§1—3；可选障碍和候选搜索段落明确省略，清单逐项记录。保留的引理正文、数学内核与预算断言不变；原有状态提示、链接重定位、私人路径脱敏和加载器可移植性改动仍注明。第三方代码的归属及未解决许可边界见[专门说明](research/srpd-tbms/archive/vendor/README.zh-CN.md)。其他记号实现、纸面证明、Lean 源码及验证收据未改；没有新增证书范围。

## FMP 收录（2026-09-23）

FMP 是本项目设计的研究记号，不是把 IBLP 或延迟补点 DMP 改名。[来源清单](notations/FMP/provenance.json)固定 2026-09-20 的全补实现及收录后哈希。两个 Python 模块与该快照逐字节相同。NER 只改显示名、证明状态帮助，并增加两个初始例子；数学函数、五种显示及保护预算不变。原注册 ID 保留，以兼容已保存数据。

双语定义与[良序证明稿](proofs/paper/fmp-well-ordering.zh-CN.md)是既有研究论证的新发布版，合并了后续补齐的内部延伸和最小坏 cap 细节。证明使用 ZFC + I3，未 Lean 核验或独立终审；不扩充既有 Lean 收据，也不声称弱 KP 证明。文稿通过公开链接引用 IBLP、Dougherty、Goldberg；不转载第三方 PDF 或私人文稿。原有许可证边界保持不变。

## BMS 下界文稿来源（2026-09-23）

单独的 2026-09-23 [BMS 到 FMP 比较](proofs/paper/bms-le-fmp-12242444.zh-CN.md)将八列承载式论证改写为直接针对原始 FMP 的版本，给出原始五列表、完整补点计算和闭合带模拟。不引入按输出列数重编号或私人延迟补点依赖。数字式 BMS 测试参考由数学定义重新编写，没有复制外部未授权实现。已收录的 BMS 父表引理仍是明确的数学依赖；不新增 Lean 定理或最优性声明。

## 比较与展开器收录（2026-09-20）

[比较总览](research/order-comparisons/README.zh-CN.md)收录选定的既有纸面论证，证明稿保留原语言，仅整理链接及私人机器路径；历史证据与条件假设明确保留。[导入清单](research/order-comparisons/import-manifest.json)记录原始和收录后哈希。不转载私人来源 PDF，不收录无关的 PPS4S。

ACD、CSD、ICP 是本地研究设计，随附双语 Markdown 规则及已有 NER／Python 内核。ACD、CSD 不新增整体良序定理。ICP 已知非良序：仅更新 Python 文档字符串和 NER 帮助以注明已有反例，不更改数学规则。CSD 局部计数模块只调整文档引用。ICP 反例稿的旧哈希固定整理前版本，清单另记录整理后版本。

**e0MN 和 strong e0MN 均由 @test_alpha0 发明。** [外部记号目录](external/README.zh-CN.md)收录 2026-09-17 普通版快计数版本和 2026-09-19 新 strong 快计数版本。原有 `Made by test_alpha0` 署名保留，文件头进一步明确作者。计数及加速为本地增补；原展开、比较和绘图函数不变。新 strong 的来源是 `strong_e0MN (1).js`，不是旧 `strong_e0MN.js`，隐含系数 1 也参与搬运。不公开私人来源目录的绝对路径。

**许可边界：** e0MN 原件由用户提供用于研究，本次按要求收录；这只确认署名与版本，不等于获得再分发许可证。本次未确认原件适用的许可证，公开再分发前仍须确认许可。本步骤不指定许可证、不提交、不推送；下文原有第三方来源提醒继续适用。

2026-09-17：默认 ARD2 换成轮廓版。原 21 个数学模块移到 `lean/ARD2-legacy/src/`，内容哈希不变；新版另有 7 个模块，显式依赖旧语义。旧、新精确闭包分别为 51、57，联合闭包为 338。旧稿、程序和五种显示均保留，来源边界不变。当前证明范围见[新版说明](lean/ARD2/README.zh-CN.md)；新旧同构仍是纸面结果。

## CWY 系列新增（2026-09-17）

以下三份 NER 文件与选定本地版本逐字节相同：

| 脚本 | SHA-256 |
| --- | --- |
| `notations/CWY/wY-CWY.ne-rewritten.js` | `c2c1c3c9f83d7b69588e95b53503e6d42c86c092aac170c2db6ffce2d5ca61f5` |
| `notations/CWY2/CWY2.ne-rewritten.js` | `02b4f334f4c84d5c088a740d0f0a33fee1e1821105bb1dc8baf9228ca0a1a3ee` |
| `notations/Omega-CWY/Omega-CWY.ne-rewritten.js` | `4750912d8fb926c05f49476ba5408bb7a51e444849509411bf4e377423429414` |

CWY 的 JS 保留原 wY 展开并添加根部拉长视图，不实现数学 CWY 的种子移位和有限内部界；
随附两个仅依赖标准库的 Python 模块实现后者。CWY2 的直接核心与可选几何显示分离，
展开不恢复山脉；冻结代码中的“等价待证”早于已收录的[等价文稿](proofs/paper/cwy2-equivalence.zh-CN.md)。
Ω-CWY 保留已选 D[b+1]、三视图、计数超限保留精确前缀及完整图，可读源码与仅写本目录的构建脚本
能复现 bundle。其整体良序性未证明。

CWY 和 CWY2 包含来自 [ne-rewritten](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62)
的适配源码，本地基础提交为 `c539d8f68c5553da2d681c1251ea443b6b735e62`，
主要涉及 `src/notations/Y/Omega_Y.ts`、绘图工具及通用工具。
工作副本已有适配修改，故以 bundle 哈希固定实际交付，不能声称其等于未修改的上游提交。
保留 NER 所记 Yukito/Naruyoko 的 wY 出处。代码注释中的旧构建路径只是历史来源，
不是本仓库可执行的构建命令。未收录整个宿主应用、用户数据、浏览器状态、依赖或私人研究副本。

**再分发提醒：**所检查上游树没有 LICENSE、COPYING、NOTICE 文件，包清单也未声明许可。
保留署名不等于获得许可。这次按请求放入本地仓库的文件含上游衍生代码；
公开再分发前应确认许可或获得相应授权。本次不替项目选许可证，也不执行 push。

CWY 定义收入已有最高轮廓、根部拉长和内部界的纸面论证；CWY2 文稿收入已有逐项等价证明，
明确依赖所给 *Well-foundedness of the Weak-Magma omega-Y System in KP with an Uncountable Ordinal*
（`omega-Y-Weak-Magma-KP.pdf`）的有限引理。私人原稿不转载，本次未重新独立审计其整篇证明，
也不将其当作 Lean 证书。Ω-CWY 只收录已有规则和局部片段论证。原七系统 Lean 范围不变。

2026-09-16 更新：默认 ARD 为轮廓简化版，旧内核完整保留在 ARD-legacy。新版 Python 与 7 个私有 Lean 模块为本次新增；新良序证明核查 56 个模块。以下早期“ARD 原样内核”说明均指 ARD-legacy；新的完整规则、等价与比较范围见 [ARD](notations/ARD/definition.zh-CN.md).


本包是 [column-ordinal-notations-hzy](https://github.com/hzyhhzy/column-ordinal-notations-hzy) 于 2026-09-14 整理的源码快照。来源与证明边界也是交付内容，不会为了展示方便而删去。

## 记号实现

LRD、Ω-LRD3 继续与选定工作版本逐字节一致。RPD、ARD 新增文字和三角表格两种邻接表显示，并更新注册信息；每份文件完整嵌入提交 `542d47a` 中此前发布的原脚本，统一换行符后核验原文不变。展开、比较、已有显示和原资源保护均保留，新视图另设完整输出保护。下表哈希固定交付文件的实际字节。

| 脚本 | SHA-256 |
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

RPD 是当前按列比较、带山脉图及邻接表显示的版本，不是早期按操作历史排序的记号。浏览器菜单名为 `RDP`，记号及文件名仍为 RPD。LRD 使用固定的序数多项式行标。Ω-LRD3 的生成包包含至指标 `b`，顶端基本列采用每级只加一列的种子塔。不收录其他 Ω-LRD 实现。

ARD 全称为 *Anchored Row Diagrams*（锚定行图）。它用此前列的地址作为行锚，四个关系坐标一起移动。所选独立浏览器脚本为弧线图版本，根标签保留圆圈或胶囊外框；本次加入未改数学规则及资源保护。Python 模块保留可读的 `AnchoredRows` 类与最大根压缩。未把旧山脉图 ARD 另作为重复实现收录。

IPD 全称为 *Iterated Profile Diagrams*（迭代轮廓图）。零起始 JS 与可读 Python 均与已证明的参考版本逐字节一致；`notations/IPD/ipd.py` 的 SHA-256 为 `12d3f08fd38fc51aa78b9972bae2d5e02fc8efc09de085a9b1752880948ebab1`。所有嵌套头中的 ROOT/SELF 都参与移动，保留列表、计数和完整树形显示；`FS`、`FS_alter`、`FS_short` 规则相同。冻结代码的历史注释以当前论文为准。不收录实验性的 TPD、wY 比较草稿。

ARD2 是 Anchored Row Diagrams 的全上下文版本。新增可读的 `ARD2` Python 类与 NER 脚本使用行、根两种 SELF，并生成直到接缝自身的根包。保留精确的列表／计数／弧线／文字邻接／表格邻接显示；局部计数专门适配双 SELF 规则，不套用旧 ARD 捷径。旧记号源码及规则均未改变。Lean 子项目重组时，只更新 NER 脚本中的两处说明路径及 Python 文档字符串中的一处路径，数学与绘图算法均未改动；因此 ARD2 两个实现文件不再与提交 `e2bdd08` 逐字节一致。Python 文件当前 SHA-256 为 `05a9b14d9897db8e64e2c907eb3d3e326e6768600e1c7fcb27cd336990fb2e68`；其他五个记号实现与此前二十份 PDF 仍与该提交逐字节一致。

SPD 全称为 *Slot Profile Diagrams*（潜边轮廓图）。固定 2026-09-14 版本采用四整数关系、最高可见头纤维、LATENT 低包、严格连接守卫、仅第二块起的同头携带和完整纯来源副本。共享递归头从实际此前列派生，不作为独立树字段输入。不收录实验性 refresh/splice 变体及非严格连接变体。NER 脚本相对固定研究版仅修改开头的文档链接，规则、两种显示和资源保护均未改变。

SPD Python 核心及独立标准计数解码器与该固定版本逐字节相同。SHA-256 分别为 `c3f72538aa71f8b4f43cf593d00731bfff38cafa3705462d1736de203591b826`（`spd.py`）及 `34e8a7a26a225c3d2dbd837baad3805fd02436b071faa356852524e5d0fdf075`（`spd_count_decode.py`）。解码器在预算足够时可以判断标准性，不把超时当作否定答案。发布测试使用独立的元组参考，不导入私人研究目录。此次加入不修改原六个记号实现或七个 Lean 项目。

Python 文件提供只依赖标准库的独立数学核心。RPD、LRD 由已有简易核心整理；Ω-LRD3 按规则实现，并与 `tests/omega3_tuple_reference.py` 内的旧有限元组参考独立对照。这三个实现不设数学截断规则，也不判断标准域成员资格。有界测试是实现一致性的证据，不是全输入解释器等价定理，也不能替代良序证明。

宿主为 [ne-rewritten](https://smilelee-lyx.github.io/ne-rewritten/)。本包不复制宿主源码、用户数据或浏览器状态。测试中的注册接口桩不等于新做了一次完整浏览器集成测试。 2026-09-17 新增 CWY／CWY2 的上游衍生代码是上文明确记录的例外。

## 证明来源

合写论文完整呈现四个记号的弱 KP 论证，中英文均为全文，不只是摘要翻译。来源稿为用户提供的简化稿 *A Short Proof of 1-Y Well-Ordering in KP with ω₁*。本包**不再分发该来源稿**；其识别哈希及公开背景文献见 [论文参考资料](proofs/paper/well-ordering.zh-CN.md)。读者无需访问原作者电脑上的文件路径。

独立的 [ARD 论文](proofs/paper/ard-well-ordering.zh-CN.md) 把有限需求方法扩展到动态行引用，完整记录带保护条件的关系、闭高度供应、四坐标拼接、标准域论证及弱公理账本。两种语言均为全文。普通 Lean 实现实际构造所需关系及初始供应，而非将其作为假设；有限并集规格、压缩根与完整根的比较桥也是单独的定理，不是从解释器测试推测的结论。

[IPD 论文](proofs/paper/ipd-well-ordering.zh-CN.md) 收录完整直接 KP 树秩、有界递归、初等高度和显式 Bad/Ext 见证闭包两条路线、真实整图拼接及从 L 转移集合秩。[定义对应审计](proofs/paper/ipd-fidelity.zh-CN.md) 区分 Lean 数学算法与纸面源语言对应、JS 精确剪枝证明。40 个 IPD 模块使用既有 `IPD...` 导入名，源码规范化记录于清单，原有证明模块不变。

[ARD2 论文](proofs/paper/ard2-well-ordering.zh-CN.md) 给出有界行根对优先递归、四种顶端谓词、pointed pair 端点一致性、强供应、实际双 SELF 拼接及绝对集合秩。21 个新增 Lean 模块真实构造关系及见证闭包，七系统联合入口另导入压缩／全根桥。普通 Lean 不是对象语言 KP 推导，也不是 ARD2 大于 ARD 或 IPD 的证明。

有限 Y 几何固定到 [Phyrion1343/1Y-Well-Ordering-Lean](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean/tree/1689b21131b488ec2ba2515bd630360371a2389d)，提交为 `1689b21131b488ec2ba2515bd630360371a2389d`。本包保留继承祖先 Y 定义，明确不声称它与原 Naruyoko JavaScript 全域等价。普通 Lean 证明与限定公理体系的纸面证明具有不同验证范围。

七个 Lean 证明现在是同一仓库内的独立子项目。各自精确源码导入清单为 [Y](lean/Y/sources.json)（189 模块）、[RPD](lean/RPD/sources.json)（36）、[LRD](lean/LRD/sources.json)（41）、[Ω-LRD3](lean/Omega-LRD3/sources.json)（44）、[ARD](lean/ARD/sources.json)（50）、[IPD](lean/IPD/sources.json)（55）、[ARD2](lean/ARD2/sources.json)（51）。每份清单是本项目的完整依赖闭包，包含需要的共享模块及相应压缩根／树比较附加入口，而不是把总闭包复制七遍。只有 Y 包含 12 个固定外部 BMS 模块。

[共享包](lean/shared/sources.json) 拥有 35 个源码模块，同一物理源文件由各记号复用，不重复复制；每个记号只导入自己需要的共享子集。有些共享文件仍保留历史 RPD／LRD／ARD 前缀，因为其中同时包含被复用的有限引理及原有声明，不能按文件名前缀判断项目归属。[布局清单](lean/layout.json) 记录每个模块的归属与仓库相对文件路径；源码记录的 `source` 保留溯源含义，`file` 才是当前内置文件位置。

[总清单](lean/sources.json) 仍覆盖全部 322 个模块，`lean/src` 只保留四个联合审计入口。本次迁移 306 个文件，310 个内置 Lean 文件的字节及模块名均未改变；161 个上游 Y 模块现位于 `lean/Y/src`，外部 BMS 源码仍不内置。换行归一化哈希与原始上游记录均保留。固定依赖版本、验证状态及最终定理索引见 [lean/README.zh-CN.md](lean/README.zh-CN.md)。

双语 [SPD 文稿](proofs/paper/spd-well-ordering.zh-CN.md) 汇总固定规则的局部秩接口、正的新父子句、端点一致性与闭高度供应、精确连接拼接、最小末标签秩及标准后代锥论证。既有 KP 秩和见证闭包机制准确引用随附 IPD 论文。**没有 SPD Lean 形式化或内核收据。** 此次纸面文稿不扩充七系统 Lean 验收范围，也不主张与 ARD、ARD2、wY 或整个 IPD 的序型大小比较。

## 许可证边界

- 本项目自己的记号代码、Python 代码、论文与打包工具尚未选择公开许可证。发布仓库本身不会自动授予开源许可。
- 收录的 161 个未修改 Y 模块保留上游 Apache-2.0，副本位于 [lean/licenses/1Y-Apache-2.0.txt](lean/licenses/1Y-Apache-2.0.txt)，原有源码声明也保留。
- 检查的固定版本 [BMS 仓库](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean/tree/bae7e3d741f24a56d80da9b99c1345562cd10c2d) 没有 `LICENSE` 或 `NOTICE` 文件，因此本包**不内置其源码**，只在构建时获取固定依赖。不能靠推测为它指定再分发许可。
- Mathlib 和文档渲染包属于外部依赖，各自保留许可证。安装包、字体和编译缓存均不是发布源码。

本项目尚未选择整体许可证。公开可见不等于授予一揽子再使用许可；应保留上述第三方声明，并在再分发其他源码材料前检查相应许可。

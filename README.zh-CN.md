# 列图序数记号 - HZY · [English](README.md)

## [什么是一个“denable”的序数记号？](denability/README.zh-CN.md)

随着 GPT-6.3 Astra 的发布，发明一个强度达到 $\mathrm{PTO}(\mathrm{ZFC})$ 甚至 $\mathrm{PTO}(\mathrm{I0})$ 的序数记号，已经没有什么难度了。取而代之的问题是，**能否设计出一个强度超过 $\mathrm{PTO}(Z_3)$，却依然像 BMS 那样容易分析的序数记号？**

规则简洁、展开规律整齐、容易与其他记号建立对应，这些特点让一个记号适合用作衡量序数的标尺。这样易于直觉分析的记号称为 **“denable”**。

[阅读全文](denability/README.zh-CN.md) · [查看强度与可扽性对照图](denability/assets/strength.zh-CN.svg)

---

9 月 11 日 20:00，@Phyrion 公布了 [Y 序列的良序证明](https://github.com/Phyrion1343/1Y-Well-Ordering-Lean)。不久后，@test_alpha0 进一步将所需的公理体系降低到 $KP_\omega+\text{存在不可数序数}$。本仓库收录 GPT6-astra 在阅读上述证明后设计的 RPD、LRD、Ω-LRD3、ARD、IPD、ARD2，以及它们的良序证明。其中，RPD 的定义所需篇幅短得多；下面的纸面比较链证明其序型不小于固定版本 1Y。LRD 和 Ω-LRD3 则是在此基础上进一步扩展得到的记号。ARD 则把行标改为此前列的地址，使行坐标本身也随展开移动。IPD 则使用有限层迭代树轮廓，连嵌套头内的引用也随列搬运。ARD2 回到每组仅三个自然数坐标的形式，允许行与根同时引用本列，并生成覆盖全上下文的根包。六者均有同一公理体系下的纸面良序证明。与 omega-Y 的比较和公共初段见下文。

本仓库收录列式记号的定义、可执行基本列展开器与证明／状态说明，也包含明确标注的伪序记号。源码快照更新于 **2026-12-13**，仓库地址为 [hzyhhzy/column-ordinal-notations-hzy](https://github.com/hzyhhzy/column-ordinal-notations-hzy)。名称中的 `hzy` 来自仓库所有者的名字。

记号实现收录 **SRPD、RPD、LRD、Ω-LRD3、ARD、IPD、ARD2、SPD、CWY、CWY2、Ω-CWY、ACD、CSD、ICP、FMP、CTN、DQDN、CDMN、StepMS、WBM、WBM-C**，其中候选、失败版本和伪序记号明确区分。记号良序性的 Lean 证明覆盖 **Y、RPD、LRD、Ω-LRD3、ARD、IPD、ARD2、WBM、WBM-C**。另保留旧版 ARD-legacy、ARD2-legacy，其他 Ω-LRD 版本不收录。外部的 e0MN 系列和 BLBMS v2 另行收录并注明作者。

## Free Return 与 Zermelo 集合论（2026-12-18）

给每行的高度加上批内编号，就得到一个 [11 行大数程序](research/free-return/F.py)。按[纸面推导](research/free-return/README.zh-CN.md)，它最终超过每个 $Z$ 可证全的一元数值函数，ZF 则能证明它全停。[任意接回](research/free-return/arbitrary/notes.zh-CN.md)允许更多分支，整棵树是否良基仍然未知。

## $Z_\omega$ 记号的设计尝试

GPT-6.3 Astra 设计了[一系列序数记号](research/zw-design/README.zh-CN.md)，按纸面推导，它们的序型为 $\mathrm{PTO}(Z_\omega)$。有些规则很短，例如[用于忙碌海狸构造的调用树](research/zw-design/07-related/bb-zw/FGH.zh-CN.md)，只用 [11 行 Python](research/zw-design/07-related/free-return/children.py) 就能枚举每个节点的直接子节点。让基本列更整齐的尝试收效有限，仍常遇到[突然跳级、每项都拖着低阶尾巴](research/zw-design/cases.zh-CN.md)等现象。

## WBM-C 与独立加数（2026-12-13）

**每个 1 开始一个独立加数。** 在 [WBM-C](research/wbm-c/README.zh-CN.md) 中，`1,3,1,3,1,2,4` 表示 $\lim(\mathrm{BMS})\cdot2+\varepsilon_0$。展开末段 `1,2,4` 时，前两个加数原样保留。默认显示全部数字，切换到“分段和”才合并相同段的重数。

$$
 \lvert(1,n)\rvert=\mathrm{PTO}(Z_{n-1})\quad(n\ge3),\qquad
 \boxed{\lim(\mathrm{WBM\text{-}C})=\lim(\mathrm{WBM})=\mathrm{PTO}(Z_\omega)}.
$$

- [定义](notations/WBM-C/definition.zh-CN.md) · [中文定义 PDF](notations/WBM-C/definition.zh-CN.pdf) · [五视图 NER](notations/WBM-C/WBM-C.ne-rewritten.js) · [Python](notations/WBM-C/wbm_c.py)
- [Lean](lean/WBM-C/README.zh-CN.md) 证明良序、计数比较、标准域恰为单段不增的有限和，以及加法结合律。
- [纸面证明](proofs/paper/wbm-c/order.zh-CN.md)给出康托尔标准形和各个种子的序型。[增长率证明](research/wbm-c/README.zh-CN.md)说明同一端点的 SGH 与 FGH 比较仍成立。


## WBM 与有限阶算术（2026-12-13）

[WBM（带连线的 Bashicu 矩阵）](research/wbm/README.zh-CN.md)的计数序列直接按字典序比较。外顶端第 $n$ 项在 $n\ge2$ 时是 `1,n`。普通展开删末列再拼等宽块，第一份就确定了返回列的全部种类。`1,2` 是 $\omega$，`1,2,4` 是 $\varepsilon_0$，`1,3` 是 BMS 极限，`1,4` 是 $Z_3$ 的证明论序数。

$$
 |(1,n)|=|Z_{n-1}|_{\rm WO}\quad(n\ge3),\qquad
 \boxed{\lim(\mathrm{WBM})=|Z_\omega|_{\rm WO}}.
$$

- [定义](notations/WBM/definition.zh-CN.md) · [四视图 NER](notations/WBM/WBM.ne-rewritten.js) · [Python](notations/WBM/wbm.py) · [计数、前缀与增长形状](notations/WBM/regularity.zh-CN.md)
- [独立 Lean 项目](lean/WBM/README.zh-CN.md)证明确定的基本列及其生成域良序，且按计数比较恰好等价于展开可达序。
- 纸面证明给出[有限行 BMS 定位](proofs/paper/wbm/matrix.zh-CN.md)、[有限阶算术上界](proofs/paper/wbm/upper.zh-CN.md)和[反向下界](proofs/paper/wbm/lower.zh-CN.md)。在 `1,4` 及更高的双列种子和外顶端，[同一端点的 SGH 经过线性换元即可超过 FGH](research/wbm/growth.zh-CN.md)。

## StepMS 阶梯矩阵（2026-12-09）

StepMS 由仓库作者 @hzyhhzy 与 fable5.2 共同创作。

StepMS 的一列用父地址和累计段顶记录各段。段顶本身也是列串，可以指回外层。仓库收录双语定义、原版三视图展开器与 Python 参考实现。[中文定义](notations/StepMS/definition.zh-CN.md) · [NER](notations/StepMS/StepMS.ne-rewritten.js) · [Python](notations/StepMS/open_stepms.py)

- **整体比较。** $\lim(\mathrm{StepMS})\le\lim(\mathrm{BBMS})=\lim(\mathrm{BTBMS})$。三个全标准域嵌入给出这个结论，也把 BTBMS 的良序性传给 StepMS。StepMS 一侧能否取等尚未确定。[比较证明](research/stepms/comparison.zh-CN.md)
- **SRD 的位置。** 这里的 SRD 即隐含首列的 SRPD。它的整个标准域能嵌入 StepMS 指针式 `V = ()(1^(1))(2)` 的严格初段。结合既有 SRPD 有限行库引理，还可把 `X = ()(1^(1))(1)(3^(1))` 的初段严格放在 SRD 极限以下。上端 $|V|$ 与 SRD 极限的等号未决。[定位证明与端点路径](research/stepms/srd-cut.zh-CN.md)

## BLBMS v2 良序与 BTBMS 极限（2026-12-29）

**BLBMS 由 @142857cs 提出。这里的良序论证借鉴了 @Asheep233 的 BTBMS 良序证明。** [原版 NER 脚本](external/BLBMS/BLBMS-v2.ne-rewritten.js)按原文件逐字节收录。

- [全域严格上界](research/blbms/proof.zh-CN.md)（[Lean](research/blbms/lean/README.zh-CN.md) · [PDF](research/blbms/proof.zh-CN.pdf)）覆盖默认 `FS` 的整个归一化标准域，得到 $\lim(\mathrm{BLBMS})<\mathrm{PTO}(\Pi^2_1\text{-CA}_0)$。
- [序型等号](research/blbms/btbms-cut.zh-CN.md)（[PDF](research/blbms/btbms-cut.zh-CN.pdf)）取列标版 `J = ()(1^(2))(2)`，证明 **严格小于 $J$ 的标准 BLBMS 式构成的良序，其序型恰为整个 BTBMS 的极限**。因此 $\lim(\mathrm{BTBMS})<\lim(\mathrm{BLBMS})$。

切口等号见纸面证明。[专题目录](research/blbms/README.zh-CN.md)列出已形式化的严格嵌入、iBLP 上下界和核验方法。

## BTnSS 的固定行数 BMS 上界（2026-10-22）

新增[双语研究论证](research/btnss-bms/upper-bound.zh-CN.md)，拟证明对每个有限 $n\ge2$，

$$
\lim(\mathrm{BTnSS})\le |(0^{n+1})(1^{n+1})(2^{n+1})(3^{n+1})|
<|(0^{n+2})(1^{n+2})|.
$$

源对象为 **strong BT*(-1)Y-nSS v2**，右端是**标准 $(n+1)$ 行 BMS 的上确界**，采用 BM4 短基本列。目标是整个标准域的保序嵌入，不是等号或逐指标展开交换。[证明专题](research/btnss-bms/README.zh-CN.md)收录有限不变量、上下文运输等配套论证、来源清单和有界核验记录。

**原稿的完成判定已撤回：仍有数学证明缺口，不只是缺少 Lean 翻译。** 尚须补齐标准域块不变量、完整块运输、具体覆盖及目标标准性；原始矩阵的保序编码与统一字典序界不足以推出上述序型界。目前没有发现推翻主结论的反例，但不能将其列为已证明的上界。[独立 Lean 项目](lean/BTnSSBMS/README.zh-CN.md)只认证已完成的局部结果，不改动既有记号实现和七个已收录的 Lean 项目。

## Laver 表下界与 Lean 形式化（2026-11-06）

**[Lean 已核验的条件下界](laver_table_lower_bounds/lean/README.zh-CN.md)：** 若 $q(5)$ 存在，则 $q(5)>F_{\Lambda+\omega+1}(3)$，其中 $\Lambda=\lim(\mathrm{BMS})$。[最终定理](laver_table_lower_bounds/lean/LaverLowerBounds/OriginalBMSBound.lean)采用原数值版 BM4，不假设 I3，没有自定义公理。这是 Lean 通常基础下的直接数学证明，未另行编码 ZFC 句法推导；下述更强纸面结果不在本次认证范围内。

在 **ZFC + I3** 下，置 $\alpha_1=\Lambda$、$\alpha_{n+1}=\Lambda\omega^{\alpha_n}$：

- [**BMS 指数塔下界**](laver_table_lower_bounds/01-blp-tower.zh-CN.md)：$q(5)>F_{\alpha_6}(M-1)$，且 $q(5)>H_{\alpha_7}(M)$，采用文中的基本列及自然输入。
- [**IBLP modify 次数界**](laver_table_lower_bounds/03-iblp-modify.zh-CN.md)：从指定初值 $S_*$ 出发，保留标记补全的 paper-guard modify＋删行总次数小于 $2^{q(5)}$，其中删行次数小于 $q(5)$。

另已收录[更小端点的 BLP、BMS 纸面下界及严格端点比较](laver_table_lower_bounds/lower_endpoints/README.zh-CN.md)（2026-11-14，ZFC + I3），包括各自端点小于 $J_{13}(\gamma_{16})<J_{11}(\kappa_3)$ 的证明。

## CDMN：前缀零项修改及局部结论（2026-10-10）

[**CDMN — Compact Deep Mountain Notation，紧凑深层山脉记号**](notations/CDMN/definition.zh-CN.md) 收录独立四视图 [NER](notations/CDMN/CDMN.ne-rewritten.js)、[Python 核心](notations/CDMN/cdmn.py)、双语定义、[有限性质论文](proofs/paper/cdmn-properties.zh-CN.md)及[研究索引](research/cdmn/README.zh-CN.md)。两份实现已同步为**前缀零项版**：活动复制层的 `[0]` 删除该层末列，外围只替换受影响的行；正指标不变、不平移。保留默认“BTBMS式”、“列表”、“完整列表”和自然数行“计数序列”，计数范围外自动回退 BTBMS 式。NER 使用新注册 ID，隔离旧零项规则下的保存树。

更新后的纸面引理给出新旧规则的有限可达关系相同，不是逐指标展开路径相同，也不证明整体良序。[BMS 等号论文](research/cdmn/papers/s2-equals-bms.zh-CN.md)给出 `()(1^(1)) = lim(BMS)`，以及 `()(1^3) = BMS(000)(111) = BO`。近期[深度／TBMS 结论](research/cdmn/depth-and-tbms.zh-CN.md)、局部完整后裔锥良序论证及 [BTBMS 比较候选](research/cdmn/btbms-comparisons.zh-CN.md)另行整理。其中，纸面论证把 `T=()(1^(1))(1)(3^(1))(3)` 定位为标准域内后裔嵌套深度无界的最小节点，给出 `lim(TBMS) ≤ T`；局部良序论证推进到 `R∞=()(1^(1))(1)(3^(1))(3^2)(5,3)(6^(1))`。这些是自审纸面论证，不是 Lean 认证，也没有完成弱 KP 公理上界核算。

**整体良序性未决，尚未找到标准无穷降链。** `A=()(1^(1)())`、甚至其第二基本项的良序性，以及整个后裔域的 BTBMS 上界嵌入仍未完成。不声称与整个 SRPD/e0MN 的大小关系。运行 `python -B tests/cdmn.py`；[验收收据](tools/cdmn-validation.json)区分有限测试、预算未知及数学证明。其他记号实现、PDF 和 Lean 项目不变。

## DQDN 及其结论归档（2026-10-06）

[**DQDN — Demand Query Diagram Notation，按需查询图列记号**](notations/DQDN/README.zh-CN.md) 现收录不改规则的四视图 [NER](notations/DQDN/DQDN.ne-rewritten.js)、本地依赖完整的 Python 实现及检查标准域的[公共入口](notations/DQDN/standard.py)、双语定义和[纸面良序论证](proofs/paper/dqdn-well-ordering.zh-CN.md)。良序对象是同一个 TOP 的标准域，不是任意无类型裸图。旧记号的弱 KP 上界不自动套用，也没有新增 DQDN Lean 项目。

[结论与证明总览](research/dqdn/README.zh-CN.md) 保存三视图等号表、ζ₀/Γ₀/BHO 承载下界、BO 约定、全局 ≥PTO(Zω) 论证，以及 $\lim(\mathrm{BMS})\le\mathrm{PTO}(Z_2)\le|\mathrm{TOP}[2]|$ 和四行 BMS 的严格界。**纸面论证、有限核验与未决结论明确区分。** 没有证明 TOP[2]=PTO(Z₂) 或 lim(DQDN)=PTO(Zω)。完整中文推导保留并附英文配套；长篇定位稿明确采用英文缩编。

TOP[1] 的纸面值为 ε₀，TOP[2] 的计数字为 `1,2,1,2`。NER 默认六个小节点不变，不恢复 880 列 ω^ω 默认示例。[验收](research/dqdn/validation.zh-CN.md) 与[来源记录](notations/DQDN/provenance.json) 保存迁移及有界复核情况。其他记号、PDF 和 Lean 项目不变。

## CTN：良序初始段为 CK 的可计算伪序（2026-10-01）

[**CTN — Comprehension Table Notation，概括表伪序记号**](notations/CTN/definition.zh-CN.md)，即研究文件中原称 **CTN2** 的线性基本列版。现在统一命名为 CTN；最初名为 CTN 的旧展开规则作废，不另行收录。原 CTN2 的数学规则不变。

实际列只有 1、2，按普通字典序比较。展开只删改末列，A[0] 删末列，A[n] 是 A[n+1] 的完整前缀；末列 1 恰好判别后继，非后继基本列在第 1 项之后每次恰增加一列。`12=ω`。

**全系统特意不是良序。** [双语纸面论证](proofs/paper/ctn-well-founded-part.zh-CN.md)给出 $\operatorname{otp}(\mathrm{WF}(\mathrm{CTN}))=\omega_1^{CK}$，不是全体良序证明，也不是 PTO(Z₂) 定位；顶端 `2` 不等于 CK，不代表真实序数。收录六视图 [NER](notations/CTN/CTN.ne-rewritten.js)、[Python 前端](notations/CTN/ctn.py)、独立有限表检查器、双语定义与证明、[小序数定位](notations/CTN/small-ordinals.zh-CN.md)。ω^ω 只保存稀疏证书和生成器，不加入近 7000 万列的原始串；ε₀ 尚未定位。没有 CTN Lean 项目或新增 PDF，也不修改其他记号。

## SRPD：公共初段及 TBMS／Y 比较（整理至 2026-10-06）

[**SRPD**](notations/SRPD/definition.zh-CN.md) 现作为独立记号收录：每列只是非增父列表，首根隐含；提供 [NER 展开器](notations/SRPD/SRPD.ne-rewritten.js)、[Python 核心](notations/SRPD/srpd.py)、双语定义与[公共初段／良序转移说明](notations/SRPD/correspondence.zh-CN.md)。NER 保留父列表、计数序列及带还原检查的 BMS 式高度列表三种显示，原展开规则不变。

**SRPD 是 RPD、ARD、ARD2、IPD 的公共初段的独立呈现**。准确说，SRPD 起点 `[0]` 严格以下的序型，对应下列标准初段：

| 系统 | 对应端点（取严格以下） |
| --- | --- |
| RPD | `1,2` |
| ARD | `1,1,3` |
| ARD2 | `1,1,3` |
| IPD | `1,2` |
| 普通 e0MN（@test_alpha0） | `1,3`，即 M13 |

这是初段序型的对应，**不是整个 RPD 等于 SRPD**。原始投影的有限底部、隐含根与顶端基本列的一位偏移须按对应说明处理；不能无条件把所有原始字符串或展开指标视为相同。良序性通过 RPD 初段转移，仍沿用已有纸面弱 KP 上界；**此次没有新增 SRPD Lean 定理**，也未更改原七系统证明。

[**SRPD vs TBMS／Y 双语汇总**](research/srpd-tbms/README.zh-CN.md)现已补齐暂停时的正向成果。全体 TBMS 的纸面界为 `TBMS Limit≤SRPD(1,2,4,8,4,1,2,9,38,4,12,42,44)<SRPD(1,2,4,8,4,2)`；前一个界的反向未完成。另保存 TBMS 至 ω³ 行节点的等号、Y 的具体等值点，以及最高完整 Y 下界 `Y(1,3,4,2,5,8,10,4,9,14,16,6,9)≤lim(SRPD)`；**该 Y 下界仍依赖明列历史接口，未整链独立重审、未 Lean**。主候选末尾 `17,10` 仍开放。秩等号、持续模拟、规范保序映射和有限检查分别标明，不混为一谈。

要了解**完整证明过程与“怎么嵌入”**，请读[新增双语推导导读](research/srpd-tbms/continuation/PROOF-ROUTES.zh-CN.md)和[分类原稿目录](research/srpd-tbms/continuation/CATALOGUE.md)。续篇保存 290 篇原语言正向论证／辅助稿、7 份有限核验回执及3个历史 NER 浏览器；未将这些篇数算作已验证定理数。原[73项可复现档案](research/srpd-tbms/archive/README.zh-CN.md)保持不动。研究已暂停，本次不新增 Lean 定理或修改记号展开规则。

## FMP：有限映射的完整补点（2026-09-23）

新增 [**FMP（Finite Map Patterns，有限映射图样）**](notations/FMP/definition.zh-CN.md)：原始 Python 核心、独立 [NER 展开器](notations/FMP/FMP.ne-rewritten.js)、双语定义及 PDF、有界测试，以及[双语纸面良序证明](proofs/paper/fmp-well-ordering.zh-CN.md)。指标仍表示**复制 $n$ 遍**，然后整体删除控制自副本、完整补齐新增区；缺像的副本留空但保留命名点。保留五种显示，包括精确计数前缀与上三角邻接表。

证明稿在 **ZFC + I3** 下，通过有界证书、完整补点闭合和最小坏 cap 论证标准域良序。它是作者自审的纸面结果，**尚未第三方终审或 Lean 核验**。FMP 没有 Lean 项目或验证收据，不归入下述弱 KP 集合。本次不声称 FMP 与 DMP 完全等价，也不声称某个有限式恰好等于 BMS 极限；没有拿 DMP 的延迟补点或按新增列数编号的版本替换原 FMP。

配套 [BMS 下界证明](proofs/paper/bms-le-fmp-12242444.zh-CN.md)给出 **$\lim(\mathrm{BMS})\le\mathrm{FMP}(1,2,2,4,2,4,4,4)$**：整个 BMS 标准序保序嵌入该八列式以下。[中文 PDF](proofs/paper/bms-le-fmp-12242444.zh-CN.pdf) · [English Markdown](proofs/paper/bms-le-fmp-12242444.md) · [English PDF](proofs/paper/bms-le-fmp-12242444.pdf)。使用的就是原始按复制次数编号的规则；等号、严格大于及最小性均未证明。这是纸面比较，不是 Lean 证书。

## 比较归档与新增实现（2026-09-20）

新增[双语大小比较总览](research/order-comparisons/README.zh-CN.md)，引用归档证明稿：RPD／ARD／ARD2／wY 在普通 e0MN 中的整体上界、精确低段对应、wY→RWD、BMS 下界，以及**有额外假设的** BMS→IBLP `initial[0][1]`。这些是纸面比较，不新增 Lean 定理；目标良序前提和仍未证明的更强结论均单独标注。

- **ACD、CSD**：加入 NER、Python 和双语 Markdown 定义。整体良序性仍未决；本次检查的 CSD 记录没有找到实际标准无限展开链，但这不证明不存在。
- **ICP**：作为**已经发现标准无穷降链的非良序候选**保留 NER、Python 和双语规则，附反例稿及有界核对。它已证明的低段对应另行保留。
- [**普通 e0MN、strong e0MN**](external/README.zh-CN.md)：均由 **@test_alpha0 发明**，不是本项目发明。只收录选定的 NER 计数加速版，不新增文字数学定义或 Python 移植；署名和未确认的再分发许可状态单独说明。

本次不改变既有数学展开规则，不新增 Lean 项目，不收录 PPS4S。新定义只提供 Markdown，既有发布 PDF 保留。

新增 **SPD（Slot Profile Diagrams，潜边轮廓图）**：每条关系只有四个整数，头与参数从此前列递归读出，输入中没有独立树字段。随附双语定义、纸面良序论证稿、Python／NER 实现及有界回归测试。**SPD 尚无 Lean 证明。** 它与 ARD、ARD2、wY、整个 IPD 的序型大小关系仍未知；局部轮廓的构造能力不等于这些跨记号比较已经成立。

## ARD2 新版（2026-09-17）

默认 **ARD2 已换成简化轮廓版**：每个父列只留最大 `(行锚, 根)`，再删除被支配项；整包低行生成由单个前驱替代。两种 SELF 仍保留，根借位上界仍为接缝自身。标准序型、逐指标基本列和计数均与旧版相同；[完整等价证明](proofs/paper/ard2-well-ordering.zh-CN.md)为纸面结果，新规则自身良序有[独立 Lean 项目](lean/ARD2/README.zh-CN.md)。

原版 NER、Python、双语定义、证明及 Lean 均保存为 [ARD2-legacy](notations/ARD2-legacy/definition.zh-CN.md)。NER 两版 ID 不同，可同时导入，默认版仍名 **ARD2**，保留五种显示和原预算。`ARD ≤ ARD2(1,3)` 通过目标同构保持。

## CWY 系列（2026-09-17）

新增 **CWY、CWY2、Ω-CWY**，各有独立 NER 文件和中英文 Markdown／PDF 规则。

- **CWY：**NER 文件是原 wY 加根部拉长的紧凑列表视图，不是独立 CWY 展开内核。随附 Python 核心与带界封装实现数学上的根部拉长版；已有纸面论证给出内部界 B，其下是与 wY 同构的初始段。纯种子的编号与 NER 适配器不同，定义文档已明确区分。
- **CWY2：**当前无特殊列的直接列内核。[完整等价论文](proofs/paper/cwy2-equivalence.zh-CN.md)（[PDF](proofs/paper/cwy2-equivalence.zh-CN.pdf)）在引用所给 wY 稿有限引理的前提下，给出基本列逐项交换及对应标准域的序同构；良序性由该稿在弱 KP 框架内转移。这是纸面结果，**没有 Lean 证书**。
- **Ω-CWY：**极限列标采用 D[b+1]、顶端按嵌套层数展开的自索引候选，保留原式／计数序列／山脉图三视图。整体良序、共尾性及与 wY 的大小关系仍**未证明**；本次只收录已有有限结构论证与康托片段说明。

三者均未新增 Lean 项目，不扩充原七系统联合定理。私人 wY 来源稿不转载。前两个 CWY 系列 JS 包含源自上游 NER 的代码；公开再分发前请阅读[来源与许可提醒](SOURCES.zh-CN.md)。

## ARD 新版（2026-09-16）

默认 **ARD 已换成简化轮廓规则**：仍用三元组列列表，但删除被支配的记录，以单个前驱替代整包低行生成。标准序型、基本列指标和计数序列与旧版相同；[旧版 ARD-legacy](notations/ARD-legacy/definition.zh-CN.md) 的 NER、Python、定义、纸面证明和 Lean 均保留。

已有纸面比较结论

$$
\boxed{\mathrm{ARD}(1,2)\ge\mathrm{RPD}\ge 1Y.}
$$

其中 `ARD(1,2)` 是两列式 `[][(0,0,0)]`，不是整个 ARD 极限。[固定两列式下的嵌入证明](proofs/paper/rpd-le-ard-a2.zh-CN.md) 给出完整 RPD 有限标准域到其严格下方的序嵌入，故还得到整个 ARD 严格大于 RPD。**这些比较及新旧标准域同构目前是纸面证明；新版 ARD 自身良序已有独立 Lean 定理。** 1Y 指本仓库固定上游定义，不新增对任意原始 JS 输入的等价性声明。

另有[ARD 嵌入 ARD2 固定式 (1,3) 以下的证明](proofs/paper/ard-le-ard2-13.zh-CN.md)（[PDF](proofs/paper/ard-le-ard2-13.zh-CN.pdf)）。这里 `ARD2(1,3)` 是 `[][(0,0,1)]=A₂[1][1]`。对有限标准域，得到

$$\alpha_{1Y}\le\alpha_{\mathrm{RPD}}<\alpha_{\mathrm{ARD}}
\le|\mathrm{ARD2}(1,3)|<\alpha_{\mathrm{ARD2}}.$$

这项也是**尚未 Lean 形式化的纸面比较**，不声称像为初始段、计数保持、与基本列逐指标交换，或等于该固定式。另见[跨记号对照表与纸面推导](research/ordinal-comparisons-20261226/README.zh-CN.md)，其中无提取弱岩浆版满足 lim(ARD) < lim(ARD2) < lim(ω-Y)。

## 定义与展开器

定义提供中英文。RPD 等十三个既有版本保留 **52 份 Markdown／PDF 定义文件**（含 FMP）。ACD、CSD、ICP、SRPD、CTN、DQDN、CDMN、StepMS、WBM 另有十八份 Markdown 定义，没有对应 PDF。WBM-C 另有两份 Markdown 定义和一份中文 PDF。Markdown 默认英文，标题链接到中文版。

| 记号 | 英文定义 | 中文定义 | NER 展开器 | Python 展开器 |
| --- | --- | --- | --- | --- |
| WBM-C | [Markdown](notations/WBM-C/definition.md) | [Markdown](notations/WBM-C/definition.zh-CN.md) · [PDF](notations/WBM-C/definition.zh-CN.pdf) | [JavaScript](notations/WBM-C/WBM-C.ne-rewritten.js) | [wbm_c.py](notations/WBM-C/wbm_c.py) |
| WBM | [Markdown](notations/WBM/definition.md) | [Markdown](notations/WBM/definition.zh-CN.md) | [JavaScript](notations/WBM/WBM.ne-rewritten.js) | [wbm.py](notations/WBM/wbm.py) |
| StepMS | [Markdown](notations/StepMS/definition.md) | [Markdown](notations/StepMS/definition.zh-CN.md) | [JavaScript](notations/StepMS/StepMS.ne-rewritten.js) | [open_stepms.py](notations/StepMS/open_stepms.py) |
| CDMN — 良序未决 | [Markdown](notations/CDMN/definition.md) | [Markdown](notations/CDMN/definition.zh-CN.md) | [JavaScript](notations/CDMN/CDMN.ne-rewritten.js) | [cdmn.py](notations/CDMN/cdmn.py) |
| SRPD — 公共初段 | [Markdown](notations/SRPD/definition.md) | [Markdown](notations/SRPD/definition.zh-CN.md) | [JavaScript](notations/SRPD/SRPD.ne-rewritten.js) | [srpd.py](notations/SRPD/srpd.py) |
| RPD | [Markdown](notations/RPD/definition.md) · [PDF](notations/RPD/definition.pdf) | [Markdown](notations/RPD/definition.zh-CN.md) · [PDF](notations/RPD/definition.zh-CN.pdf) | [JavaScript](notations/RPD/RPD-mountain.ne-rewritten.js) | [rpd.py](notations/RPD/rpd.py) |
| LRD | [Markdown](notations/LRD/definition.md) · [PDF](notations/LRD/definition.pdf) | [Markdown](notations/LRD/definition.zh-CN.md) · [PDF](notations/LRD/definition.zh-CN.pdf) | [JavaScript](notations/LRD/LRD.ne-rewritten.js) | [lrd.py](notations/LRD/lrd.py) |
| Ω-LRD3 | [Markdown](notations/Omega-LRD3/definition.md) · [PDF](notations/Omega-LRD3/definition.pdf) | [Markdown](notations/Omega-LRD3/definition.zh-CN.md) · [PDF](notations/Omega-LRD3/definition.zh-CN.pdf) | [JavaScript](notations/Omega-LRD3/Omega-LRD3.ne-rewritten.js) | [omega_lrd3.py](notations/Omega-LRD3/omega_lrd3.py) |
| ARD | [Markdown](notations/ARD/definition.md) · [PDF](notations/ARD/definition.pdf) | [Markdown](notations/ARD/definition.zh-CN.md) · [PDF](notations/ARD/definition.zh-CN.pdf) | [JavaScript](notations/ARD/ARD.ne-rewritten.js) | [ard.py](notations/ARD/ard.py) |
| ARD-legacy | [Markdown](notations/ARD-legacy/definition.md) · [PDF](notations/ARD-legacy/definition.pdf) | [Markdown](notations/ARD-legacy/definition.zh-CN.md) · [PDF](notations/ARD-legacy/definition.zh-CN.pdf) | [JavaScript](notations/ARD-legacy/ARD-arcs.ne-rewritten.js) | [ard.py](notations/ARD-legacy/ard.py) |
| IPD | [Markdown](notations/IPD/definition.md) · [PDF](notations/IPD/definition.pdf) | [Markdown](notations/IPD/definition.zh-CN.md) · [PDF](notations/IPD/definition.zh-CN.pdf) | [JavaScript](notations/IPD/IPD.ne-rewritten.js) | [ipd.py](notations/IPD/ipd.py) |
| ARD2 | [Markdown](notations/ARD2/definition.md) · [PDF](notations/ARD2/definition.pdf) | [Markdown](notations/ARD2/definition.zh-CN.md) · [PDF](notations/ARD2/definition.zh-CN.pdf) | [JavaScript](notations/ARD2/ARD2.ne-rewritten.js) | [ard2.py](notations/ARD2/ard2.py) |
| ARD2-legacy | [Markdown](notations/ARD2-legacy/definition.md) · [PDF](notations/ARD2-legacy/definition.pdf) | [Markdown](notations/ARD2-legacy/definition.zh-CN.md) · [PDF](notations/ARD2-legacy/definition.zh-CN.pdf) | [JavaScript](notations/ARD2-legacy/ARD2-legacy.ne-rewritten.js) | [ard2.py](notations/ARD2-legacy/ard2.py) |
| SPD | [Markdown](notations/SPD/definition.md) · [PDF](notations/SPD/definition.pdf) | [Markdown](notations/SPD/definition.zh-CN.md) · [PDF](notations/SPD/definition.zh-CN.pdf) | [JavaScript](notations/SPD/SPD.ne-rewritten.js) | [spd.py](notations/SPD/spd.py) |
| FMP | [Markdown](notations/FMP/definition.md) · [PDF](notations/FMP/definition.pdf) | [Markdown](notations/FMP/definition.zh-CN.md) · [PDF](notations/FMP/definition.zh-CN.pdf) | [JavaScript](notations/FMP/FMP.ne-rewritten.js) | [核心](notations/FMP/fmp.py) · [计数及解析](notations/FMP/fmp_tools.py) |
| CWY | [Markdown](notations/CWY/definition.md) · [PDF](notations/CWY/definition.pdf) | [Markdown](notations/CWY/definition.zh-CN.md) · [PDF](notations/CWY/definition.zh-CN.pdf) | [wY 适配器及 CWY 视图](notations/CWY/wY-CWY.ne-rewritten.js) | [核心](notations/CWY/compact_wy.py) · [带界版](notations/CWY/compact_wy_bound.py) |
| CWY2 | [Markdown](notations/CWY2/definition.md) · [PDF](notations/CWY2/definition.pdf) | [Markdown](notations/CWY2/definition.zh-CN.md) · [PDF](notations/CWY2/definition.zh-CN.pdf) | [JavaScript](notations/CWY2/CWY2.ne-rewritten.js) | 无 Python；[可读 JS 核心](notations/CWY2/cwy_direct.mjs) |
| Ω-CWY | [Markdown](notations/Omega-CWY/definition.md) · [PDF](notations/Omega-CWY/definition.pdf) | [Markdown](notations/Omega-CWY/definition.zh-CN.md) · [PDF](notations/Omega-CWY/definition.zh-CN.pdf) | [JavaScript](notations/Omega-CWY/Omega-CWY.ne-rewritten.js) | 无 Python；[可读 JS 核心](notations/Omega-CWY/core.mjs) |
| ACD — 良序未决 | [Markdown](notations/ACD/definition.md) | [Markdown](notations/ACD/definition.zh-CN.md) | [JavaScript](notations/ACD/ACD.ne-rewritten.js) | [acd.py](notations/ACD/acd.py) |
| CSD — 良序未决 | [Markdown](notations/CSD/definition.md) | [Markdown](notations/CSD/definition.zh-CN.md) | [JavaScript](notations/CSD/CSD.ne-rewritten.js) | [csd.py](notations/CSD/csd.py) · [局部计数](notations/CSD/local_clock.py) |
| ICP — 已知非良序 | [Markdown](notations/ICP/definition.md) | [Markdown](notations/ICP/definition.zh-CN.md) | [JavaScript](notations/ICP/ICP.ne-rewritten.js) | [icp.py](notations/ICP/icp.py) |
| CTN — CK 伪序 | [Markdown](notations/CTN/definition.md) | [Markdown](notations/CTN/definition.zh-CN.md) | [JavaScript](notations/CTN/CTN.ne-rewritten.js) | [ctn.py](notations/CTN/ctn.py) · [表检查器](notations/CTN/ctn_table.py) |
| DQDN — 纸面良序 | [Markdown](notations/DQDN/definition.md) | [Markdown](notations/DQDN/definition.zh-CN.md) | [JavaScript](notations/DQDN/DQDN.ne-rewritten.js) | [公共入口](notations/DQDN/standard.py) · [类型生成器](notations/DQDN/typed_builder.py) |

网页版：把所选 JavaScript 文件的完整内容载入 [ne-rewritten](https://smilelee-lyx.github.io/ne-rewritten/) 的自定义记号功能。每份文件均独立注册，无需构建；保留已有显示方式及资源保护。脚本也保留原来的中文帮助文字，其中可能有历史证明进度说明；当前证明范围以本包论文及验收记录为准。

另有可选的 [RPD 附 Y 山脉下界版](notations/RPD/y-lower-bound/README.zh-CN.md)，在主式后显示 `≥ Y【山脉】`。独立子目录内放有单文件 JS、具体算法说明和纸面比较文稿；原 RPD 展开器不变，新增比较尚未端到端 Lean 形式化。

RPD、ARD、ARD2 在“等价表示”菜单另有“邻接表（文字）”和“邻接表（图）”。文字每列一对 `[]`，分号分层、逗号定位父列，保留内部空位。HTML 或原生图表弹窗中，每个有关系的层是一张紧凑上三角表：完整淡色对角格同时充当行列标，其他格填最大根；全部表格上方单独显示一次精确计数序列。超限明确提示，不代填近似计数，也不画局部表格。

Python 文件只依赖标准库，实现数学展开核心，不包含 NER 界面和显示缓存。命令行示例见相应定义文档。大展开仍可能很昂贵；数学上有定义不意味着计算便宜。

SPD 提供列表与精确计数序列两种显示。NER 支持输入 `S2`、`Top[2][1]`、完整关系列表，以及 `C(1,3,16)` 等标准计数词。独立的 [Python 计数解码器](notations/SPD/spd_count_decode.py) 恢复唯一标准式，并区分非法输入与资源耗尽。结构合法的手写列表不会自动被认定为标准式。

## 良序证明与证明状态

原合写论文覆盖 Y、RPD、LRD、Ω-LRD3，旧版 ARD-legacy 全文证明给出动态行引用的延拓，新版 ARD 论文证明轮廓简化及直接语义下降。IPD 独立论文给出迭代树轮廓的证明，并把直接 KP 树秩引理收入附录 A。ARD2-legacy 论文给出双 SELF 延拓及其实际接缝搬运；新版 ARD2 论文证明精确轮廓同构和直接语义下降。这些良序证明均在以下弱集合论内论证：

$$
KP_\omega+\text{存在不可数序数}.
$$

这里 KP 保留完整集合归纳。论文不增加幂集、完全分离/收集、选择、反射或大基数公理。

- **纸面证明：**[英文 Markdown](proofs/paper/well-ordering.md) · [英文 PDF](proofs/paper/well-ordering.pdf) · [中文 Markdown](proofs/paper/well-ordering.zh-CN.md) · [中文 PDF](proofs/paper/well-ordering.zh-CN.pdf)。
- **ARD 纸面证明：**[英文 Markdown](proofs/paper/ard-well-ordering.md) · [英文 PDF](proofs/paper/ard-well-ordering.pdf) · [中文 Markdown](proofs/paper/ard-well-ordering.zh-CN.md) · [中文 PDF](proofs/paper/ard-well-ordering.zh-CN.pdf)。
- **ARD-legacy 旧版证明：**[中](proofs/paper/ard-legacy-well-ordering.zh-CN.md) · [英](proofs/paper/ard-legacy-well-ordering.md)。
- **ARD(1,2)≥RPD 比较：**[中文](proofs/paper/rpd-le-ard-a2.zh-CN.md) · [英文](proofs/paper/rpd-le-ard-a2.md)。
- **ARD2(1,3)≥ARD 比较：**[中文 Markdown](proofs/paper/ard-le-ard2-13.zh-CN.md) · [中文 PDF](proofs/paper/ard-le-ard2-13.zh-CN.pdf) · [英文 Markdown](proofs/paper/ard-le-ard2-13.md) · [英文 PDF](proofs/paper/ard-le-ard2-13.pdf)。
- **IPD 纸面证明：**[英文 Markdown](proofs/paper/ipd-well-ordering.md) · [英文 PDF](proofs/paper/ipd-well-ordering.pdf) · [中文 Markdown](proofs/paper/ipd-well-ordering.zh-CN.md) · [中文 PDF](proofs/paper/ipd-well-ordering.zh-CN.pdf)。
- **ARD2 纸面证明：**[英文 Markdown](proofs/paper/ard2-well-ordering.md) · [英文 PDF](proofs/paper/ard2-well-ordering.pdf) · [中文 Markdown](proofs/paper/ard2-well-ordering.zh-CN.md) · [中文 PDF](proofs/paper/ard2-well-ordering.zh-CN.pdf)。
- **ARD2-legacy 纸面证明：**[英文 Markdown](proofs/paper/ard2-legacy-well-ordering.md) · [英文 PDF](proofs/paper/ard2-legacy-well-ordering.pdf) · [中文 Markdown](proofs/paper/ard2-legacy-well-ordering.zh-CN.md) · [中文 PDF](proofs/paper/ard2-legacy-well-ordering.zh-CN.pdf)。
- **SPD 纸面论证稿（尚未 Lean 形式化）：**[英文 Markdown](proofs/paper/spd-well-ordering.md) · [英文 PDF](proofs/paper/spd-well-ordering.pdf) · [中文 Markdown](proofs/paper/spd-well-ordering.zh-CN.md) · [中文 PDF](proofs/paper/spd-well-ordering.zh-CN.pdf)。
- **CWY2／wY 等价（纸面）：**[英文 Markdown](proofs/paper/cwy2-equivalence.md) · [英文 PDF](proofs/paper/cwy2-equivalence.pdf) · [中文 Markdown](proofs/paper/cwy2-equivalence.zh-CN.md) · [中文 PDF](proofs/paper/cwy2-equivalence.zh-CN.pdf)。CWY 的表示及带界良序论证收入其定义；Ω-CWY 暂无整体良序证明。
- **IPD 定义对应审计：**[英文](proofs/paper/ipd-fidelity.md) · [中文](proofs/paper/ipd-fidelity.zh-CN.md)。
- **FMP 纸面证明（ZFC + I3，未 Lean）：**[English Markdown](proofs/paper/fmp-well-ordering.md) · [English PDF](proofs/paper/fmp-well-ordering.pdf) · [中文 Markdown](proofs/paper/fmp-well-ordering.zh-CN.md) · [中文 PDF](proofs/paper/fmp-well-ordering.zh-CN.pdf)。这是另一个更强的充分公理上界，不是上面的弱 KP 上界。
- **CDMN 有限性质（整体良序未决）：**[中文](proofs/paper/cdmn-properties.zh-CN.md) · [English](proofs/paper/cdmn-properties.md)。不加入下列 Lean 集合。
- **Lean：**[英文构建说明与定理索引](lean/README.md) · [中文说明](lean/README.zh-CN.md)。
- **WBM-C** · [Lean 与公理报告](lean/WBM-C/README.zh-CN.md) · [标准形定理与序型](proofs/paper/wbm-c/order.zh-CN.md)。独立构建，复用原 WBM 基础模块。
- **WBM** · [独立 Lean 证明](lean/WBM/README.zh-CN.md) · [良序证明与序型的上界](proofs/paper/wbm/upper.zh-CN.md) · [序型的下界](proofs/paper/wbm/lower.zh-CN.md)。这个项目独立构建，不计入以下七个项目的联合审计。
- **原七个独立 Lean 项目：**[Y](lean/Y/README.zh-CN.md) · [RPD](lean/RPD/README.zh-CN.md) · [LRD](lean/LRD/README.zh-CN.md) · [Ω-LRD3](lean/Omega-LRD3/README.zh-CN.md) · [ARD](lean/ARD/README.zh-CN.md) · [IPD](lean/IPD/README.zh-CN.md) · [ARD2](lean/ARD2/README.zh-CN.md)。
- **可选联合入口：**[ARD2RevisionFinalAudit.lean](lean/src/ARD2RevisionFinalAudit.lean)。

每个记号各有独立构建配置、输出和验证收据，只编译声明的依赖与[共享基础](lean/shared/README.zh-CN.md)；新版 ARD 和 ARD2 分别显式复用各自 legacy 语义后端，只有 Y 另需 BMS。新增记号不修改旧项目，也不强制重建旧证明。

这里“每个记号”指 Lean 索引中的原七个系统。SPD 此次只增加实现和纸面文稿，没有 `lean/SPD` 项目、验证收据，也没有扩充七系统联合定理。其文稿在同一弱集合论内展开有限需求／新父子句路线，并区分合法 raw 图的展开关系良基与指定标准域的列序良序。

Lean 工程形式化通常数学意义的良序定理，**不是在 Lean 中编码上述弱对象理论的推导**。论文的公理账本与 Lean 内核检查是两项不同成果。

Y 指固定上游提交 `1689b21131b488ec2ba2515bd630360371a2389d` 的继承祖先定义。这里不声称已完成该定义与原 Naruyoko JavaScript 在全部合法输入上的等价证明，Lean 认证部分不包含跨记号序型比较、最优公理强度或证明论序数比较；上面的比较链由纸面证明给出；另设研究目录保存未纳入正式定理的比较论证与候选。

## 序型比较研究（非正式定理）

[研究目录](research/README.md)专门保存推导与比较草稿，与形式化证明分开放置。先读 [2026-09-20 双语比较总览](research/order-comparisons/README.zh-CN.md)。较早的 [IPD 比较总览](research/ordinal-comparisons-20260914/README.zh-CN.md)保存 Y≤RPD 的纸面比较、RPD/Y/wY/ARD/TPD 的 IPD 上界候选，以及 ARD2 与 IPD 的后续研究。总结区分纸面论证、局部引理、有限核验和未证候选；归档不等于完成跨记号的 Lean 认证。

其他研究档案保留各自指定的原稿与候选数据；SRPD／TBMS 的原可运行档案与新增 TBMS／Y 正向文稿分层保存，来源清单标明删节及未打包的研究引用，不导入失败路线日志。私人来源 PDF 与无关研究缓存不归档。历史测试记录与正式仓库当前证明进度应分别阅读。

## 给 AI 阅读的文档

[AI 阅读文档目录](ai-docs/README.zh-CN.md) 收集双语入门指南、设计要求与交接文档。首篇为**设计基本列型序数记号的美观性**（[中文](ai-docs/fundamental-sequence-aesthetics.zh-CN.md) · [English](ai-docs/fundamental-sequence-aesthetics.md)），介绍列式语法、前缀保持的展开、精确计数序列比较、简洁的内部结构及实质强度提升。这些指南提供要求和解释，不构成新增的 Lean 证书或无条件的序型比较结论。

## 验证与重新生成 PDF

在本目录运行有界展开器测试：

```sh
python tests/test_python.py
python -B tests/dqdn.py
python -B tests/cdmn.py
python -B tests/wbm-c/check.py
python -B tests/wbm-c/fixtures.py | node --max-old-space-size=256 tests/wbm-c/check.cjs
python -B lean/WBM-C/check.py --verify-only
python -B tests/wbm/check.py
python -B tests/wbm/fixtures.py | node --max-old-space-size=256 tests/wbm/check.cjs
python -B lean/WBM/check.py --verify-only
python -B tests/stepms.py
node --max-old-space-size=192 tests/stepms_srd.cjs
node --max-old-space-size=256 tests/blbms.cjs
python tests/test_ard.py
python tests/test_ard_legacy.py
node --max-old-space-size=512 tests/ard_skyline.cjs
python -B tests/rpd_ard_comparison.py
python -B tests/ard_ard2_comparison.py
python -B tests/ard_ard2_forest.py
python tests/test_ipd.py
python tests/test_ard2.py
python -B tests/test_ard2_legacy.py
python -B tests/test_spd.py
python -B tests/test_fmp.py
python -B tests/fmp_bms_comparison.py
node --max-old-space-size=512 tests/fmp_ner.cjs
python -B tests/fmp_fixtures.py | node --max-old-space-size=512 tests/fmp_cross_language.cjs
python -B tests/test_lean_verifier.py
node --max-old-space-size=256 tests/ard2_ner.cjs
node --max-old-space-size=256 tests/ard2_display.cjs
node --max-old-space-size=256 tests/ipd_display.cjs
node --max-old-space-size=256 tests/adjacency_views.cjs
python -B tests/test_cwy.py
node --max-old-space-size=256 tests/cwy_family.mjs
python -B tests/imported_notations.py --fixtures | node --max-old-space-size=256 tests/imported_notations.cjs
python -B notations/ICP/check_infinite_chain.py
```

固定依赖和串行、有资源上限的 Lean 构建方法见 [Lean 说明](lean/README.zh-CN.md)。Lean 编译不需要生成 PDF，也不需要 Node.js。

如果受限宿主不允许 Node 启动 Python，可用两个受限进程执行同一交叉测试：`python -B tests/test_cwy.py --fixtures | node --max-old-space-size=256 tests/cwy_family.mjs --fixtures-stdin`。这不会跳过 Python 对照。

重建双语成对的记号文档和两份 BLBMS 论文的 PDF 需要 Pandoc、Node.js、文档工具依赖及适当的本机字体。单独排版的 [WBM-C 中文定义 PDF](notations/WBM-C/definition.zh-CN.pdf) 使用 ReportLab 和 STIX 数学字体，同目录附 [Markdown 源稿](notations/WBM-C/definition.zh-CN.md)。

```sh
python -m pip install -r tools/requirements.txt
npm --prefix tools install
python tools/render_pdfs.py
python tools/qa_pdfs.py
```

生成器使用 ReportLab 和 MathJax 公式渲染，不会静默丢弃不支持的 Markdown 内容。Windows 下默认读取 `C:/Windows/Fonts`；可用 `--font-dir` 或 `ORDINAL_PDF_FONTS` 指定其他字体目录。本包不再分发字体。QA 命令另需 Poppler 的 `pdftoppm`，页面图在 Git 忽略的 `tmp/pdf-qa/` 下；重建成功不能代替目视检查。

本次检查结果见 [验收记录](VALIDATION.zh-CN.md)，发布前请阅读 [来源与许可证说明](SOURCES.zh-CN.md)。

`python tools/check_release.py` 检查发布清单、本地链接及已有 Lean 收据。发布文档要求双语；原有 21 份单语归档及本次逐文件列名的比较证明稿按要求保留原语言，仍检查标题、公式、链接及私人路径。新文件不会因所在目录而自动豁免。

## 目录结构

```text
README.md / README.zh-CN.md       总入口
notations/
  WBM-C/                         双语定义、中文 PDF、五视图 NER、Python
  WBM/                           双语定义、规整性、四视图 NER、Python
  StepMS/                        双语定义、三视图 NER、Python
  DQDN/                          有类型查询列、双语规则、四视图 NER、Python
  RPD/                           双语定义、PDF、JS、Python
  LRD/                           双语定义、PDF、JS、Python
  Omega-LRD3/                     双语定义、PDF、JS、Python
  ARD/                           双语定义、PDF、弧线图 JS、Python
  IPD/                           双语定义、PDF、树形图 JS、Python
  ARD2/                          双语定义、PDF、五视图 JS、Python
  ARD2-legacy/                   完整保留的旧版定义、程序和文稿
  SPD/                           双语定义、PDF、列表／计数 JS、Python、计数解码器
  CWY/                           双语规则及已有论证、PDF、wY 视图 JS、Python 核心和带界版
  CWY2/                          双语规则、PDF、独立 JS 和可读直接核心
  Omega-CWY/                     双语候选规则、PDF、三视图 JS 和可读源码
  ACD/, CSD/, ICP/               双语 Markdown、JS／Python；未决或失败候选
external/                       @test_alpha0 的 e0MN 系列与 @142857cs 的 BLBMS v2 展开器
proofs/paper/                     原有证明、SPD 文稿、CWY2 等价与对应审计
  wbm-c/                        康托尔标准形与种子序型
  wbm/                          WBM 矩阵证明、有限阶算术上下界
research/                       双语比较总览、证明归档及较早研究文稿
ai-docs/                        给 AI 阅读的双语指南与交接文档
lean/                           源码依赖集合、固定版本与有界构建工具
  WBM-C/                        WBM-C 良序、标准单段与加法
  WBM/                          独立的 WBM 良序与计数比较证明
tests/                          有界展开器与构建验证器回归测试
tools/                          可复现 PDF 生成及 QA
```

## 发布前事项

本项目自己的公开许可证**尚未指定**。收录的第三方材料保留其明确的许可证，但不能据此自动为新代码或论文指定许可证。由于固定的 BMS 源码树中未找到许可证，该依赖在构建时外部获取，详见 [说明](SOURCES.zh-CN.md)。本包不收录私人来源稿或机器专用的研究缓存。

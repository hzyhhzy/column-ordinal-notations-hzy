# 资料范围与版本约定 · [English](sources.md)

[总览](README.zh-CN.md) · [路线](history.zh-CN.md) · [文件索引](browse.zh-CN.md)

只整理标为 **GPT-6.3 Astra** 的会话中与本轮 $Z_\omega$ 设计有关的工作。下列时间按上海时间，重名会话用起始时间区分。主干从 2026 年 12 月 12 日的映射列工作起，截到 12 月 15 日整理时。多个会话共用过文件，同一个版本只按内容归档一次。会话标签用于限定取材范围，不能逐行判定作者。

| 会话 | 收录内容 |
|---|---|
| `Z3 notation`、`Z3 notation (2)` | 只摘入 12 月 12 日与本轮直接相接的 [MCS](01-matrices/MCS/README.zh-CN.md) 及变体。更早的三阶记号沿革略去 |
| `Zw notation`，12 月 12 日 16:24 | [MCSω](01-matrices/MCS-omega/README.zh-CN.md)、[WCSω](01-matrices/WCS-omega/definition.zh-CN.md)、WBM 与 WBM-C 的定位，以及 [GWC 分支](02-gwc/GWC/README.zh-CN.md)与 Φ |
| `Zw notation (2)`，12 月 13 日 09:02 | 沿用上述工作。重点保留[第五项仍过低](01-matrices/locations/fifth-square.zh-CN.md)的质疑、步幅诊断和调整思路，未把会话中的双计数设想列为独立定稿 |
| `Zw notation simple`，12 月 14 日 01:28 | [ZW](03-compact/ZW-simple/README.zh-CN.md)、s、h、r 的压缩，第四个种子的赋值、切换阈值、[r 的良序源码](03-compact/ZW-h/regular/lean/README.zh-CN.md) |
| `构造超级LT`，12 月 14 日 02:33 | 只取与本题直接相接的[自由返回表、调用树、定标与增长](07-related/free-return/README.zh-CN.md) |
| `接手 Zw notation 任务`，12 月 14 日 05:54 | [ΦR](02-gwc/GWC-Phi-Return/README.zh-CN.md)、r 的具体计数、Δ、V、Ψ、Θ、Γ、[整齐性判据](criteria.md)、[Fold-BM](06-fold/Fold-BM/README.md) 至 [P4](06-fold/Fold-P4/README.zh-CN.md)及最后的重复问题 |
| `Zw notation`，12 月 14 日 16:59 | 共享的 Ψ、Θ 工作，后续的 [Π-BMS I](05-pibms/PiBMS/README.zh-CN.md) 至 [VII](05-pibms/PiBMS7/short.zh-CN.md)、[Π-U 初版](05-pibms/PiU/short.zh-CN.md)、[II 和 III](05-pibms/PiU3/README.zh-CN.md)及中间试稿，补录至 12 月 15 日 01:30 |
| `Zw-BB`，12 月 14 日 20:36 | [同一棵树的各高度取并、基本列和 FGH](07-related/bb-zw/FGH.zh-CN.md)，以及相关的上下界文稿 |

## 取舍与校订

- 只留 UTF-8 文本。包括 Markdown、短计数样本、Python、JavaScript、Lean 源文件及其版本声明。未放对话导出、图像、离线网页、PDF、压缩包、机器文件、测试数据包、缓存和构建产物。
- 未把旧模型会话的研究搬进来。+1ΔBMS 与 PPS 仅作本轮讨论中的对照。旧记号或旧定理在本轮手稿里作为引文出现时，保留必要的出处。正式发布的 [WBM](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/wbm/README.zh-CN.md) 与 [WBM-C](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/wbm-c/README.zh-CN.md) 可在同仓库查阅。
- 尽量保留原稿的数学内容、版本称呼和例子。调整了文件布局、交叉链接和若干脚本的默认引用路径。完全相同的草稿或参考副本可由索引指向同一份。代码旁边的依赖文件按版本保留，便于在各自目录内阅读。
- 手稿提到的历史网页、截图或运行输出不随档案分发。部分对照代码另需外部 NER、原版记号、KaTeX 或 Lean 环境。原稿未附的章节会作标记，不用别版的同名稿填补。本次补录重放了 Π-U II、III 自带的 Python 与 NER 对照检查。其余研究数据沿用原会话记录。
- [P4 导读](06-fold/Fold-P4/README.zh-CN.md)、[固定后续检查说明](06-fold/Fold-P4/stability.zh-CN.md)与[长重复](06-fold/Fold-P4/repetition.zh-CN.md)按本次会话记录、当时的核查结果和对应源码补写。对撤回的估计只留纠错说明。

- [原稿清单](manuscripts.txt)逐项列出收录的中文手稿和按 LF 换行计算的 SHA-256。导读、索引与原稿分开登记。

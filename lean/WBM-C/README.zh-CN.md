# WBM-C 的 Lean 证明 · [English](README.md)

[定义](../../notations/WBM-C/definition.zh-CN.md) · [纸面证明](../../proofs/paper/wbm-c/order.zh-CN.md) · [研究导读](../../research/wbm-c/README.zh-CN.md) · [Main.lean](Main.lean) · [核验记录](audit.json)

WBM-C 有独立的构建入口。它通过 `Lexical` 导入 [WBM](../WBM/README.zh-CN.md) 的基础模块，原模块无需修改。新增声明在 `WBMC` 命名空间中。使用 Lean 4.33.1 标准库和 Python，从仓库根目录运行。

```console
python -B lean/WBM-C/check.py
python -B lean/WBM-C/check.py --verify-only
```

第一条从空临时目录开始，单线程顺序编译，随后比对源码和 `#print axioms` 结果。可用 `--lean PATH` 指定编译器。第二条只核对源码哈希和已有报告。维护时如需重建记录，可在修改后运行完整构建并加 `--write-receipt`。38 个模块包括本地 10 个、共享 28 个。27 项报告的依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。

## 如何读定理

一段是倒序存储的 WBM 列表，空根隐含在内。多段再逆序排成栈。因此 `.data []` 是零，`.data [[]]` 是 1，`.top` 是外顶端。每段开头的空根贡献一个数字 1。栈顶是从左到右读时的最后一个加数。`Edge b a` 表示从 `a` 到 `b` 真正下降一步，零没有这种出边。`Standard` 包括外顶端。`Lt` 是标准式上的严格可达序。

| 源码 | 关键内容 |
| --- | --- |
| [Summands](Summands.lean) | `Ready` 和 `ready_internal` 保证段内首个非空列、颜色和非空父表的不变量。 |
| [CantorRule](CantorRule.lean) | `FS` 定义展开。`whole_cut` 连控制字段一起复制去尾段。`inner_cut` 使用原版写列规则。`each_piece` 和 `exact_top` 证明可及性。 |
| [CantorOrder](CantorOrder.lean) | `index_mono` 给出完整列数据的前缀关系，`generated` 刻画生成域，`strict_well_order` 给出良基、传递与三歧性。 |
| [CantorCounts](CantorCounts.lean) | `first_digit`、`compare_digits`、`display_injective` 和 `digit_wellFounded` 证明按计数比较的正确性。 |
| [CantorNormal](CantorNormal.lean) | `many` 实现任意正整数份的较小单段。`normal_iff` 证明普通标准式恰为标准单段从左至右不增的串。 |
| [CantorSum](CantorSum.lean) | `sum_standard` 证明规范加法保持标准。`summand_in_wbm` 证明每个段单独读作原版列串也标准。 |
| [CantorLex](CantorLex.lean) | `cantor_lex` 证明按阅读顺序排列的段串上，严格可达等价于 `List.Lex Lower`。 |
| [AtomOrder](AtomOrder.lean) | `atom_embedding` 证明任意两个标准单段之间的比较等价于其列数据在原版确定规则下的比较。 |
| [CantorAdd](CantorAdd.lean) | 零是双侧单位元。`add_associative` 证明结合律，只需中间的操作数满足标准形条件。 |

[纸面证明](../../proofs/paper/wbm-c/order.zh-CN.md)将有序列表解释为康托尔标准形，并给出证明论序数的等号。[增长率比较](../../research/wbm-c/README.zh-CN.md)也是纸面推导。Python 与 NER 是单独实现，另有[有限对照测试](../../tests/wbm-c/check.py)。

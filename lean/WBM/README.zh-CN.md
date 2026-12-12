# WBM 的 Lean 证明 · [English](README.md)

[纸面定义](../../notations/WBM/definition.zh-CN.md) · [纸面证明](../../proofs/paper/wbm/upper.zh-CN.md) · [研究总览](../../research/wbm/README.zh-CN.md) · [审计入口](Main.lean)

这是一个独立的 Lean 4.33.1 项目，只用标准库。主定理证明**确定的基本列生成的标准式构成严格良序**。计数序列的通常字典序恰好给出这个顺序。外顶端另作最大元。

## 重建与检查

安装 [lean-toolchain](lean-toolchain) 指定的工具链，在仓库根目录运行

```console
python -B lean/WBM/check.py
```

也可传入 `--lean PATH`。脚本从 `Main` 沿导入关系在新的临时目录内单线程重建，并将公开定理的依赖与 [audit.json](audit.json) 核对。记录包括 29 个 Lean 模块和 26 份公理报告，所列公理的并集为 `propext`、`Classical.choice` 和 `Quot.sound`。只核对源码哈希及已存报告可用 `python -B lean/WBM/check.py --verify-only`。修改源码后可用 `--write-receipt` 完整重建并重新生成记录。

## 主定理

[Exact.lean](Exact.lean) 定义 `WBM.FS`、`Edge`、`Standard`、`Notation` 和 `Lt`。`Edge b a` 表示从 `a` 到 `b` 的一次真实下降，要求起点合法。全函数 `FS` 对零仍给出零，但零不能作为 `Edge` 的起点。`Lt` 是在标准式子类型 `Notation` 上取非空传递闭包得到的序。

| `WBM` 下的定理 | 结论 |
| --- | --- |
| `open_high`、`open_low` | 各种子确实展开出相应三角形或连续空列 |
| `cut_zero`、`index_mono` | 指标零删末列，随指标增长得到嵌套前缀 |
| `generated` | 标准式恰为外顶端和从那里可达的式子 |
| `exact_top` | 外顶端对 `Edge` 可及 |
| `strict_well_order` | `Lt` 良基、传递且三歧 |
| `Plan.first_digit` | 第一个被改写的计数恰减一 |
| `compare_digits` | `Lt` 等价于按计数显示作字典序比较 |
| `display_injective` | 两个标准式显示相同则它们相等 |
| `digit_wellFounded` | 直接按显示比较得到的关系良基 |

最后四项见 [Lexical.lean](Lexical.lean)，用到 [Counts.lean](Counts.lean) 的整数权。零显示为 `some []`，外顶端为 `none`。

## 怎样对读纸面定义

* `Tape` 逆序存列，表头为最右一列，隐含第 0 列。因此 `.data []` 是一列的 `1`，`.zero` 才是空串。地址仍与纸面一样从 0 数起。[Layers](Layers.lean) 定义 `Cell` 和父项严格向左的条件。[Seeds](Seeds.lean) 给出三角形。
* [Offers](Offers.lean) 用 `On` 表示底列链，`Convey` 表示两个位置沿同一条原线路径同时搬运。`Offer.marked` 在起点和终点要求**同一标记** `p`，并用长度严格不等排除空路径。第 1 层标记用第 0 层作虚参数。`Selected` 检查来源、最小标记、包含筛选和携带位置。
* [Directory](Directory.lean) 从按字典序排列的三元组中筛出表。候选库包括已存表和一段前缀上的恒等表外加至多一个配对。键按来源、表、携带位置排序，再按 `Selected` 筛选。`directory_ok` 与 `directory_complete` 给出活动条件下规范键入表的两个方向。此处有限枚举使用命题的经典判定。
* [Grid](Grid.lean) 先在虚末列之前逐次插入普通矩阵块。接缝把末列前 $r$ 个父项和支点从 $r$ 起的后缀拼接。重复平移会复制当前块体并推进虚末列。对份号归纳，接缝低行用上一份的平移，块体用本份的平移。[Plan](Plan.lean) 随后插入返回位置。对压缩矩阵上 $i\ge x$ 的普通地址加上 $\lfloor(i-x)/(x-p)\rfloor R$，此前地址不变。块体及其父项因此都得到纸面公式的完整间距。
* [Writer](Writer.lean) 恰好写出 `n * width` 列。它记住最新的同色普通列，并在每个偏移分别记住新建的下色列。每一返回列都读原来源的父项，回指原地址。生成式满足 $q\le\operatorname{len}(P)$。当 $q\ge2$ 时首个接缝至少有 $q-1$ 个父项，所以这里显式选择首接缝且直接写 $q-1$ 与纸面裁剪规则一致。`calculate` 另给出生成域以外异常输入的处理。
* [Invariant](Invariant.lean)、[Projection](Projection.lean) 和 [ExactSeeds](ExactSeeds.lean) 将写列过程接入较宽的下降关系。特别是 `Plan.allowed` 证明实际输出是允许的下降。`Exact` 的最后一步把一般论证落实到这个确定输出。

## 论证结构与范围

[Control](Control.lean)、[Semantics](Semantics.lean) 和 [Extend](Extend.lean) 处理活动列。[Reflection](Reflection.lean)、[Stability](Stability.lean) 与 [Matrix](Matrix.lean) 给普通父表配标签。[Passive](Passive.lean)、[Stack](Stack.lean)、[Layers](Layers.lean) 逐色组合。[Direct](Direct.lean) 与 [Order](Order.lean) 控制整串。[Prefix](Prefix.lean) 和 [Opening](Opening.lean) 给出满足删列、前缀和种子条件的任意允许策略的比较论证。`Exact` 验证这些条件。

Lean 证明使用通常的 Lean 基础。[有限阶算术上界](../../proofs/paper/wbm/upper.zh-CN.md)、[配套下界](../../proofs/paper/wbm/lower.zh-CN.md)、[与 BMS 的对应](../../proofs/paper/wbm/matrix.zh-CN.md) 和[增长率结论](../../research/wbm/growth.zh-CN.md) 见各自纸面证明。Python 与 NER 是另外编写的实现，用相互对照和独立有限检验检查。Lean 不验证这两个程序的源代码和任意用户输入的转换。

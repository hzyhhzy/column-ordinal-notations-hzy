# ZW-r 的 Lean 良序证明

[定义与例子](../README.zh-CN.md) · [可执行的列定义](Columns.lean) · [整词展开](Words.lean) · [主定理](Order.lean) · [检查入口](Main.lean)

这里证明 **所有从顶端可达的普通数字串，按通常的严格字典序构成良序**。顶端第 $H$ 项为 $S_H=(1,\ldots,H)$，可从任意自然数 $H$ 开始，此后每一步都可独立选任意自然数。没有深度、长度、表长、层数或指标上限。

```lean
theorem wellFounded : WellFounded Less
theorem no_infinite_chain (x : Nat → Term) (h : ∀ i, Less (x (i+1)) (x i)) :
    False
```

`Term` 是满足 `InDomain` 的数字串。`InDomain` 只要求存在一条从某个种子出发、经过有限次实际展开、能显示出该串的路径。它不要求先交付终止性或语义证书。`Less` 直接看数字。

## 对应到展开器

这里采用 [zwr.py](../zwr.py) 中保留来源列的数学定义。`Col` 包含高度和表，行由来源列、可选的切口和下标映射组成。`pointer` 只查生长开始前的旧原位，用完就指向刚出生的上一行，这里与 ZW-h 不同。`move` 的逆像用一次有限扫描取到。`fs` 删除最后一列，再写 `n * width` 个候选。末位为 1 时块宽为零，空串的函数值仍是空串，严格下降只对非空输入断言。

Lean 检查了上述定义，未形式化 Python 与 JavaScript 解释器本身，也未在 Lean 中证明压缩实现与保留来源实现的程序等价。后者的数学依据见[连续区间论证](../../forms.zh-CN.md)，另有独立的交叉测试。

## 证明结构

| 模块 | 结论 |
|---|---|
| [Regular](Regular.lean)、[Growth](Growth.lean) | 生长会保留下标、切口与来源表的不变量。 |
| [Pairing](Pairing.lean)、[Transport](Transport.lean)、[Bottom](Bottom.lean) | 激活时搬运映射相容，最高层不增加原位，最低层激活使自然数界严格下降。 |
| [Types](Types.lean)、[Top](Top.lean) | 给中间层赋值，并按最高层原位的有限上界展开检验。 |
| [Replace](Replace.lean)、[Return](Return.lean)、[Semantics](Semantics.lean) | 语义在拼接后仍成立。种子列及其新列均为可及的，因而没有无限子列链。 |
| [Words](Words.lean)、[Parse](Parse.lean) | `standard_iff` 证明逐位读回等价于有限次展开可达。`display_unique` 证明相同标准数字串的每一列及其表都相同。 |
| [Order](Order.lean)、[Descent](Descent.lean) | 把列的可及性提升为数字串的字典序良序，并证明三歧性、传递性、反自反性。`exact_descent` 证明对标准词，严格更小等价于能从较大者展开得到且两者不同。 |
| [Words](Words.lean)、[Size](Size.lean) | `fs_start`、`fs_len`、`linear` 证明前缀关系及长度公式。长 $w>0$ 的标准词一步展开长 $w-1+nb\le w-1+nw$。 |

[上界](../upper.zh-CN.md)和[下界](../lower.zh-CN.md)讨论的逐阶算术证明论序数等号是另外的纸面论证。这里的 Lean 证明在自身的类型论中统一处理全部层，未形式化各阶算术的语法、资源限制、下界编译或序型等号。

## 复核

使用 `lean-toolchain` 指定的 Lean 4.33.1，只用自带库。在本目录运行

```text
python -B check.py
```

也可加 `--lean` 后跟 Lean 可执行文件路径。脚本从临时空目录编译 [Main.lean](Main.lean) 的全部依赖，单线程。入口还包含三个可执行的数字串例子，最后一个区分 ZW-r 与 ZW-h。检查脚本拒绝占位证明和额外公理，并核对每个 `#print axioms` 的输出。审计允许 Lean 的 `propext`、`Classical.choice` 和 `Quot.sound`。

# WBM · 带连线的 Bashicu 矩阵 · [English](README.md)

[定义](../../notations/WBM/definition.zh-CN.md) · [NER 展开器](../../notations/WBM/WBM.ne-rewritten.js) · [Python](../../notations/WBM/wbm.py) · [Lean](../../lean/WBM/README.zh-CN.md)

WBM（Wired Bashicu Matrices）的标准计数序列按字典序排列，整个序型为

$$
                   \boxed{\lim(\mathrm{WBM})=|Z_\omega|_{\rm WO}} .
$$

这里 $Z_\omega$ 是各有限阶满算术的并。可证序型取相应理论能证明良序的原始递归线性序的序型上确界。普通标准词**不计入**外顶端 $W$。它的基本列是 $S_0=0$、$S_1=(1)$，以及 $n\ge2$ 时的 $S_n=(1,n)$。

## 第一批定位

| 计数序列或端点 | 序位 | 证明 |
| --- | --- | --- |
| `1,2` | $\omega$ | [小序数](../../proofs/paper/wbm/matrix.zh-CN.md) |
| `1,2,2,2` | $\omega^3$ | [独立块](../../proofs/paper/wbm/matrix.zh-CN.md) |
| `1,2,4` | $\varepsilon_0$，即 PrSS 部分的极限 | [单行复制](../../proofs/paper/wbm/matrix.zh-CN.md) |
| $1,2,4,\ldots,2^{h+1}$，$h\ge1$ | $h$ 行 BMS 的极限 | [双向覆盖](../../proofs/paper/wbm/matrix.zh-CN.md) |
| `1,3` | $\lim(\mathrm{BMS})=\lvert Z_2\rvert_{\rm WO}$ | [斜三角](../../proofs/paper/wbm/matrix.zh-CN.md) |
| `1,4` | $\lvert Z_3\rvert_{\rm WO}$ | [上界](../../proofs/paper/wbm/upper.zh-CN.md) · [下界](../../proofs/paper/wbm/lower.zh-CN.md) |
| $1,K+2$，$K\ge2$ | $\lvert Z_{K+1}\rvert_{\rm WO}$ | [上界](../../proofs/paper/wbm/upper.zh-CN.md) · [下界](../../proofs/paper/wbm/lower.zh-CN.md) |

表里每个式子的序位是严格小于它的标准词的序型。有限行比较采用整块复制的 BMS，BMS 极限的等号引用 [Adam P. Goucher 的定理](https://github.com/apgoucher/z2_eq_bm4)。$K\ge2$ 的证明直接处理有限阶算术。

## 从哪里开始看

将 [JavaScript 文件](../../notations/WBM/WBM.ne-rewritten.js) 放入 [Notation Explorer rewritten](https://smilelee-lyx.github.io/ne-rewritten/) 的自定义记号面板。四种显示为计数序列、列表、矩阵和山脉图。山脉图上方是计数序列，基线上方画矩阵父项，下方两色弧线表示底列和来源。完整配对表见列表。输入 `S4[3][1]` 或等价的 `1,3,5,8` 就可以观察一次小的返回。输入 `S3[5]` 可以看斜三角。

在 [wbm.py](../../notations/WBM/wbm.py) 所在目录打开 Python，运行

```python
from wbm import TOP, expand, counts, from_counts

assert counts(expand(TOP, 4)) == (1, 4)
a = from_counts((1, 3, 5, 8))
assert counts(expand(a, 2)) == (1, 3, 5, 7, 5, 9, 5)
assert expand(a, 0) == a[:-1]
assert expand(a, 2) == expand(a, 3)[:len(expand(a, 2))]
```

普通展开只删末列再往后拼等宽块。后继情形只删列。极限情形改写处的第一个计数恰减一。第一份写出之前就确定了块宽和返回的全部种类。固定一个块内偏移，该处计数可以恒定，可以从开头就按多项式增长，也可以是新建下层三角形的显式指数式。[计数、解码和规整性](../../notations/WBM/regularity.zh-CN.md) 给出证明和长度估计。浏览器实现对计算量和实际写出的数据量有限制，Python 核心没有这些网页限制。

## 证明的结构

1. [普通矩阵](../../proofs/paper/wbm/matrix.zh-CN.md) 定位各个 BMS 截点，并证明任意有限向左父表的下降性。
2. [上界](../../proofs/paper/wbm/upper.zh-CN.md) 为标记位置赋值，说明恢复旧列并新加反向连线时为什么仍然安全。最高颜色的行数固定后，最后一个谓词可以在 $Z_{K+1}$ 内有限展开。
3. [下界](../../proofs/paper/wbm/lower.zh-CN.md) 让一个良序证明面对不断索取下降列的请求。概括标记和它的参数沿同一条路径搬运。每次模拟动作都强制严格下降。
4. [固定指标增长](growth.zh-CN.md) 和[线性开销](uniform.zh-CN.md) 在同一记号下比较 SGH 与 FGH。对 $A=W$ 以及每个固定的 $A=S_n$（$n\ge4$），存在常数 $C_A$，使 $t\ge2$ 时 $G_A(t)\le F_A(t)<G_A(C_A(t+1))$。

[Lean 项目](../../lean/WBM/README.zh-CN.md) 已证明数学展开函数的良序性、标准式生成、前缀单调性和计数字典序的准确性。证明论序数和增长率的比较见纸面证明。

## 复核方法

在仓库根目录运行

```console
python -B lean/WBM/check.py
python -B tests/wbm/check.py
python -B tests/wbm/fixtures.py | node tests/wbm/check.cjs
node tests/wbm/ner.cjs PATH_TO_NE_REWRITTEN
```

[Python 检验](../../tests/wbm/check.py) 包括直接枚举路径和独立的数值 BMS 算法。[差分检验](../../tests/wbm/check.cjs) 读取 [Python 生成的样本](../../tests/wbm/fixtures.py)，若能找到 `katex` 则还会检查公式渲染。[NER 检验](../../tests/wbm/ner.cjs) 从[固定版本](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62) 加载五个源文件并核对 Git 对象哈希。最后一条命令传入该版本的目录，并要求该目录已安装 TypeScript。所有测试均为有限检验。

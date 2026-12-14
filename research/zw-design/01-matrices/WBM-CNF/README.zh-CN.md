# WBM-C　把加法写成拼接

[NER 自定义记号](WBM-C.ne-rewritten.js) · [独立 Python](wbm_c.py) · [良序、标准形及强度](proof.zh-CN.md) · [原版 WBM](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/wbm/README.zh-CN.md)

WBM-C 是 WBM 的一个候选改版。C 指 Cantor normal form。每个 **1** 开始一个独立的加数。截出任何一段，单独展开，结果和它在长式子末尾时完全相同。加数按从大到小的顺序排列，相等可重复。两个加数的强度不再取决于它们相隔几列。

令 $\lambda=\lim(\mathrm{BMS})$。把 `WBM-C.ne-rewritten.js` 导入 [Notation Explorer rewritten](https://smilelee-lyx.github.io/ne-rewritten/)，先试这几个计数串。

| 输入 | 序数 | 取 `[4]` |
| --- | --- | --- |
| `1,2` | $\omega$ | `1,1,1,1,1` |
| `1,2,4` | $\varepsilon_0$ | `1,2,3,4,5,6` |
| `1,3` | $\lambda$ | `1,2,4,8,16` |
| `1,3,1,3` | $\lambda\cdot 2$ | `1,3,1,2,4,8,16` |
| `1,3,1,3,1,2,4` | $\lambda\cdot2+\varepsilon_0$ | `1,3,1,3,1,2,3,4,5,6` |
| `1,3,2` | $\lambda\cdot\omega$ | 五份 `1,3` |
| `1,3,4` | $\lambda\cdot\varepsilon_0$ | `1,3,3,4,5,6` |
| `1,4` | $\lvert Z_3\rvert_{\rm WO}$ | `1,3,4,8,16` |

等价表示中有“分段和”“列表”“矩阵”“山脉图”。也可输入如下形式。

```text
(1,3)·2 + (1,2,4)
1,3,1,3,1,2,4
S4[3][1][2]
TOP
```

前两行是同一个式子。分段和用于读写**已排好的**和。普通序数加法可用 Python 的 `add(A,B)`，会先丢掉左侧末尾被吸收的各段。比如 $\omega+\lambda=\lambda$，所以 `1,2,1,3` 不属于标准域。

## 改了哪一条

每个空列开始一段。段内独立从 0 编号，第一列就是该空根。每个非空列保留原版的颜色 $d$、父表 $P$、可用行数 $q$、底列 $b$、源列 $a$ 及配对表。同一段所有非空列的颜色相同。对段内普通复制和返回，照用 [WBM 第 1 至 3 节](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/WBM/definition.zh-CN.md)。一个式子的展开只处理最后一段，前面各段逐列保留。

* 零不动。非零的 `[0]` 删除末列。末列为空时，任意指标都删末列。
* 若末列的父表**不是**单元素表 $P=(0)$，直接在本段内执行原普通复制与返回。这里永远不会写出空父表。
* 若 $P=(0)$，设删去末列后本段剩下 $B$。在原来的 $B$ 后面再接 $n$ 份**逐字相同的 $B$**，包括全部配对和可用行数。只有 $B$ 恰为单个空根且 $d>1$ 时，接的是低一色的 $n$ 列三角形，即第 $j$ 列的 $P$ 含 $j$ 个 $j-1$，$q=j,b=a=j-1$，颜色 $d-1$。

等价地说，只有两列种子能降色。其余切到整段根部的操作是普通乘以有限数。没有跨段的父边、参数或标记。对所有有限非零式子，`[0]` 删一列，`[n]` 是 `[n+1]` 的前缀。外顶端仍取 $S_n$，$n\ge2$ 时是 `1,n`。

## 计数与比较

空根写 1。每段的第一根非空列写 $d+1$，其余列只计算普通矩阵的本地消去次数。具体地，在第 $i$ 列从上往下算，令 $w(i,j)=1$ 对所有 $j\ge |P_i|$ 成立，余处取

$$
             w(i,j)=w(i,j+1)+w(P_i[j],j).
$$

第一根非空列之后的各列写 $w(i,0)$。从左到右按整数比较，真前缀更小。计数中的 1 和空列一一对应。连续取“保留第一个新列，其余裁掉”的操作，每次使当前数字减一。这个计数不需要计算整棵展开树。

在原 WBM 里，`1,3,2,3,4` 对应 $\lambda\cdot2+\varepsilon_0$。它的 `[4]` 是 `1,3,2,3,3,1,4,1,5,1,6,1`。新版本中同一序数写作 `1,3,1,3,1,2,4`，末段就是通常的 $\varepsilon_0$。新旧计数字符串不能混用。特别地，旧版的 `(1,4)[3]` 写 `1,3,5,9`，新版写 `1,3,4,8`。

## 强度与边界

两版的 `1,2`、`1,3`、`1,4` 以及所有更高的两列种子保持相同序型，极限仍是 $\lvert Z_\omega\rvert_{\rm WO}$。旧版斜 BMS 的全部低层行为保留。对同一独立单段，新版序位不降低。一般内部式子未宣称逐式等序，原版和新版的基本列也不逐项相同。证明见[纸面推导](proof.zh-CN.md)。原版仓库中的 Lean 证明针对原规则。

## 复核

一次有界检验覆盖 2,452 个不同词，其中有 635 个多段词。Python 和 JS 对四个指标共 9,808 次展开所得的完整数据一致。另核对 20,320 个返回条目，检查计数、分段和、列表反解及 430 个 KaTeX 公式。用 NER 的实际注册器和树展开代码，在三个模式共做了 108 次展开和 21 次标准性检查。前端有计算量保护，底层整数计数使用 BigInt。

```powershell
python -B wbm_c.py
python -B fixtures.py | node --single-threaded --single-threaded-gc --v8-pool-size=1 check.cjs
node --single-threaded --single-threaded-gc --v8-pool-size=1 ner.cjs ../../.research-ne-rewritten
```

最后一步需要一个安装了 TypeScript 的 [NER 源码目录](https://github.com/smilelee-lyx/ne-rewritten/tree/c539d8f68c5553da2d681c1251ea443b6b735e62)，传入对应路径。脚本逐个校验实际用到的五个 Git 对象。作为自定义记号使用只需要第一个 JS 文件。

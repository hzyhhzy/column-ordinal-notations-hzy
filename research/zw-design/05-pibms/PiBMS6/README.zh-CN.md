# Π-BMS VI

直接试算（未收录） · [NER](PiBMS.ne-rewritten.js) · [26 条规则](short.zh-CN.md) · [Python 核心](rule.py) · [验证](verification.zh-CN.md)

作为第七版之前的对照，建议先看 [28 位的反例](bands.zh-CN.md)。这一版从 BMS 的整块复制和 TBMS 的递归行高出发。外表只做后继行复制和极限行接续截段。高处用记录生成行树，相邻记录按原强度接上。多条记录的相邻两批配对前进。内部种子可以多给一个立即退回的孩子。一旦进入矩阵，内部极限行全都只写一列。这使带递归行高的对照直到 $F_\omega$ 以下都没有极限行多列的偏离。

**强度的含义。** [顶端归约](strength.zh-CN.md) 以本项目 GWC 手稿里的逻辑编译为前提，目标为 $|\Pi^2_1\text{-}\mathrm{CA}_0|_{\rm WO}$。未做形式化验证。这里没有等同 KP 加存在不可数序数，也没有沿用 Zw 的强度声明。低处的定位和逐项比较可以单独阅读。

## 建议先试的计数

| 计数 | 序位或现象 |
|---|---|
| `1,2,3` | $\varepsilon_0$ 的纯幂塔 |
| `1,2,3,3,4,5,6,7,3,4,5,6,7` | $\Gamma_1$，从 $\varphi_\omega(\Gamma_0+1)$ 起迭代 $\varphi_x(0)$ |
| `1,2,3,4,3,4,5,3,4,5` | 对应普通三行 `0 111 11 21 11 21` |
| `1,3` | $\lambda=\lim\mathrm{BMS}$ |
| `1,3,2,3` | $\varepsilon_{\lambda+1}$ |
| `1,4` | $\mu=\lim\mathrm{TBMS}=F_0$，第五项 $D^6(1)$ |
| `1,4,7,10,14` | $D(\mu\omega)$，第 $n$ 项为 $D(\mu(3+n))$ |
| `1,4,8` | $F_1$，第五项 $D^5(\mu^2)$ |
| `1,5` | $F_\omega$，正项逐个取 $F_0,F_1,F_2,\ldots$ |
| `1,5,10` | $F_{\omega+1}$，连续两次取第 5 项为 $D^5(F_\omega F_3)$ |
| `1,6` | `TOP[5]`，每个正项都是 $D$ 不动点的极限，见 [下标下界](growth.zh-CN.md) |
| `1,5,10,15,21` | $D^2(V^2)$，见 [两层公式](mixed.zh-CN.md) |

$D(0)=1$，$D(h)$ 为高 $h>0$ 的两列矩阵的秩。$F$ 从 0 起枚举 $D$ 的不动点。本版 $[0]$ 为删末列。同一个计数在不同版本应按对应的核心使用。

## 依据与限度

* [规则详述](rule.zh-CN.md)、[字典序和复杂度](order.zh-CN.md)、[行树定标](rows.zh-CN.md)、[秩与两列函数](rank.zh-CN.md)。
* [普通 BMS](bridge.zh-CN.md)、[一般单列投影](single.zh-CN.md)、[原生 TBMS](tbms.zh-CN.md) 的双向换算。原生 TBMS 以下从母式宽度减一开始，极限行精确对齐。
* [位置](anchors.zh-CN.md)、[Veblen](veblen.zh-CN.md)、[连续不动点](fixpoints.zh-CN.md)、[整齐性](regularity.zh-CN.md)。整张表的数字规律与实际序位分开论证。
* [带有限 $F_i$ 的递归矩阵](recursive.zh-CN.md) 给出直至 $F_\omega$ 的 [双向程序](recursive.py) 和 [固定偏移](alignment.zh-CN.md)。对照在 $\mu$ 以上是本项目扩展。不能凭它证明所有更高处都有同一种整齐性。

## 两个实用检验

1. 输入 `1,4,7,10,14,19,24,31`，切到「递归行高」。首项内部是 $\varepsilon_\omega$，由第二项起依次是 $\zeta_0,\Gamma_0,\ldots$，外层共同套 $x\mapsto D(\mu x)$。旧版在第二项仍会取到 $\varphi_\omega(0)$。见 [对角运算篇](diagonal.zh-CN.md)。
2. 输入 `Q:()(1^F0)(1)(2,1^F0)`，或用 `F7`、`G1` 试。页面同时算出 [递归矩阵的尺寸](size.zh-CN.md)。在 $F_\omega$ 以下，给定目标的尺寸为 $n\ge1$，任何严格高于它的极限母式到第 $n$ 项都已严格超过它。这条界不依赖母式的长短。

## 用法与边界

离线页可直接打开。`PiBMS.ne-rewritten.js` 是单独的 [NE-Rewritten 记号脚本](https://github.com/SmileLee-lyx/ne-rewritten/blob/master/src/assets/api.md)。页面和脚本包含同一份运算代码。输入 `TOP[5][2]`、`F1[5][5]`、`BM:0 111 11 21 11 21`、`TB:()(1^w)` 或 `Q:()(1^F0,1)`。可以沿基本列下探，查看父表、各行深度、端点、等值压缩及到达路径。主表仍按多截规则取项，对照矩阵的同指标项另给出。

本地 Python 3.10 以上只用标准库。在本目录运行 `python -B recursive.py "1,4,7,10,16" "F3"` 可双向换算。主记号直接用 `from support import walk,read,fs,counts`，如 `counts(fs(read((1,5)),5))`。数学上的零为 `()`，外顶端为 `None`。脚本只对生成域给出数学保证，查询过深、数字过大或耗时过长时浏览页会拒绝。结构简码能帮助识别数字很大的短式。

**为什么继续改。** 第六版在新来源超过旧界时会直接取它对应的固定点。混合批中各来源的大小仍可能交换。[两段算法](bands.zh-CN.md) 还查到一个更直观的缺点。$F_\omega$ 只用 2 位，$F_{\omega+1}$ 用 3 位，$F_{\omega+2}$ 突然需要 28 位。第七版把固定点下标独立出来处理。

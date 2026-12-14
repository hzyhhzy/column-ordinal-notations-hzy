# Π-BMS IV

直接试算（未收录） · [NER](PiBMS.ne-rewritten.js) · [26 条规则](short.zh-CN.md) · [Python 核心](rule.py) · [验证](verification.zh-CN.md)

这一版从 BMS 的整块复制和 TBMS 的递归行高出发。外表只做后继行复制和极限行接续截段。高处用记录生成行树，相邻记录按原强度接上，内部计算分两种矩阵。普通型在激活后仍然写出所有较小截段，星型只留一列。这一点导致一个可以算清的偏离，见最后一节。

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
| `1,4,7,10,13,16,19,23` | $D(\mu\omega)$，第 $n$ 项为 $D(\mu(6+n))$ |
| `1,4,8` | $F_1$，第五项 $D^5(\mu^2)$ |
| `1,5` | $F_\omega$，正项逐个取 $F_0,F_1,F_2,\ldots$ |
| `1,5,10` | $F_{\omega+1}$，连续两次取第 5 项为 $D^5(F_\omega F_3)$ |
| `1,6` | `TOP[5]`，每个正项都是 $D$ 不动点的极限 |

$D(0)=1$，$D(h)$ 为高 $h>0$ 的两列矩阵的秩。$F$ 从 0 起枚举 $D$ 的不动点。本版 $[0]$ 为删末列。同一个计数在不同版本应按对应的核心使用。

## 依据与限度

* [规则详述](rule.zh-CN.md)、[字典序和复杂度](order.zh-CN.md)、[行树定标](rows.zh-CN.md)、[秩与两列函数](rank.zh-CN.md)。
* [普通 BMS](bridge.zh-CN.md)、[一般单列投影](single.zh-CN.md)、[原生 TBMS](tbms.zh-CN.md) 的双向换算。原生 TBMS 以下从母式宽度减一开始，极限行精确对齐。
* [位置](anchors.zh-CN.md)、[Veblen](veblen.zh-CN.md)、[连续不动点](fixpoints.zh-CN.md)、[整齐性](regularity.zh-CN.md)。整张表的数字规律与实际序位分开论证。
* [带有限 $F_i$ 的递归矩阵](recursive.zh-CN.md) 给出直至 $F_\omega$ 的 [双向程序](recursive.py) 和 [固定偏移](alignment.zh-CN.md)。对照在 $\mu$ 以上是本项目扩展。不能凭它证明所有更高处都有同一种整齐性。

## 实际的偏离

`1,4,7,10,13,16,19,23,28,33,41` 的整条正基本列在扩展递归矩阵里都夹在相邻两项之间。内核从 $\varepsilon_\omega,\varphi_\omega(0)$ 起步。多出的那一列把最高层操作的迭代次数从 1 提到 $\omega$。参见 [对角运算篇](diagonal.zh-CN.md)。如果希望极限行下降在高处也恰好逐项对齐，这是本版需要改动的地方。

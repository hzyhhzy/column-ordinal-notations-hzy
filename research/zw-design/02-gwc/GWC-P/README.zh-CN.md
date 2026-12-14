# GWC-P　父列复制与高层传参

[NER 展开器](GWC-P.ne-rewritten.js) · [短版 Python](rule.py) · [带计数的 Python](gwc_p.py) · [定义](定义.zh-CN.md)

**这版保留作对照。** 一列的普通部分就是各行的父地址。即使复制范围里包含高层记录，普通切行仍然只用同一个 BMS 公式。平方、幂塔和下一个 $\varepsilon$ 数都从它推出。另一方面，`1,3,4` 的第 8 项确实违反了从前五个内部幂猜出的规律。详见[前九项](前九项.zh-CN.md)。显示的改进并未改变这个数学事实。

## 从哪里看

在 [NE Rewritten](https://smilelee-lyx.github.io/ne-rewritten/) 载入上面的 JS。可直接输入 `S4[2]`、`1,3,4[8]` 或 `(1,3,4)[9][2]`。默认按计数序列比较。「列表」看各个父项，「幂式」看已能证明的化简，「矩阵」和「山脉图」看连边。另有分段和、点列、行标。$J$ 表示按[工作列的秩](秩.zh-CN.md)定义、当前视图没有继续展开的和，$M$ 表示尚未化简的纯普通矩阵。

| 输入 | 序型或作用 |
|---|---|
| `1,2` | $\omega$ |
| `1,2,4` | $\varepsilon_0$ |
| `1,3` | $\lambda=\lim(\mathrm{BMS})$ |
| `1,3,1,3` | $\lambda\cdot2$ |
| `1,3,2,4` | $\lambda^2$ |
| `1,3,2,4,3` | $\lambda^\omega$ |
| `1,3,3` | $\varepsilon_{\lambda+1}$ |
| `1,3,4` | $\tau_{2,1}$ |
| `1,3,4,4` | $\tau_{2,2}$ |
| `1,4` | $\mathrm{PTO}(Z_3)$ |
| `S4[2][8][2][2][2][1][1][2][1]` | 观察第一次可用的跨层传送 |

## 证明路线

1. [计数和比较](计数.zh-CN.md)给出不依赖预设良序性的整数算法，证明标准计数的按列字典序就是可达顺序。
2. [抬高](抬高.zh-CN.md)只用普通列证明 $\rho(P\uparrow X)=\rho(P)\omega^{\rho(X)}$，并定位有限幂和 $\varepsilon^+$。
3. [工作列的秩](秩.zh-CN.md)把实际展开约化到去掉续接的树，说明同一批内的严格增长和旧输入的余项约束。
4. [强度](强度.zh-CN.md)相对于原 GWC 的逻辑引理和 BMS 结果给出纸面推导。每个 $d\ge2$ 都有 $\rho(1,d+1)=\mathrm{PTO}(Z_d)$。在 `1,d+2` 下，第 $r+1$ 项给出 $\tau_{d,r}=\mathrm{PTO}(\Pi^d_r\text{-}\mathrm{CA}_0)$，$r\ge1$。全体取上确界为 $\mathrm{PTO}(Z_\omega)$。未作 Lean 核验。
5. [第八与第九项](前九项.zh-CN.md)直接算出第一次、第二次出现新交互时的序数，说明为什么有限样例不能代替下一项的分析。

## 复核

在本目录运行以下脚本。普通斜矩阵比对需要相邻目录的 WBM-C。NER 的测试参数应指向本机安装过依赖的 NE Rewritten 源码。交叉测试的中间文件请选择一个不存在的路径，避免覆盖原有文件。

```text
python -B check_lift.py
python -B check_cuts.py
python -B check_rank.py
python -B check_diagonal.py ../WBM-CNF-20261213/wbm_c.py 8
python -B check_p.py sample.jsonl
node check_p.cjs sample.jsonl
node check_powers.cjs ../../.research-ne-rewritten
node check_ner.cjs ../../.research-ne-rewritten
```

这些是有限核对。它们主要检查两份 Python、网页实现、实际点击路径、低端矩阵、非平凡切口和序数计算之间的一致性。

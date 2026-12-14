# 在 WBM 和 WBM-C 里定位已有记号

[WBM](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/wbm/README.zh-CN.md) · [WBM-C 展开器与定义](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/WBM-C/definition.zh-CN.md) · [中文 PDF](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/WBM-C/definition.zh-CN.pdf) · [两种计数怎样读](same-tail.zh-CN.md) · [越过理论界的指标](row-window.zh-CN.md)

记 $A_j=(1,4)[j]$，表中的端点都是在**同一个版本**里读的。取默认基本列的标准域，极限不含另加的顶元。SRD 指仓库中的隐根 SRPD。TBMS 指普通版，BLBMS 指 v2。

| 要定位的极限 $\alpha$ | 严格区间 | 另一个记号里的可用路标 |
| --- | --- | --- |
| TBMS | $A_5<\alpha<A_9$ | TBMS 的 `()(1^ω)(1)(2,1^ω)` 正好是 $\lambda^2$，已经不低于 $A_5$，整个极限不超过 SRD 中的 `D44` |
| SRD | $A_5<\alpha<A_9$ | 恰为 RPD 的 `1,2`，不超过 StepMS 的 `()(1^(1))(2)` |
| RPD | $A_5<\alpha<A_9$ | 严格低于 $\Pi^2_1$ 概括的可证序型上确界 |
| StepMS | $A_5<\alpha<A_{10}$ | 上面那个 StepMS 式子已经超过 TBMS。整个极限不超过 BBMS |
| BBMS、BTBMS | $A_5<\alpha<A_{10}$ | 两者的极限都恰为 BLBMS 的 `()(1^(2))(2)` |
| BLBMS | $A_5<\alpha<A_{10}$ | 严格低于 $\Pi^2_2$ 概括的可证序型上确界 |

这里的区间给出第一次展开指标的范围。比如 TBMS 在某个 $[A_j,A_{j+1})$ 里，$5\le j\le8$。尚未求出每个极限的精确计数串。表中 RPD 和 StepMS 各有一条比较链，两条链不要求先决定 RPD 与 StepMS 的相对大小。

## 展开到大指标时配对如何变化

[配对的两步规律](pairing.zh-CN.md)给出同一偏移上全部返回的来源和携带位置。返回位置只改地址，普通位置的下一份清单长度至多是二次多项式，只有首份可能需要单独计算。特别地先取 $A_j[n]$（$j\ge3,n\ge1$），再展开时每份必有 $n(n+1)/2$ 根返回列。该结论只涉及配对结构。

## 可以直接输入的几个式子

令 $\lambda=\lim(\mathrm{BMS})=|Z_2|_{\rm WO}$。$\beta_h$ 是至多 $h$ 行的普通 BMS 极限。以下两版中同一行的结论都成立。

| 式子 | WBM | WBM-C | 序位 |
| --- | --- | --- | --- |
| $A_1$ | `1,3` | `1,3` | $\lambda$ |
| $A_2$ | `1,3,5` | `1,3,4` | $\lambda\varepsilon_0$ |
| $A_3[1][1]$ | `1,3,5,7,5` | `1,3,4,6,4` | [两版均为 $\lambda\cdot e^{\circ4}(\varepsilon_{\zeta_0+1})$，$e(\xi)=\varepsilon_\xi$](root-action.zh-CN.md) |
| $A_3[1]$ | `1,3,5,8` | `1,3,4,7` | [$\lambda\delta_2$，其中 $\delta_2=\lvert(0,0)(1,1)(2,2)\rvert_{\mathrm{BMS}}$](first-child.zh-CN.md) |
| $A_3$ | `1,3,5,9` | `1,3,4,8` | [$\lambda\beta_2$](third-pointwise.zh-CN.md) |
| $A_4$ | `1,3,5,9,17` | `1,3,4,8,16` | [至少 $\lambda\beta_3$。原版严格小于 $\lambda\beta_3^2$，C 版严格小于 $\lambda\beta_3^{\beta_3}$](fourth-factor.zh-CN.md) |
| $A_5$ | `1,3,5,9,17,33` | `1,3,4,8,16,32` | 至少 $\lambda\beta_4$，不超过 $\lambda^2$ |
| $A_6$ | `S4[6]` | `S4[6]` | [不超过 $\lvert\Pi^2_1\text{-}\mathrm{CA}_0\rvert_{\rm WO}$](sixth-seventh.zh-CN.md) |
| $A_7$ | `S4[7]` | `S4[7]` | [不超过 $\lvert\Pi^2_2\text{-}\mathrm{CA}_0\rvert_{\rm WO}$](sixth-seventh.zh-CN.md) |
| $A_9$ | `S4[9]` | `S4[9]` | [严格超过 RPD](fixed-relation.zh-CN.md) |
| $A_{10}$ | `S4[10]` | `S4[10]` | 至少 $\lvert\Pi^2_1\text{-}\mathrm{CA}_0\rvert_{\rm WO}$，[严格超过 BLBMS](fixed-bound.zh-CN.md) |
| $A_{11}$ | `S4[11]` | `S4[11]` | 至少 $\lvert\Pi^2_2\text{-}\mathrm{CA}_0\rvert_{\rm WO}$ |
| $S_4$ | `1,4` | `1,4` | $\lvert Z_3\rvert_{\rm WO}$ |

**第三项整条基本列上的精确乘法。** 设 $\delta_s$ 是普通两行 BMS 的 $(0,0)(1,1)\cdots(s,s)$ 的序位。在 WBM-C 中对每个 $d\ge1,m\ge0$，有

$$
 |(1,d+1,4,8)[m]|=|(1,d+1)|\cdot\delta_{m+1}
                   =|(1,d+1)|\cdot|(1,2,4,8)[m]|.
$$

[直接模拟的证明及两级指标比较](third-pointwise.zh-CN.md)利用[祖先模拟](diagonal-domination.zh-CN.md)和[同一返回谱系的精确长度](third-fibonacci.zh-CN.md)。例如 $|(1,3,4,7,11)|=\lambda\delta_3$。原版对应的 $(1,3,5,9)[m]$ 也等于 $\lambda\delta_{m+1}$。另有[只靠同根返回代价的第 1 项证明](first-child.zh-CN.md)和[早先的两侧有限对角线估计](third-diagonals.zh-CN.md)。

**再取一次指标。** 在 C 版设 $\theta_n=|(1,2,4,7)[n]|$。$\theta_0=\varepsilon_0$，$\theta_1=\zeta_0$ 是 $e$ 的第一个不动点。对 $n\ge1$ 有
$\lambda\theta_n<|(1,3,4,7)[n]|=\lambda\cdot e^{\circ4}(\varepsilon_{\theta_n+1})<\lambda\theta_{n+1}$。见[同根返回的精确计费](root-action.zh-CN.md)和[中间插列的吸收](root-insertion.zh-CN.md)。

**两版使用相同的基本列地址时，序位未必相同。** 每个两列种子在两版中的序位都相同。对相同的三角形列数据，原版和改版在任一 $\omega$ 指数不动点的同一侧，达到等号时也同步达到。比较采用的理论界都是这种不动点。[单段比较的证明](../WBM-CNF/proof.zh-CN.md)

## 两条比较链

把 $\tau_i$ 写作上标 2 下标 $i$ 的 $\Pi^2_i\text{-}\mathrm{CA}_0$ 可证递归良序序型的上确界。为简短起见，以下在不等式中直接用记号名表示极限。首先有

$$
  A_5 \le \lambda^2
  = \rho_{\rm TBMS}(U_1)
  < \rho_{\rm TBMS}(U)
  < \rho_{\rm TBMS}(D_2)
  < \rho_{\rm TBMS}(B_{\omega+1})
  < \mathrm{TBMS}.
$$

[普通 TBMS 的精确乘积](tbms-exact.zh-CN.md)给出 $U=$ `()(1^ω)(1,1)`，其序位为严格大于 $\lambda$ 的第一个 $\varepsilon$ 数，$U_1=U[1]$。特别地，$A_2$ 和 $A_3$ 在 TBMS 中恰为 `()(1^ω)(1)(2,1)` 和 `()(1^ω)(1)(2,1,1)`。$D_2=$ `()(1^ω)(2^ω)`，$B_{\omega+1}=$ `()(1^ω,1)`。从 $D_2$ 可经 $[0][1][1]$ 到达 $U$。由[一张固定关系表的改进](fixed-relation.zh-CN.md)，还知道 $\mathrm{RPD}< A_9$。另有

$$
 \begin{aligned}
 \mathrm{TBMS}&<\mathrm{SRD}<\mathrm{RPD}<\tau_1\le A_{10},\\
 \mathrm{SRD}&<\mathrm{StepMS}\le\mathrm{BBMS}=\mathrm{BTBMS}
      <\mathrm{BLBMS}<\tau_2\le A_{11}.
 \end{aligned}
$$

依次可查以下论证。

1. [前三项及两色分解](two-colours.zh-CN.md)把低色后缀从高色投影中分离。只有两行可用时，每一个活动列的控制记录只有有限深度，[第二行父项的嵌套深度界](third-exact.zh-CN.md)给出第三项的等号。[只给用到的槽赋值](slot-control.zh-CN.md)后，[第四项也能统一压在平方以下](fourth-uniform.zh-CN.md)，[细分为控制与普通表](fourth-rows.zh-CN.md)能把它限制在三行和四行极限的乘积界之间。[把活动步单独编号](fourth-factor.zh-CN.md)进一步将普通步骤限制在三行极限之内。[第五项](fifth-square.zh-CN.md)在固定第二次指标时，通过一张可数的实数位条件表和一致化处理多出的一层量词。[TBMS 的平移列](tbms-band.zh-CN.md)把普通有限行矩阵放到一层又一层的 $\omega$ 高列上。
2. [普通 TBMS 到 SRD](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/srpd-tbms/continuation/README.zh-CN.md)先给 $\mathrm{TBMS}\le D44$，再用 $D44<\mathrm{SRD}$。[SRD 的精确位置](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/SRPD/correspondence.zh-CN.md)给出 $\mathrm{SRD}=\rho_{\rm RPD}(1,2)$。[RPD 的一张关系表](rpd-gap.zh-CN.md)给出 $\mathrm{RPD}<\tau_1$。[固定关系表只在最初建立](fixed-relation.zh-CN.md)给出 $\mathrm{RPD}<A_9$。
3. [SRD 到 StepMS](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/stepms/srd-cut.zh-CN.md)、[StepMS 与两种分支矩阵](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/stepms/comparison.zh-CN.md)、[BTBMS 在 BLBMS 中的等号](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/blbms/btbms-cut.zh-CN.md)给出第二条链的左侧。[BLBMS 良序证明乙篇](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/blbms/well-ordering.zh-CN.md)第 8 节给出 $\mathrm{BLBMS}<\tau_2$。[只对一个固定的收集要求分离出三个谓词](fixed-bound.zh-CN.md)给出 $\mathrm{BLBMS}<A_{10}$。
4. [有限阶反驳树](finite-rank-logic.zh-CN.md)及[原行数核算](finite-rank-columns.zh-CN.md)把含任意多个参数、任意长的证明搬入固定行数的三角形。[不随类型数增加的办法](uniform-lower.zh-CN.md)把指标降至 $n+13$，[正反两种原始读数和存在见证](dual-lower.zh-CN.md)进一步降至 $n+10$。两层时[把完整外延操作留在创建处](local-relay.zh-CN.md)，可再降到 $n+9$。[第四行逐点消去在小内模型中的应用](sixth-seventh.zh-CN.md)给出 $A_6\le\tau_1,A_7\le\tau_2$。反方向及合并后的指标见[越过点窗口](row-window.zh-CN.md)。

以上新增比较均为纸面推导。原版 WBM 的 [Lean 结果](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/main/lean/WBM)覆盖其生成域的良序、严格下降和计数比较。[WBM-C 的 Lean 项目](https://github.com/hzyhhzy/column-ordinal-notations-hzy/tree/main/lean/WBM-C)另有单段嵌入、非增和标准域、良序、比较和加法的结果。上述新增片段界、各个记号间的定位和 PTO 比较没有形式化。脚本验证具体规则，序型结论依赖数学论证。

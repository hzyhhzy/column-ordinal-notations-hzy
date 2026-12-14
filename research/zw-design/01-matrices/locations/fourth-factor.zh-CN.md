# 第四项在三行极限上只再用一个较小的因子

[定位总表](README.zh-CN.md) · [第三项](third-diagonals.zh-CN.md) · [三行活动控制](fourth-rows.zh-CN.md) · [祖先模拟](diagonal-domination.zh-CN.md)

令 $A_4=(1,4)[4]$，$\lambda=\lim(\mathrm{BMS})$，$\beta=\beta_3$ 是三行 BMS 极限。它等于 $\Pi^1_2\text{-}\mathrm{CA}_0$ 的可证良序上确界。本篇给出一个共同的 $\gamma<\beta$，使

$$
 \begin{aligned}
 \lambda\beta
     &\le \rho_W(1,3,5,9,17)<\lambda\beta\gamma<\lambda\beta^2,\\
 \lambda\beta
     &\le \rho_C(1,3,4,8,16)<\lambda\beta^\gamma
                                     <\lambda\beta^\beta .
 \end{aligned}                                                    \tag{1}
$$

$\beta^\beta<\beta_4$，因为 $\beta_4$ 是更大的 $\varepsilon$ 数。这改进了[原先两版都严格小于 $\lambda\beta_4$ 的估计](fourth-rows.zh-CN.md)。下界不变。这里不将右因子 $\gamma$ 直接消去。

## 1. 单独给活动步编号

在 $H(A_4[m])$ 的高色投影中，把消费 $q\ge2$ 的末列叫作活动步。考虑一棵统一的树。根的子节点用 $m$ 编号。其后每一条树边记录任意有限串普通步，再紧接**一个**活动步。普通步的末列是空白或 $q<2$ 的列。每条树边的编码是有限的，只须算术地检查步步相接、指标相符。根以上无需容纳只有普通步而没有下一次活动的无限路径。

这棵树在 $\Pi^1_2\text{-}\mathrm{CA}_0$ 中可证良基。否则串接得到无限多个活动消费，恰与[三行活动控制第 1、2 节](fourth-rows.zh-CN.md)矛盾。对内部有限的各段作串接只用数递归。该论证统一适用于所有 $m$，没有在事后对一族外部证明取并。Kleene–Brouwer 序因此可证良序，必要时可按[原先论证](third-exact.zh-CN.md#4-合并)添加真实算术保护句。记其真实序型为 $\eta$。加一个最大元仍可证良序，故 $\eta<\beta$。

在任意可达状态 $H$ 上，记 $a(H)$ 为以该状态重新出发、仍以若干普通步接一个活动步作为边的树秩。初始 $a(H(A_4[m]))\le\eta$。沿普通步 $a$ 不增，因为新状态可走的每一条边都能在前面多加这一个普通步。沿活动步 $a$ 严格下降。每个可达状态的这棵树都良基，否则从相应的 $m$ 出发会有无限多活动。这里不要求已在同一理论内排除最后的纯普通无限展开。

## 2. 普通步只需三行极限

令 $b(H)$ 为忘掉控制字段后的整张左向表的普通秩，包括空白删除。初次展开后的所有父表至多三行。由[对角线覆盖](diagonal-domination.zh-CN.md)，**不论表宽和交叉情形如何**，都有 $b(H)<\beta$。在普通步中它严格下降。所以

$$
                         \beta a(H)+b(H)
$$

是控制全部真实投影步的严格下降量。这里只在外部用普通三行 BMS 的良序性。第一次展开后因此有 $u(H(A_4[m]))<\beta(\eta+1)$，其中 $u$ 不计删空白步。对 $m$ 取上确界得

$$
                         u(H(A_4))\le\beta(\eta+1).
$$

## 3. 还原两种计数

由[两色分解](two-colours.zh-CN.md)，用 $u=u(H(A_4))$ 有

$$
    \lambda\beta\le\lambda u=\rho_W(A_4)
                       \le\rho_C(A_4)\le\lambda\omega^u.
$$

由于 $\beta=\omega^\beta$，有 $\omega^{\beta(\eta+1)}=\beta^{\eta+1}$。取 $\gamma=\eta+2<\beta$ 即得 (1)。旧的[交错边例子](fourth-rows.zh-CN.md#5-一个固定小式子已经能产生任意多条交错边)说明在固定 $m$ 后，也不能简单地用一个固定的普通对角指标取代第 2 节中整段的 $\beta$。

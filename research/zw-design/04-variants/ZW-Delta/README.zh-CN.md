# ZW-Δ 系列　保留纯计数，研究相邻复制怎样衔接

[31 行核心](zw_delta0.py) · [31 行版网页脚本](ZW-Delta0.ne-rewritten.js) · [30 行核心](zw_delta.py) · [30 行版网页脚本](ZW-Delta.ne-rewritten.js) · [显式写出参数的另一版](../ZW-V/README.zh-CN.md)

若只想试一版，建议用 **ZW-Δ1**。[32 行核心](zw_delta1.py)与[网页脚本](ZW-Delta1.ne-rewritten.js)保留按字典序比较、`[0]` 删尾和用数字直接读回标准式的特性。三份核心都按非空行计，包括取项与显示计数。输入、校验、网页适配另计。

**从两份到三份。** 对所有 $P=X\omega$，$X>0$，前两版加倍只多一位，三倍却会在中间夹上若干来源。32 行版对任何 $k\ge1$，只要把末位多写 $k-1$ 次就得到 $P\cdot k$。进一步，若 $P>\omega$，则 $P\omega$ 的计数就是在原式后再添末位加一。见[具体计数、范围和换算](omega.zh-CN.md)或离线演示（未收录）。以下各节的“两版”专指 30 和 31 行的试稿。32 行版对 31 行版的改动只影响部分非主项的表示和取项，不改变任一加法主项的标准计数。

**高于 BMS 时建议先看[同宽式的加倍](multiples.zh-CN.md)。** 任取各自第三个及以后的种子，记值为 $M$。对 $j\ge1$，两版新记号把 $M\omega^j$ 加到自己只须再写一次末位。旧 ZW-r 在两个同宽输入上做同一个加法，额外长度可以相差任意大。这个测试只需要系统自己的顺序与长度。

[高处的双向换算](polynomial.zh-CN.md)给出所有 $M\cdot\xi$（$0<\xi<\omega^\omega$）的相对系数读写。原版和 30 行版在同一起点时，两个方向都能发生二次膨胀。具体可试离线对照页（未收录）的“高处互译”。

## 1　怎样判断整齐

[内部判据](internal.zh-CN.md)是这次设计的起点。只给良序和每个式子的长度。先选一批可从顺序本身定义的点，再问对相同长度的参数，用多长的式子能恰好写中指定点。还要检验能否从成品直接读回参数。

* [三列式怎样分开](bms.zh-CN.md)给出同一复制块的两种递推，解释了总极限为何容易掩盖中间的差异。
* [六列式的值](epsilon.zh-CN.md)给出 `0 111 11 21 11 21` 在 +1ΔBMS 中的精确位置和普通 BMS 的二十列同序位式。
* [到达和写中](records.zh-CN.md)比较反复取 $\varepsilon$ 数。限在 $\zeta_0$ 以下，两种规则用 $2k+2$ 列都能达到第 $k$ 层。普通版这时已经写中，变种写中要 $(k+1)^2+1$ 列。
* [双向换算](translate.zh-CN.md)给出该初段上的全部互译。普通长度 $b$、变种长度 $d$ 满足 $d\le b^2$ 和 $b+3\le2^{d+1}$（非零输入）。这没有排除更高处有大得多的代价，也没有估算只取 `[1]` 的步数。

## 2　两次修改怎样检验

第一步让每条激活返回行从第二份起，指向紧前一份的同一位置。由此得到 **30 行 ZW-Δ**。例子取 `S4[3][1]`，即 `1,2,3,3,3,2`。设 $L=\omega^\omega$，继续取 `[s]`。

| 规则 | 保留的前缀 | 第 1 块 | 第 2 块 | 第 3 块 | $s\ge1$ 的序位 |
|---|---|---|---|---|---|
| ZW-r | `1,2,3,3,3` | `1,3,3` | `1,3,3` | `1,3,3` | $L^3\cdot s$ |
| 两版 ZW-Δ | `1,2,3,3,3` | `1,3,3` | `1,3,5` | `1,3,7` | $L^{2+s}$ |

这是改规则后的序位比较。在不同系统间，不能把相同数字默认成同一序数。见[计算及多步变化](low.zh-CN.md)。给定 $w$ 位母式，原切口用尽后第一次切到紧邻位置，在一次生长中最晚于 $w-2$ 项可见。这个界只说该类内部切换，不限制多步路径的一切变化。

第二步考察 $\lambda_j=\omega^{\omega^{\omega\cdot j}}$。30 行版中，十位能到 $\lambda_{516}$，但精确表示 $\lambda_{505}$ 要 523 位。详见[递推、明细和复放方法](s5.zh-CN.md)及[原计数串](lambda505.txt)。若只看复制的相邻增量，漏掉的就是这类问题。

**31 行 ZW-Δ0** 只再加一行。空表生长到高 4 及以上时，首线仍无切口，其余全切在同一个位置 0。于是对所有 $j\ge2$，恰好写中 $\lambda_j$ 与达到至少它的最小预算都为 $j+5$ 位，实际式子为 `S5[j+1]`。例如原先的 523 位变为 510 位，原先十位达到的第 516 项变为 521 位。收益是每多一位恰好前进一级，代价是原先特别短的式子也会变长。[切口、全族公式及模拟](delta0.zh-CN.md)给出推导。没有由这个族推断所有更高区间。

## 3　怎样用，能定位多高

脚本可在 NE-Rewritten 中载入，也可用 Node 的 `require`。输入 `TOP`、`S4[3][1][3]`、`1,2,3,3,3,2` 或 `S5[4][1][1][1][1][1][2]`，可切到连线表。最后一个例子的末块，30 行版为 `1,4,7,4,7,4`，31 行版为 `1,4,7,4,4,4`。两版脚本名称和标识不同，可以同时载入。

* [序位与比较](proof.zh-CN.md)给出计数、单步长度、良序及条件强度。采用 ZW-r 原稿的证明论定位时，30 行版的种子 $S_H$ 从 $H=6$ 起对应 $\mathrm{PTO}(Z_{H-4})$。在原斜 BMS 的定位下，$S_6$ 是 BMS 极限。
* [跨任意高度的按位换算](bridge.zh-CN.md)对 ZW-r 与 30 行版成立。任一已知为 $\varepsilon$ 数的 ZW-r 标准计数串，首位 1 后插入 2，再把原余串中大于 1 的数各加一，所得标准式表示同一序数。此法没有判断某一串是否为 $\varepsilon$ 数的功能。
* 在沿用旧强度论证时，两版的总序型均为 $\mathrm{PTO}(Z_\omega)$。31 行版单独的高种子只给出上下界。由旧 ZW-r 直接到本版的逐位等号也尚未建立。若需要按参数输入 $\varepsilon_{\lambda+1}$ 等式子，可用 [ZW-V](../ZW-V/README.zh-CN.md)，它的语法取舍不同。

## 4　复核范围

在本目录运行。Python 3.10 以上，无第三方包。`check_ner.py` 另外需要 Node，Lean 部分需要本机 4.33.1。逐行运行即可，无需同时启动。

```text
python -B -S check_internal.py 10
python -B -S check_examples.py
python -B -S check_zeta.py 10
python -B -S check_bridge.py
python -B -S check_multiples.py
python -B -S check_polynomial_r.py
python -B -S check_omega.py 14
python -B -S check_compact.py
python -B -S check_scale.py
python -B -S check_s5.py
python -B -S check_landmarks.py
python -B -S check_zero.py
python -B -S check_embed.py
python -B -S check_delta.py 14
python -B -S check_delta.py 14 --zero
python -B -S check_delta.py 14 --one
python -B -S check_ner.py 14
python -B -S check_ner.py 14 --zero
python -B -S check_ner.py 14 --one
python -B -S lean/check.py
python -B -S lean/check.py --zero
python -B -S lean/check.py --one
```

30 与 31 行版各在 14 列内重放 223,511 个非空标准串，32 行版为 210,722 个。Python 与独立 JavaScript 还核对连线表、第 3 项及 2,379 条额外路径。第五种子界标逐一重放 $2\le j\le516$。桥接和模拟另见各篇。有限枚举本身不给出无穷等号。

[Lean 入口](lean/Delta.lean)、[31 行版](lean/zero/Delta.lean)和[32 行版](lean/one/Delta.lean)均经 Lean 4.33.1 检查，每份 19 个模块，审计 15 项定理的公理依赖。各自含 4、4、6 个具体数字算例。控制列部分沿用用户原 ZW-r 工程的 11 个模块。新增或改写的 `Delta…` 模块处理带基址的词。`--zero` 替换三个同名文件，`--one` 在它的基础上再换模式和入口。脚本逐个编译，默认使用临时目录。若 Lean 不在系统路径上，可加 `--lean` 和本机编译器路径。

机检覆盖控制良基、标准域、读回、比较唯一性、取项严格性、可达性和不存在无穷下降等性质。序位闭式、宽度换算、强度等号和上下界为数学推导，Python 和网页脚本与 Lean 的一致性只由算例及有限交叉核对支持。

# 什么是一个“denable”的序数记号？

[English](README.md) · [HTML 阅读版](zh-CN.html)

随着 AI 能力的提升，通过枚举证明、编码证明过程等方法，构造一个强度达到 $\mathrm{PTO}(\mathrm{ZFC})$ 甚至 $\mathrm{PTO}(\mathrm{I0})$ 的序数记号，已经几乎没有难度了。

但这类记号的性质往往很差。规则通常极其复杂，展开出来的式子也看不出什么规律。即使是 $\varepsilon_0$ 甚至 $\omega^\omega$ 这样的小序数，往往也很难定位。即便找到了，相应表达式的长度也可能是个天文数字。例如，CTN2 中的 $\omega^\omega$ 就要写 69,593,927 列。这样的记号无论用来理解序数本身，还是用作衡量其他记号的标尺，都没有什么价值。这类记号称为 **Undenable**，大致就是“不可分析”的意思。

即使只用普通的有限 Laver 表，也能构造出强度极高的记号。[LTY₁ 的序型下界](https://github.com/hzyhhzy/laver-table-results/blob/main/lty-i3/README.zh-CN.md)已经超过 $\mathrm{PTO}(\mathrm{ZFC}+\mathrm{I3})$。稍加改造，得到的[偏移拉弗扫描（OLS）](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/README.zh-CN.md)在全停性的证明强度上甚至超过了 $\mathrm{ZFC}+\mathrm{I1}$。这两种构造都属于 Undenable。以 OLS 为例，前三项依次是 $1,2,5$，第四项一旦有值，就已经超过 $q(q(5))$，其中 $q(k)$ 是普通 Laver 表首行周期首次达到 $2^k$ 的最小阶数。  ·  [lty1.py](definitions/lty1.py) · [ols_scan.py](definitions/ols_scan.py) · [ols.py](definitions/ols.py)

但如果要求序数记号的规则简单、展开规律整齐、易于和其他记号建立对应，目前可分析的前沿也只到 $\mathrm{PTO}(Z_3)$ 左右，代表是 [iBLP](https://github.com/hzyhhzy/laver-table-results/tree/main/iblp/030)。再往上的记号往往会出现各种严重妨碍分析的现象。哪些行为会让一个记号变得难以分析，正是本文要讨论的问题。  ·  [iblp.py](definitions/iblp.py)

## 1　基本列型序数记号

从程序设计的角度看，一个基本列型序数记号可以写成一个 `class`。它用有限的式子表示序数，提供四个基本接口。

| 接口 | 做什么 | 一个常见的例子 |
|---|---|---|
| `kind(A)` | 判断是零、后继还是极限 | $\omega+1$ 是后继 |
| `pred(A)` | 后继序数减一 | $(\omega+1)-1=\omega$ |
| `expand(A,n)` | 取极限序数的基本列第 $n$ 项，写作 $A[n]$ | $(\omega^2)[3]=\omega\cdot3$ |
| `limit(n)` | 给出整个记号的极限列第 $n$ 项 | 在只能写出 $\omega^\omega$ 以下序数的记号里，可以取 $\omega^n$ |

指标从 0 算起。基本列的各项严格递增，上确界是原序数。极限列也一样，只是它逼近的是整套记号的上界，未必有一个普通式子表示这个上界。下文偶尔把它写成 `Limit`。

本文着重讨论设计阶段可以通过列表分析观察到的性质，暂不讨论良序证明。

## 2　标准式与展开规则

### 2.1　标准式及其唯一性

从极限列的任意一项出发，经过有限次展开或减一能够得到的式子，称为**标准式**。这里允许零步，因此极限列的各项本身也是标准式。一个式子即使符合书写格式，只要从极限列出发无法到达，就不属于标准式。

在同一套序数记号中，任意两个不同的标准式必须表示不同的序数。

标准式就是标尺上的刻度。若同一个序数占据多个刻度，这套记号就失去了作为标尺的基本资格。

这也会给记号内部的大小比较带来困难。标准式唯一时，判断两个序数是否相等，只需看它们的标准式是否完全相同。若同一个序数有多个标准式，就还需要额外的规则来判断不同的式子是否同值。

### 2.2　推荐按列比较，按前缀展开

对于序数记号，一种常用的设计是序列型记号，把式子写成有限列串，按字典序比较。两个式子的大小由第一对不同的列决定。若一个式子是另一个的真前缀，则较短的式子较小。

与这种比较方式配合的展开规则也很简单。删掉末列得到 $A[0]$，在右边添若干列得到 $A[1]$，继续添加得到 $A[2]$，依此类推。这样 $A[n]$ 总是 $A[n+1]$ 的前缀。从 $A[n+1]$ 出发，反复取第 0 项或减一，删到原来的长度就能回到 $A[n]$。

例如，用 `1` 表示加一，用 `2` 表示加 $\omega$，可以取空串、`2`、`22`、`222`、……作为 $\omega^2$ 的基本列。对 `222` 的末列取第 0 项，得到 `22`。取第 3 项，则得到介于两者之间的 `22111`。  ·  [toy.py](definitions/toy.py)

由此可以看出前缀关系对证明标准式唯一有什么帮助。它首先保证了同一基本列中较大的项能展开到较小的项。若进一步证明在从顶端生成的全体标准式中，字典序较大的式子总能展开到较小的式子，而每一步都严格降低序数，那么任意两个不同的标准式必定代表不同的序数。

标准式唯一是一项基本要求。字典序和前缀关系是便于实现这一要求的两种设计选择，具体记号也可以另取比较和展开规则。例如，[TBMS](definitions/tbms.py) 和 [BTBMS](definitions/btbms.py) 在展开时有时只改写末列，列数保持不变。它们的规则仍能保证同一基本列中较大的项可以展开到较小的项，配合各自的比较规则，同样能保证标准式的唯一性。

## 3　什么叫“denable”

“扽西（Denxi）”是“直觉式分析”的意思。**易于“扽西”的记号称为“denable”**，相应的性质叫 **denability**。Denable 的记号更容易分析规律，与其他记号之间的对照通常也更简单。Undenable 则指记号的行为混乱，难以分析。

对照列表是“扽西”的一种常用方法，可以从两个方向进行。已知一串式子和前几项的值，能否预测后几项的值？反过来，给定一串序数，能否从前几项的写法推算出后几项的标准式？如果同一规律换到更高的起点仍然成立，一张很短的表就能解释一大片序数。

下文用 $\mathrm{PTO}(T)$ 表示理论 $T$ 的证明论序数。不同记号中相同的数字串可能代表不同的序数。

按直觉分析的难易程度，常见的例子大致可以分为四档。

- **完全无法分析**　[LTY](https://github.com/hzyhhzy/laver-table-results/tree/main/lty-i3) 的一次展开就可能涉及超级大数。[CTN2](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/CTN/definition.zh-CN.md) 的表达式极长，光是 $\omega^\omega$ 就要写 69,593,927 列。[DQDN](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/dqdn/README.zh-CN.md) 把达到 $\mathrm{PTO}(Z_\omega)$ 强度所需的证明论构造编码进程序图，连定位常见序数也得分析图的生成过程。  ·  [ctn2.py](definitions/ctn2.py) · [dqdn.py](definitions/dqdn.py)
- **极难分析**　以 [Free-return](definitions/free_return.py)、[WBM](definitions/wbm.py) 系列为代表的一批 $\mathrm{PTO}(Z_\omega)$ 级记号，往往能清楚标出各阶算术的证明论序数，但深入展开后容易遇到强度突变。例如在 [WBM-C](definitions/wbm_c.py) 中，$\lim(\mathrm{BMS})$ 的位置一目了然，$\lim(\mathrm{BMS})^2$ 却很难定位。
- **勉强可以分析**　[PPS](definitions/pps.py) 有层层多出低阶项的“圣诞树”现象。[SRD](definitions/srd.py) 与 BMS 对照时有倍率错位，指标每增加一，所对应的 BMS 种子就增加三行。[iBLP](https://github.com/hzyhhzy/laver-table-results/tree/main/iblp/030) 的一些特殊现象，例如三次增长、指数增长等，在较大的序数处才第一次出现。
- **较易分析**　以 [PrSS](definitions/prss.py)、[LPrSS](definitions/lprss.py)、[BMS](definitions/bms.py)、[Y 序列](definitions/y.py)、BTBMS 等传统记号为主。对照一批相邻的式子，往往就能辨认出某种序数运算，并把规律推广到更高的层级。

下图横轴表示强度，纵轴表示可扽性。越往右，记号的强度越高。越往上，记号越容易分析。

![序数记号的强度与可扽性。PrSS、LPrSS 和 BMS 位于最高一档，LTY 和 CTN2 位于最低一档。](assets/strength.zh-CN.svg)

横轴的 $\mathrm{KP}_\omega+\omega_1$ 表示 $\mathrm{KP}_\omega$ 加上“存在不可数序数”。

## 4　几种典型的“Undenable”现象

### 4.1　定义过于复杂

如果每次展开都要区分许多互不相干的情形，或者一个式子里同时出现许多功能各异的符号，就很难从一组例子中看出共同的规律。把复杂结构藏进整数里也有同样的问题。例如，把一棵带有七八种节点的树编码成一个整数，每次展开都先解码、再编码。这样虽然每列只写一个数，分析时仍然得处理整棵树。

代码行数可以粗略反映定义的复杂程度。排除显示、缓存和输入检查后，核心规则若仍需五十行以上的常规 Python 代码，通常就算偏复杂了。

**[BMS](definitions/bms.py)（Bashicu Matrix System）是定义简洁的典型例子。** 用父列编号表示各个格子，十几行 Python 就能写出完整的展开规则。

```python
def limit(n): return [[], [0] * n]


def expand(A, n):
    if not A or not A[-1]:
        return A[:-1]
    for _ in range(n):
        last = A[-1]
        root = last[-1]
        tail = A[root + 1:]
        head = last[:-1] + A[root][len(last) - 1:]
        copies = [[p + len(tail) if p >= root else p for p in col]
                  for col in tail]
        A = A[:-1] + [head] + copies
    return A[:-1]
```

`limit(n)` 给出极限列第 $n$ 项，`[]` 表示零。列号从 0 开始，每列的父地址列表中每一项对应一行。若末列为空列，删掉它即为减一。否则，末列的最后一个父地址给出复制的根。每轮删去这个地址，用根列的对应部分补齐，再复制根后面的各列，平移其中指向根及其右侧的地址。最后删去临时保留的末列。

### 4.2　大指标突变

一条基本列开头的许多项都遵循同一规律，直到某个较大的指标才出现新结构，这里称为**大指标突变**。有时突变直接表现在式子上，有时只有算出相应的序数才能发现。

**第一种情形，重复多次后，追加的内容突然改变。**

以 [WCSω](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/WCS-omega/definition.zh-CN.md) 为例。从顶端依次取 `[3][2][2]`，得到四列式 `1,2,2,2`，记为 $A$。展开时，前三列 `1,2,2` 始终不变。下表只写接在这三列后面的部分，括号上的幂表示重复次数。  ·  [wcs_omega.py](definitions/wcs_omega.py)

| $n$ | $A[n]$ 的后缀 | 比上一项多出的列 |
|---|---|---|
| 0 | 空 | — |
| 1 | $1$ | `1` |
| 2 | $1,(1,2)$ | `1,2` |
| 3 | $1,(1,2)^2$ | `1,2` |
| $\vdots$ | $\vdots$ | $\vdots$ |
| 15 | $1,(1,2)^{14}$ | `1,2` |
| 16 | $1,(1,2)^{15}$ | `1,2` |
| **17** | $1,(1,2)^{15},1$ | **`1`** |
| 18 | $1,(1,2)^{15},1,1$ | `1` |
| 19 | $1,(1,2)^{15},1,1,1$ | `1` |

从 `[2]` 到 `[16]`，每次都多出一对 `1,2`。从 `[17]` 起，每次只多出一个 `1`，此后再也不会出现新的 `2`。

这个分界点由[返回规则](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/WCS-omega/wcs.py)决定。每轮生长都会写出一个 `1`，只要还有可用的返回方式，就再写一个 `2`。这个四列式恰有 15 种返回方式。把原式里的 `2` 多写几个，分界点就会迅速后移。

| 原式 | 连续追加 `1,2` 的次数 | 从哪一项起只追加 `1` |
|---|---:|---:|
| `1,2,2,2` | 15 | `[17]` |
| `1,2,2,2,2` | 36 | `[38]` |
| `1,2,2,2,2,2` | 70 | `[72]` |
| 一个 `1` 后接十个 `2` | 540 | `[542]` |
| 一个 `1` 后接二十个 `2` | 4,180 | `[4182]` |

最后这个例子只用 21 列就能写出。即使把它的基本列列出四千项，仍然看不出后面会变成连续的 `1`。

**第二种情形，式子始终按同一规律延长，所表示的序数却突然跳变。**

以 [GWC-P](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/02-gwc/GWC-P/前九项.zh-CN.md) 为例，展开 `1,3,4`，每一步都只在 `1,3,3,4,5,6,…` 的末尾多写一个数。把第 $n$ 项的值写成 $\varepsilon_{\lim(\mathrm{BMS})+\omega^{\omega^{a_n}}}$，单独列出发生变化的 $a_n$。  ·  [gwc_p.py](definitions/gwc_p.py)

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|
| $a_n$ | $1$ | $\omega$ | $\omega^2$ | $\omega^3$ | $\omega^4$ | $\omega^\omega$ | $\omega^{\omega^2}$ |

按前五个值外推，第 8 项应为 $\omega^5$。实际却是 $\omega^\omega$，恰好等于按原规律继续下去所能达到的极限。规则里没有为 8 设置特例，只是到第 8 项时，第 4 层才第一次能跨到第 6 层。**即使所有指标都使用同一条规则，某种结构也可能要到很晚才第一次出现。**

### 4.3　单次展开的计算量不可控

在 [LTY₁（Laver Table Yarn）](https://arxiv.org/abs/2501.06733) 中，一个点写成一对数，可以等值换到下一行。换行映射由 Laver 表给出。由此可以定义一种很简洁的基本列。取第 $n$ 项时，先等值换 $n+1$ 行，再把目标行的下标减一。

仅取 $\omega=(1,0)$，就已经出现了计算上的困难。

| 换到第几行 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|
| $\omega$ 在那一行的下标 | $1$ | $2$ | $4$ | $q(5)-1$ |
| 下标减一后，得到的有限序数 | $0$ | $1$ | $3$ | $q(5)-2$ |

$q(5)$ 是使大小为 $2^k$ 的普通 Laver 表首行周期达到 32 的最小 $k$。按[最小见证下界](https://github.com/hzyhhzy/laver-table-results/blob/main/two-huge/README.zh-CN.md)衡量，$q(5)$ 甚至是一个超越 $\mathrm{PTO}(\mathrm{ZFC}+\text{2-huge})$ 级别的超级大数。因此，即使表中各项全是有限序数，第四个数也已经大到无法直接写出。

这个数可以用 `q(5)−2` 表示，再减一也只需写成 `q(5)−3`。困难出现在比较两个由不同途径得到的符号表达式时。若缺少直接比较的规则，仍可能需要计算其中的巨大数值。这里的问题出在基本列的选取上，LTY₁ 的序和换行映射本身并不限定这种取法。

从列表分析的需要出发，单次展开的时间和结果长度通常以指数级作为可以接受的上限。这里按原式的书写长度和指标 $n$ 本身衡量规模。短式子取到 `[5]` 增加几十列，仍可逐列对照。若取到 `[3]` 就需要处理 $q(5)$ 量级的数，后续规律很难靠列表发现。

### 4.4　难以定位常见序数和低阶运算

[CTN2（现名 CTN）](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/CTN/definition.zh-CN.md) 的最大良序初段的序型是 $\omega_1^{\mathrm{CK}}$，也就是说，每个可计算序数在其中都有一个位置。仅看几个远小于 $\varepsilon_0$ 的序数，就能看出用这套记号做分析有多困难。

| 序数 | CTN2 标准式的原始列数 |
|---|---:|
| $\omega$ | 2 |
| $\omega^2$ | 32 |
| $\omega^3$ | 56 |
| $\omega^\omega$ | 69,593,927 |
| $(\omega^\omega)^2=\omega^{\omega\cdot2}$ | 362,643,173,582,723 |

从 [$\omega^\omega$](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/CTN/omega-omega.zh-CN.md) 到它的平方，表达式的长度增加到原来的五百多万倍。更重要的是，**凡是表示 $\omega^{\omega\cdot2}$ 或更大序数的 CTN2 标准式，都至少有 357,982,768,493,230 列**。这个下界来自这些式子共有的一段极长的前缀。即使换一个更大的端点，也绕不开这几百万亿列。因此，要靠列出式子、对照基本列来分析 $\omega^\omega$ 以上的序数，CTN2 几乎帮不上忙。

另一种困难是，大的端点很容易找到，端点之间的加法、乘法和乘方却很难辨认。以 [Y 序列](https://github.com/hypcos/notation-explorer/blob/master/1-Y.js) 和 [WBM-C](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/WBM-C/definition.zh-CN.md) 为例，两者都用 `1,3` 表示 $\lim(\mathrm{BMS})$。在 WBM-C 中，[$(1,4)=\mathrm{PTO}(Z_3)$](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/README.zh-CN.md)。下表中的 $(1,4)[5]$ 和 $(1,4)[9]$ 就是它的基本列第 5 项和第 9 项。

| 序数或运算 | Y 序列 | WBM-C |
|---|---|---|
| $\lim(\mathrm{BMS})$ | `1,3` | `1,3` |
| $\lim(\mathrm{BMS})^2$ | `1,3,2,5` | $\bigl[(1,4)[5],\, (1,4)[9]\bigr)$ |
| $\lim(\mathrm{BMS})^3$ | `1,3,2,5,2,5` | $\bigl((1,4)[5],\, (1,4)[9]\bigr)$ |
| 加法 | 以 `1` 分隔加数 | 以 `1` 分段，按序数加法合并 |
| 右乘 $\omega$ | 在单段末尾添 `2` | 在单段末尾添 `2` |
| 右乘 $\lim(\mathrm{BMS})$ | 在上述各次幂末尾添 `2,5` | 尚未找到统一写法 |

Y 序列里，`1` 标出一个新加数的起点。例如 `1,3,1,3` 表示两份 $\lim(\mathrm{BMS})$ 相加。在 `1,3` 后面添一个 `2`，得到的 `1,3,2` 展开后依次是一份、两份、三份、…… `1,3` 相加，取极限便得到 $\lim(\mathrm{BMS})\cdot\omega$。

再看平方和立方。Y 序列中，`1,3` 的基本列依次是 `1`、`1,2`、`1,2,4`、`1,2,4,8`、……。在 `1,3` 后面添上 `2,5`，展开所得的式子依次是

```text
1,3,2
1,3,2,4
1,3,2,4,8
1,3,2,4,8,16
…
```

把原来每项开头的 `1` 换成一整份 `1,3`，略去首项，就得到了这条新基本列。对应的序数也逐项左乘了 $\lim(\mathrm{BMS})$，取极限便得到平方。同样的办法再用一次就得到立方。

WBM-C 中，`1,3,2,5` 甚至不是标准式。虽然各阶算术的证明论序数都很容易定位，$\lim(\mathrm{BMS})$ 的平方和立方却都只找到了上下界。[第 5 项](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/fifth-square.zh-CN.md) $(1,4)[5]$ 即 `1,3,4,8,16,32`，它不超过平方。另一方面，[TBMS 能容纳 $\lim(\mathrm{BMS})$ 的任意有限次幂](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/tbms-band.zh-CN.md)，而[第 9 项](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/01-matrices/locations/fixed-relation.zh-CN.md)已经满足

$$
(1,4)[9]>\lim(\mathrm{RPD})>\lim(\mathrm{SRD})>\lim(\mathrm{TBMS}).
$$

[RPD 的 Python 定义](definitions/rpd.py)

### 4.5　圣诞树

有时，一套记号的基本列能和另一套记号中的熟悉结构对应起来，但每层都附带一些额外的项，或是两边的层级总有错位。这类现象形象地称为“圣诞树”。

**每一层都多出低阶项。** 在 [PPS](https://wiki.googology.top/index.php/PPS) 中，$\varepsilon_0$ 写成 `0,1,0,2,0,3`。按原规则展开，结合 [PPS 的序数对照表](https://wiki.googology.top/index.php/PPS%E5%88%86%E6%9E%90Part1)，得到以下基本列。

| $n$ | $\varepsilon_0[n]$ 的 PPS 式子 | 对应的序数 |
|---|---|---|
| 0 | `0,1,0,2,0` | $\omega^{\omega\cdot2}+1$ |
| 1 | `0,1,0,2,0,0,2,0` | $\omega^{\omega^{\omega+1}}+1$ |
| 2 | `0,1,0,2,0,0,2,0,0,2,0` | $\omega^{\omega^{\omega^{\omega+1}+1}}+1$ |
| 3 | `0,1,0,2,0,0,2,0,0,2,0,0,2,0` | $\omega^{\omega^{\omega^{\omega^{\omega+1}+1}+1}}+1$ |

常见的 $\varepsilon_0$ 基本列只需一层层搭起 $\omega$ 的幂塔。PPS 的式子看起来也很整齐，每次只添 `0,2,0` 三项。译成幂塔后却能看到，除了最外面的 $+1$，每加高一层，指数内部也会多挂一个 $+1$。即使把每项都减一，里面的这些 $+1$ 仍然保留。

**基本列的步幅与层级错位。** 在 [SRD（隐根版 SRPD）](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/notations/SRPD/definition.zh-CN.md) 中，`1,2,4,2` 恰好是 $\lim(\mathrm{BMS})$。记 $S_h$ 为左列全 0、右列全 1 的 $h$ 行 BMS 矩阵。将两条从 $S_2$ 起步的基本列并排列出，就能看出步幅的差别。

| $n$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| BMS 逐次增加一行 | $S_2$ | $S_3$ | $S_4$ | $S_5$ | $S_6$ |
| SRD 的 `1,2,4,2` | $S_2$ | $S_5$ | $S_8$ | $S_{11}$ | $S_{14}$ |

SRD 的基本列每向前走一步，BMS 矩阵就增加三行。两条基本列的极限相同，SRD 的第 $n$ 项却对应 $S_{3n+2}$，每次都跳过中间两个层级。

### 4.6　基本列的强度分布

序数之间没有适合这里的统一距离尺度。判断基本列的强度分布是否均匀，可以考察每次重复同一种操作时，能否相应地多解释一层同类的数学结构。

一行 BMS 的极限是 $\varepsilon_0$。从两行起，[有限行的对应](https://github.com/hzyhhzy/proof-theoretic-ordinal-results/blob/main/bms-bounds/PROOF.md)呈现出以下规律。

| 允许的行数 | 这一段的极限 |
|---|---|
| 2 | $\mathrm{PTO}(\Pi^1_1\text{-}\mathrm{CA}_0)$ |
| 3 | $\mathrm{PTO}(\Pi^1_2\text{-}\mathrm{CA}_0)$ |
| 4 | $\mathrm{PTO}(\Pi^1_3\text{-}\mathrm{CA}_0)$ |
| $n+1$ | $\mathrm{PTO}(\Pi^1_n\text{-}\mathrm{CA}_0)$，$n\ge1$ |

每增加一行，右侧概括公理的下标就增加一。放开有限行数的限制，得到的正是 [$\mathrm{PTO}(Z_2)$](https://github.com/apgoucher/z2_eq_bm4)。

**[ZW-r](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/03-compact/ZW-h/regular/README.zh-CN.md) 的极限列则提供了一个反例。**  ·  [zw_r.py](definitions/zw_r.py)

| 式子 | 序数 |
|---|---|
| `1` | $1$ |
| `1,2` | $\omega$ |
| `1,2,3` | $\omega^\omega$ |
| `1,2,3,4` | $\omega^{\omega^\omega}$ |
| `1,2,3,4,5` | $\mathrm{PTO}(Z_2)$ |
| `1,2,3,4,5,6` | $\mathrm{PTO}(Z_3)$ |
| `1,2,3,4,5,6,7` | $\mathrm{PTO}(Z_4)$ |
| $\cdots$ | $\cdots$ |

前四项每次都给幂塔增加一层。沿用这个规律，无论再添多少层，只要层数有限，结果都小于 $\varepsilon_0$。实际的第五项却已经越过所有有限行的 BMS，达到 $\mathrm{PTO}(Z_2)$。此后每项又恰好提高一阶，直到 $\mathrm{PTO}(Z_\omega)$。两段各自都很整齐，强度的突变集中在第四项和第五项之间。

**只看头几层，强度突变很容易被掩盖。** 例如，可以刻意把极限列的前两层排成一张整齐的表。[GWC](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/02-gwc/GWC/README.zh-CN.md)（[gwc.py](definitions/gwc.py)）就做到了

$$
\bigl|\mathrm{Limit}[d+2][r+2]\bigr|
=\mathrm{PTO}(\Pi^d_r\text{-}\mathrm{CA}_0),\qquad d,r\ge1.
$$

横着读，概括公理的下标逐次加一。竖着读，上标逐次加一。但即使从第三层起，某条基本列要到第一万项才突然跳变，上面这张表也会一格不差。强行对齐几个显眼的端点，能把问题藏到表格以外，却解决不了端点之间的强度分布问题。

[Free Return](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/zw-design/07-related/bb-zw/FGH.zh-CN.md) 的顶端达到 $\mathrm{PTO}(Z_\omega)$，可在最小的极限序数 $\omega$ 处，就已经很难猜出基本列的下一项。按原稿的取法，从 $n=1$ 起有

$$
\omega[1]=1,\quad \omega[2]=2,\quad \omega[3]=4,\quad
\omega[4]=13,\quad \omega[5]=162.
$$

每往后取一项，就多算一棵子树的全部节点。前五棵子树分别有 $1,1,2,9,149$ 个节点。只看顶端对应哪一阶算术，很难想到连列举自然数都会遇到这样的数列。

**还有一种检查深层突变的办法。** 在 BO（Bachmann–Howard 序数）以上，可以考察同一端点的慢增长层级（SGH）能否追平快速增长层级（FGH），即 *catching*。这里允许把 SGH 的输入放大到原来的常数倍，再加一个常数。

计算 SGH 时，从头到尾用同一个 $n$ 取基本列，遇到后继就减一，最后统计减一的次数。FGH 遇到后继时会反复迭代前一级函数，后一次迭代拿到的输入可能已经远大于 $n$。假如越往深处展开，越要用很大的指标才能碰到强度突变，FGH 就有机会跨过这些分界点，SGH 却可能一直停留在分界点以前。因此，在一个很高的端点上，如果 SGH 始终追不上 FGH，就值得往基本列深处找一找，看看哪些结构要到大指标时才会出现。

### 4.7　把公理体系强行写成序数记号

正如引言所说，对于几乎任何一个常见的公理体系，通过枚举证明等办法，都很容易把它的证明论序数强行写成一套记号。但这样构造出来的记号，几乎不可避免地会出现前面提到的种种严重问题。

以 [DQDN](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/dqdn/README.zh-CN.md) 为例。它的极限至少达到 $\mathrm{PTO}(Z_\omega)$。单看极限列，第一项 `Limit[1]` 就是 $\varepsilon_0$，第二项 `Limit[2]` 已经不小于 $\lim(\mathrm{BMS})$。那么，从 $\varepsilon_0$ 走向 $\lim(\mathrm{BMS})$ 的路上，最熟悉的几个序数分别在哪里？

翻开 [DQDN 的序数对照表](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/main/research/dqdn/small-ordinals.zh-CN.md)，`Limit[2]` 的前三个正指标项依次是 $\varepsilon_0+\omega$、$\varepsilon_0+\omega\cdot2$、$\varepsilon_0+\omega\cdot3$。到了第 53 项，仍然只有 $\varepsilon_0+\omega^{34}+\omega^{17}$。再往前走一步，突然就到了 $\varepsilon_0+\omega^{\omega+27}$。

再试着找一个常用的端点 $\Gamma_0$。经过一番推导，可以证明 `Limit[2][884]` 已经超过了 $\Gamma_0$。至于**哪个标准式恰好等于 $\Gamma_0$**，这份定位稿依然没有给出答案。

## 5　结语

希望大家在设计序数记号时，也能充分考虑这些问题，设计出既显著超过 $\mathrm{PTO}(Z_2)$ 甚至 $\mathrm{PTO}(Z_3)$，又像 BMS 那样容易看出规律、方便用作标尺的记号。

不过，超过 $\mathrm{PTO}(Z_2)$ 以后，序数结构本身或许就已经复杂到无法兼顾所有的 denability 准则。也许无论怎样改进规则，离 $\mathrm{PTO}(Z_2)$ 越远，记号的行为就越混乱。

**如何设计一个超过 $\mathrm{PTO}(Z_3)$ 的 denable 记号，乃至这样的记号是否存在，是 googology 今后值得重点研究的方向。**

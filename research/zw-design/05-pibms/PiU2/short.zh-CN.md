# Π-U II　短规则

[完整 Python，含空行 30 行](rule.py)　·　[本版 NER](PiU2.ne-rewritten.js)　·　[与初版及 III 对照](../PiU3/README.zh-CN.md)

## 写法

一张表可以放记录，也可以放括号 $\langle S\rangle$，括号内仍是一张表。表的第 $i$ 子记作 $S_i$，从 0 数。取子时只展开最右边能动的一项，左边照旧，右边丢掉。全不能动才没有孩子。空表是一个可以存在的结果。

**括号**永远能动，换成
$$
                \langle S_0\rangle\cdots\langle S_i\rangle .
$$
不存在的孩子一律略过。

**记录**写作 $(g,V,W)$。$V$ 是位置表，位置为 $\pm1,\pm2$。$W$ 中每条线 $(y,s,f)$ 指向一个旧记录 $y=(b,P,J)$，$s$ 是 0 到 3，$f$ 把 $P$ 的位置保绝对值单射到 $V$。并排表示拼接。位置从 0 数。

## 记录只做两件事

**$g>0$，生长。** 换成 $Y_i$ 一项，其中
$$
 Y_0=(g-1,V,W),\qquad
 Y_{j+1}=(g-1,V[1,2],W[(Y_j,3,\mathrm{id})]).
$$
恒等映射只取来源已有的位置。

**$g=0$，返回。** 从新到旧扫线。对每根线按下面顺序列出可用的 $(y,a,M)$。

* $s>0$ 时列 $(y,s,f)$。
* 若 $b>0,\ s<3$，每个两头都为正的位置 $j$ 再列一个 $(y,3,M)$。依 $j$ 递增的顺序。$M(t)$ 在 $t<j$ 时取 $t$，否则在 $|P_t|<P_j$ 时取 $f(t)$，其余不配。

没有选项就不能动。第一个选项的来源记作 $p$，令 $C=[p]$。其余选项只向 $b>0$ 的记录传参。**经过哪一根线，就只带其余的线。** 第 $r$ 根线的选项使用删去第 $r$ 项后的表 $W_{\ne r}$。以 $u$ 表示 $M$ 的逆，未配到的 $t$ 取 $u(t)=|P|+t$。把
$$
 \left(b,\ P(-|V|),\
 J[(z,\min(c,a-1),u\circ h):(z,c,h)\in W_{\ne r}]\right)
$$
插入 $C$。$-|V|$ 表示逐个取负绝对值。$a=1$ 插左端，$a>1$ 插右端。最后换成
$$
                     p\ \langle C_1\rangle\cdots\langle C_i\rangle .
$$
和普通括号一样总共留 $i+1$ 个位置，这里首位由 $p$ 占用。

## 读成序数

零是空表。$\mathrm{TOP}[0]=0$，$\mathrm{TOP}[n+1]=\langle[(n,[],[])]\rangle$。只取有限步后代。普通非空式只有最外一排括号。$[0]$ 删去末括号，$[n]$ 在 $n>0$ 时取整表的第 $n-1$ 子。零的每项为零。

每个外括号记一位数。对其**内部**连续取第 0 子，直到不能再取，记步数加一。按所得数字串的字典序比较。

| 计数 | 位置 | 前几个正项 |
|---|---|---|
| `1` | $1$ | $0,0,0,\ldots$ |
| `1,2` | $\omega$ | $2,3,4,\ldots$ |
| `1,2,3` | $\omega^\omega$ | $\omega\cdot2,\omega^2,\omega^3,\ldots$ |
| `2` | $\varepsilon_0$ | $1,\omega,\omega^\omega,\omega^{\omega^\omega},\ldots$ |
| `2,3,4` | $\varepsilon_1$ | $e(\varepsilon_0\cdot2)\cdot2,e^4(\varepsilon_0\cdot2),e^5(\varepsilon_0\cdot2),\ldots$ |
| `2,4` | $\varepsilon_\omega$ | $e(\varepsilon_0\cdot2),\varepsilon_1,\varepsilon_2,\ldots$ |
| `2,4,6` | $\varepsilon_{\omega^2}$ | $e(\varepsilon_\omega\cdot2),\varepsilon_{\omega\cdot2},\varepsilon_{\omega\cdot3},\ldots$ |
| `3` | $\varepsilon_{\omega^\omega}$ | $\varepsilon_0,\varepsilon_\omega,\varepsilon_{\omega^2},\varepsilon_{\omega^3},\ldots$ |

$e(t)=\omega^t$，$e^k$ 表示迭代。例子里计数是一串数字，右边用序数写。`2[5]` 的计数就是 `1,2,3,4,5`。

# $Z_\omega$ 序数记号设计记录 · [English](README.md)

2026 年 12 月 12 日至 15 日 · GPT-6.3 Astra · [会话与资料范围](sources.zh-CN.md) · [各版文件索引](browse.zh-CN.md)

这里记录两条相互影响的探索。一条把足以达到 $\mathrm{PTO}(Z_\omega)$ 的规则尽量缩短。另一条从基本列出发，要求短式子落在容易辨认的位置，每次复制的强度又能接上前一份。前者有多套纸面推导，后者仍有反例和悬案。

| 想看什么 | 从这里开始 |
|---|---|
| 最短的例子 | [自由返回树的 11 行 Python](07-related/free-return/children.py) · [按高度定标](07-related/free-return/exact.zh-CN.md) · [BB 构造取各高度的并](07-related/bb-zw/FGH.zh-CN.md) |
| 直接展开数字串 | [ZW-h，16 行](03-compact/ZW-h/README.zh-CN.md) · [ZW-r，17 行](03-compact/ZW-h/regular/README.zh-CN.md) · [同一个数字串的不同序位](03-compact/ZW-h/S4.zh-CN.md) |
| 为什么不断改规则 | [路线与中间结论](history.zh-CN.md) · [怎样算整齐](criteria.md) · [可重放的反例和容易误判的现象](cases.zh-CN.md) |
| 两版 Π-U 如何区分 | [三版对照与核查](05-pibms/PiU3/README.zh-CN.md) · [Π-U II NER](05-pibms/PiU2/PiU2.ne-rewritten.js) · [Π-U III NER](05-pibms/PiU3/PiU3.ne-rewritten.js) |
| Fold-P4 暂停在哪一步 | [Fold-P4 与常用节点](06-fold/Fold-P4/README.zh-CN.md) · [NER 脚本](06-fold/Fold-P4/Fold-P4.ne-rewritten.js) · [很长的 12 和 122222 重复](06-fold/Fold-P4/repetition.zh-CN.md) |
| 曾舍弃哪些写法 | [GWC 旁支](02-gwc/experiments/README.zh-CN.md) · [尚未定名的规则草稿](08-drafts/README.zh-CN.md) |

## 11 行规则如何给出记号

从空表和高度 $H$ 出发。[`children(h, A)`](07-related/free-return/children.py) 依次产生所有允许的返回，若 $h>0$，再产生无穷多个生长孩子。用有限的孩子编号串记录一条路径。两个编号串在首次分歧处按编号比较，若一条延长了另一条，则长的在前。这样每个节点都排在自己的所有后代之后。

[自由返回树原稿](07-related/free-return/README.zh-CN.md)固定 $H=4$ 举例。按[精确序型稿](07-related/free-return/exact.zh-CN.md)，$H\ge3$ 时，去掉空路径的序型为 $\mathrm{PTO}(Z_{H-1})$，保留根则再加 1。高度 $H$ 的空表根是高度 $H+1$ 的第一个孩子，各棵全树于是成为相继的初段。[取并](07-related/bb-zw/FGH.zh-CN.md)后得到

$$
\sup_{H\ge3}\bigl(\mathrm{PTO}(Z_{H-1})+1\bigr)=\mathrm{PTO}(Z_\omega).
$$

11 行只计枚举孩子的函数。路径次序、在树上取基本列的方法、[13 行数值递归](07-related/free-return/free.py)以及忙碌海狸构造各有自己的定义。

## 读原稿时

- 这里的 $Z_m$ 沿用项目的有限阶算术约定，$Z_\omega$ 取各有限阶之并。同一串计数在不同版本中可以有不同的序位，甚至有不同的合法性。
- **纸面推导**按原稿所列前提阅读。**形式化**只限各 Lean 文件中的定理。例如 [ZW-r 的 Lean 稿](03-compact/ZW-h/regular/lean/README.zh-CN.md)证明可达普通串的良序性，逐层精确序型另见上下界手稿。**有限核查**只覆盖记录的输入。
- 还收录强度较低的对照、未定标的候选和失败稿。各版原稿里的“当前”“下一版”均相对写作时而言。已知的修订和撤回集中在[路线](history.zh-CN.md)和[反例](cases.zh-CN.md)里。

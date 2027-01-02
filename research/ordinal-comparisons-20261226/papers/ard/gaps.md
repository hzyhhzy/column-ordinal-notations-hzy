# 原版 iBLP 中可见点上跨过隐藏行的附件

沿用 [B-powers.md](B-powers.md) 的普通 $\Gamma$ 和良基部分 $G$。下面是另一条纸面引理。它解释了 V 行后的拼接为什么不能仅由 V 所属 H 行的标记自动得到，也给出能直接处理的更大一类附件。

记 $S$ 有 $N$ 行，取 $0\le z\le N$。记
$$
 S\odot_z Y=S\ \text{后接由 }\quad 0\mapsto z,\quad i>0\mapsto N+i\quad
 \text{作用在 }Y\text{ 上的行串}.
$$
步长不变，星号按同一映射移动。这里允许 $S$ 在 $z$ 以后有任意多条旧行。所有出现的整图和附件照旧假定可达。

**引理。** 若 $S$ 有一份标记 $s$ 满足 $\operatorname{Clear}(s)$，最后一个可见点 $z$ 冷，且 $Y\in G$，则 $S\odot_z Y$ 在 $G$ 中。更强地，它在保持 $s$ 的整条可见路、所有字段、不另加可见点时仍满足 $\operatorname{Clear}$。

**证明。** 先说明增加隐藏附件对试验的影响。原有的全部边、热链、出口和所用行均不变。新行若引用 $S$ 中的点，只可能引用 $z$。因而 [Route、Covers](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelA/Route.lean) 及 [Live](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelA/Reach.lean) 成立。取规范表，保持标记即可。

任一合格询问的切点 $P$ 可见，故 $P\le z$。在原来的 $s$ 上，它仍是同一询问。因为 [Gate](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelA/Gate.lean) 的物理子图要求取前缀仍成立，低侧、供应和标记条件所用的点又都没有变。取原应答 $t$，底图为 $T$。其末点是 $\phi(z)$，这是冷点的宽度为零以及 [Track.tip](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/PanelA/Replies.lean) 的直接结果。真实应答的整张物理图恰为
$$
 T\odot_{\phi(z)}Y. \tag{1}
$$
核对 (1) 时要保留 $z$ 和 $N$ 之间的间隙。裸复制时所有新点连同 $z$ 都在高区。每个星号的追溯只访问严格大于所配点的位置，因此路径留在附件的正号点中，原星号全部保留。扫完 $S$ 的像时，续行中所有正号点平移到 $|T|+i$，原局部 0 的像则单独取 $\phi(z)$。若前面扩张了含 $z$ 的行族，仍应取族底；此处该族只有一行。按附件的行号归纳，星号路径中最后读取的记录来自附件内更早的正号行，因而为空。步长为 1 时不作中央补全，步长大于 1 时中央点是正号点，已移到 $|T|+i$，其父就是本行切点的像。因此每行都无新补全，且写入空记录。用到的路径正性同 [Marks.last_pos](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Marks.lean)。这就逐行给出 (1)。给 $t$ 换上该物理全表后，原回复的低、高手续仍逐点成立。

现在按 $r(Y)$ 归纳，先对本级全部 $s$ 证明 $S\odot_zY\in G$，再证标记结论。

* 空附件直接成立。
* 附件末行的局部切点为正时，所有后继均为 $S\odot_z Y[n]$。这是 [Link.op_eq](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Scan.lean)，将其基点取成 $z$。由 $r(Y[n])<r(Y)$，归纳给出每个后继属于 $G$。
* 局部切点为 0 时，由标准行形，末行是 $(0,|Y|)/1$。先接 $Y^-=Y[0]$，按归纳已得末点仍为 $z$ 的 $\operatorname{Clear}$。在该标记上直接应用 [Clear.two](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiRowsRead.lean)，所得正是 $S\odot_z Y\in G$。这里 $z>0$ 时实际末行是 $(z,N+|Y|)/1$，它可复制整个间隙。此步使用两点行的试验结论，不能把整个后继误判为仅删除末行。

同级所有底图都在 $G$ 后，由 (1) 得到相同附件的封闭类，故 [MultiInvariant](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiInvariant.lean) 给出本级的 $\operatorname{Clear}$。证毕。

**推论。** 若 $z$ 在 $s$ 的可见路上任一处，可先用 [Clear.erase_at](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/MultiShrink.lean) 取到 $z$ 的冷截断，再用引理。这里裁的是标记，整张 $S$ 不丢行。于是可按不增次序在原可见点上接任意有限个已有 $G$ 附件。例如在 [B-powers.md](B-powers.md) 第 6 节的 $E^\circ$ 上，能依次在 $h,p,a$ 接根。这条推论不自动覆盖隐藏的 $v_i$。若要对 $v_i$ 应用引理，仍需一份使它可见的有效标记。

**有限复核。** 在工作区执行 `python -B papers/ard/gaps.py`。脚本用 [原版解释器](https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/iblp/code/iblp_original.py) 检查 [192 笔正局部切割和 768 个试验搬运块](gaps-results.json)，后者覆盖 23,316 条附件行及 30,336 处星号。测试组合是刻意搭出的局部几何，未逐个断定它们有标准操作地址。

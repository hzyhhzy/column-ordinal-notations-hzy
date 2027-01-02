# 在严格价格表上执行 WeakTR 的上界证明

**纸面定理。** 令 $B=Y(1,3,4,2,5,8,10,4,9,14,17,10)$，$W^-$ 是 Phyrion1343 的 `Source.theory false`。则

$$
 |W^-|_{\rm WO}\le \sup_m J_m.
$$
结合 [SRD 与 $J_m$ 的双向模拟](reflection.md)、[两种弱理论的 WO 桥接](../iblp/weak-bridge.md) 和 [WeakTR.theta_exact](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR.lean)，得到

$$
 \boxed{\displaystyle \lim(\mathrm{SRD})=\sup_m J_m=|W_0|_{\rm WO}
       =|W^-|_{\rm WO}=\rho_Y(B).}
$$
这里比较严格位置。末位 9 的词与具体 SRD 项还须单独比较。

## 1　证明的复用范围

沿用 [WeakTR 的证明说明](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/verification/WeakTR.md) 和 [同版源码目录](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR)，下文模块名均指该目录。核心是让已有的证明解释在不同的有限对象上运行。原 `no_choice_upper` 的结论只给 $Y$ 的上界，不能直接拿它得出本定理。

具体复用方式是保留 `Source`、`ExactBook` 等逻辑和语法模块，沿 `WeakUpper` 的导入图回溯到 `World`。用下文给出的表、映射及操作代替 `Readout` 与 `SupplyLine` 下方的 Y 几何，保留 `Price`、`SupplyLine` 的定价和储备递推。再把 `World` 以上的推导逐条解释在此模型中。要改的推导集中在 `Landing`、`Separator`、`Span`、`Lanes`、`Layout` 及初始供给和最终读出。逐项列在下文。其余推导只依赖这些接口。此为数学移植，未用 Lean 编译适配层。[核对脚本](audit.py) 输出相应的源码依赖和使用点，不代替类型检查。

这样做的实质困难是旧价格为 $x$ 的边从 $x$ 复制到 $x+\delta$ 后，其价格仍只有 $x$。所以不能直接把“全部行可用”解释成“价格恰好达到物理列号”，也不能指望原有的所有高度等式保真。我们把低层连通和真正用于支付的高层边分开。

## 2　底层数据

采用 [reflection.md 第 1 节](reflection.md) 的价格表，状态只取从某个 $K_m$ 可达的非空表，末点记 $t$。秩取 `Relax.step 1` 的良基秩。`StrictDescent` 解释成非空有限轮下降。允许的零宽截短在计算秩时仍保留。`World.known`、`Win`、`ask`、`Win.back` 照用。后两条只用严格下降降低秩。

* $h(x)=x$，`top` 恒为 1，`anc i x y` 是 $E_i(x,y)$，`full x y` 是 $E_{13}(x,y)$。它自动推出 $13<x<y$。`Fixes n` 是前 $n$ 个点和其间的价格不变。
* `Carry n f` 要求 $f$ 全局严格递增，将前 $n$ 点送入新表，保留它们之间的每条 $E_i(x,y)$，并保留一切带偏移的要求
$$
  E_{a+d}(x,y)\Longrightarrow E_{f(a)+d}(f(x),f(y)),
       \qquad a<x<y<n,\ d\ge0 .
$$
  后一条给 `toll`，前一条给 `link` 和 `allRows`。`room` 和 `taller` 只用严格单调性。可截短、复合，固定前缀上可用恒等映射。`Image`、`Future` 的已知集和秩条件完全沿用 `World`。
* $F$ 为一次准备的旧点映射。它满足 `Carry`，因为旧点间的价格 $M$ 换成 $L(M)$。若 $a<c$，所需偏移价不变。若 $a\ge c$，原价 $M>a+d\ge c$，必增加整个移距。$F$ 的任意初段在裁去后段后仍可使用。

在同一行上的传递、`heads`、`extend` 直接来自森林律。若 $E_{13}(a,y)$、$E_j(x,y)$、$j>h(a)$，则 $a<x$，由森林律得 $E_{13}(a,x)$，这就是 `full_before`。若 $E_{13}(a,x)$ 且 $E_j(x,y)$、$j\ge h(a)$，则 $j\ge13$，也就有 $E_{13}(a,y)$。因此 `Price.At.before`、`At.extend` 所需推论仍成立。

`Price` 由常数、租用点 $a$ 的高度、取最大和加一构成。`At x` 要求所有租用点与 $x$ 有 `full` 边。`Owes x y` 再要求实际费用行 $E_{\mathrm{cost}}(x,y)$。搬运时常数用 `link`，租用点加偏移用 `toll`，取最大时挑搬运后费用较大的一支即可。其余 `Price`、`SupplyLine`、`Reserve` 的加价、减价、保留证明都不要求 `full` 本身可以付 $h(a)$。公共低行用 13 是因为 `OpenGate.firstTest` 要在该行支付，且向每个新点传入所有严格低于 13 的旧边。

## 3　按末点进行的分裂与批量供给

以下所有准备都取 $u=t$。给 $E_k(c,t)$ 和 $c\le y<t$，做一次准备，保留到 $F(y)$ 为止。因为 $F(y)<F(t)$，这是一轮。它给 `Split` 的全部必要结论：

* 旧 $t$ 以前逐项固定，$F$ 在 $c$ 之前为恒等，$F(c)=t$，新末点 $F(y)$。旧 $0,\ldots,y$ 有 `Carry`。
* 旧 $E_i(x,t)$、$i<k$ 给出 $E_i(x,F(c))$。当 $x\ge c$ 时用接缝公式。当 $x<c$ 时，先经森林律得 $E_i(x,c)$。

取 $y=c$、$k>0$ 就是 `Door`，将 $c$ 定向到新末点，前面的点不动。`Post.atSplit`、`Landing.door` 只用这些性质。

给 $N>0$，在同一轮内按旧点像依次重复准备 $N$ 次，始终付同一 $k$。旧边价格不减，故每次都可付。令 $q_j=c+j(t-c)$，$0\le j\le N$。最后裁到 $q_N$。这给 `Batch`，其中 $q_0=c,\ q_1=t$，所有 $j>0$ 均在旧末点或其后。

1. 每个相邻 $q_j\to q_{j+1}$ 有所有 $i<k$ 的边，传递给出 `route`。每个旧 $E_i(x,t)$、$i<k$ 先到 $q_1$，再到所有后续点。
2. 每个旧 $E_i(x,c)$ 均通到所有 $q_j$，不限制 $i<k$。这是每步外部前缀到 $c$ 的旧点像，给 `stored`。原先 $t$ 以前固定，`heads` 由 `top` 恒定给出。
3. 本解释中 $h(q_j)$ 随 $j$ 增大。原 `Batch.heights` 的等高式不需要，也不保留。`SupplyLine`、`Reserve.space`、`Release` 均只用前两条。下文的 `launch` 直接证明新点高度大于 13。

`Landing` 的定义不变，特别是它承诺旧 $t$ 以前固定，并将原终点上所有低于所付 $k$ 的边送到新落点。`Landing.fullEdge` 用 $13<h(x)<k$ 即得。`Landing.owe`、`Landing.price` 和 `Landing.lower` 于是照用。`Reserve.space` 的两个分支分别用两次批量接缝，或在高一行付 $n+2$ 次，仍按原证明同时得到两个带储备的落点。

## 4　私人请求与回收

用以下谓词替换 `Duo` 中特定于 Y 的几何对象：

$$
\begin{aligned}
 \mathrm{Duo}(a,x,y)&:\ a<x<y,\ E_{14}(a,y),\ E_0(x,y),\\
 \mathrm{Ticket}(a,x,y,z,b)&:\ \mathrm{Duo}(a,x,y),\
   E_0(y,z),\ z<b,\ E_0(x,b),\ E_{13}(a,b),\\
 \mathrm{Lower}(k,a,x,y,z,b)&:\ \mathrm{Ticket}(a,x,y,z,b),\quad a+k\le b.
\end{aligned}
$$
`start`、`order`、`sleep.internal`、`sleep.early`、`reach` 分别由上式取出。`Carry` 保持它们。若 $E_j(b,c)$ 且 $j\ge a$，可将票的末点推到 $c$。`Landing.ticket` 在 $b=t$、$k>a$ 时直接由落点承诺保留 $E_0(x,b)$ 和 $E_{13}(a,b)$，不需要任何负边条件。

* **`bounce`。** 给 `Lower` 和 $E_{13}(b,c)$、$c<t$。直接裁到 $c$，两条进 $b$ 的边都延到 $c$，早期各点固定，间距不减。
* **`wake`。** 给一张票和 $E_0(b,t)$。由 $E_0(x,b)$ 得 $E_0(x,t)$。以 $x$ 付第 0 行，分裂并保留到 $F(z)$。早期整张票仍在，$a$ 固定，$F(x)=t>b$。旧点像给 $\mathrm{Duo}(a,F(x),F(y))$，且 $E_0(F(y),F(z))$。这满足 `Woken`。
* **`issue`。** 给 `Duo`、$E_0(y,z)$、$z<w<t$、$E_0(y,t)$，要求新增距离至少 $k$。先以 $y$ 付第 0 行，裁到其旧点像 $t$。此时 $E_{14}(a,t)$、$E_0(x,t)$ 都由外部旧边给出，且旧 $t$ 前固定。再以 $a$ 付第 14 行，按第 3 节批量准备 $N=k+1$ 次。这次裁到最后旧点像 $f(w)$，它小于最后旧末点像。原 $t$ 以前仍固定，旧 $0,\ldots,w$ 随 $f$ 搬运，$f$ 固定 $a$ 前所有点。$f(a)=a+N(t-a)\ge t$，故 $z<f(a)$、$a+k\le f(a)$。第 13 行从 $a$、第 0 行从 $x$ 均到 $f(a)$。于是早期 $a,x,y,z$ 和晚期 $f(a)$ 满足 `Lower`。这正是 `Issued` 的输出。

因此 `Receipt` 保存的程序仍只能在其地址出现真实 `Future` 时提取，`Gate`、`Release`、`RequestChild` 的回调证明可原样使用。特别是私人测试的收费行 8、7 没有被提到 14，14 仅在 `issue` 第一次恢复了真边以后使用。

## 5　公共入口与 `launch`

入口 $e$ 取七个位置

$$
 13<z<A<T<r<s<D<d .
$$
以逐点取像定义 `Entry.map`。`Panel` 要求

$$
 E_{13}(z,A),\ E_{13}(A,T),\ E_{14}(T,s),\
 E_0(r,s),\ E_0(s,D),\ E_{13}(z,D),\ E_{14}(D,d).
$$
`Usable e b` 再要求 $d<b,\ E_{13}(T,b),\ E_0(r,b)$。于是 `charge` 为 $E_{13}(z,b)$，`reach` 为 $E_{13}(T,b)$。逐点的 `Carry`、前缀固定和推至一个 `full` 后继均保持 `Usable`。`Landing.entry` 在 $k>T$ 时也直接保持两条进入末点的边。原 `Lanes` 所需 `end_le` 和 `plate` 的顺序部分只用 $T<d$、$(e.\mathrm{map}\ f).d=f(d)$。

再给 $E_{13}(b,t),\ E_0(b,c),\ c<t$ 和 $N>0$。[Launched 的原始输出](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR/Launch.lean) 可分三轮实现。

1. $E_{13}(z,t)$ 允许以 $z$ 付 13，裁至 $f(c)$。于是 $f(z)=t$，之前恒等。入口及 $b$ 全部有 `Carry` 和有效像。每条原 $E_i(l,t)$、$i<13$ 进入 $f(z)$。
2. 由 $E_0(f(r),f(b))$、$E_0(f(b),f(c))$，以 $f(r)$ 付 0，裁到 $g(f(d))$。$g$ 表示这一次的旧点映射。第一轮 $f(b)$ 及以前固定，故保存的入口仍在。令 $x=g(f(r))=f(c)>f(b)$、$y=g(f(s))$、$p=g(f(D))$。得到 $\mathrm{Duo}(f(T),x,y)$、$E_0(y,p)$ 和 $E_{14}(p,g(f(d)))$。同时 $f(z)$ 固定，故 $E_{13}(f(z),p)$ 仍真。第一轮接入的所有 $i<13$ 的边都进入 $p$。
3. 以 $p$ 付 14，做 $N$ 次批量准备，裁到 $q_N$。于是 $y<q_0=p$，各 $q_j$ 高于 13，都由 $y$ 沿第 0 行到达。旧 $i<13$ 的边通过 `stored` 通到每个 $q_j$，而 $q_j$ 彼此具有所有 $i\le13$ 的边。

这三轮给 `OpenGate.firstTest` 的全部归档、冻结、新点、发票和储备结论。`FirstRequest`、`PublicCall`、`PublicBand` 传递入口时需要的 `keep`、`entry`、`transfer` 已在上面逐项验证。

## 6　动态高行，用在 `Span.receive`

余下真正需要按物理位置收费的地方是 [Separator.receive](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR/Separator.lean)。它仅在 `Span.receive` 被调用。若从 `full b t` 直接推出能支付 $b$ 行就会违反严格性。作如下改动。

对 `Span w a b x D σ` 增加

$$
 E_{x+2D+1}(b,t).
 \tag{*}
$$
同样在 `Lane w a x D e y` 中以 $b=e.T$ 增加该条件。旧条件已有 $x<b<a<t$，由 `Lane.first` 或 `Span.under` 有 $E_{13}(x,b)$。令 $j=x+2D+1$。`Charge a D` 的费用是 $a+2D+2>j$。

* `Shift w a D` 要么只做一次此费用的落地，要么先落地再用 `Future`。前一段保留 $E_j(b,\text{落点})$ 和 $t$ 前全部数据，后一段由 `toll` 把行号改成 $f(x)+2D+1$。这证明 (*) 在 `Span.move`、`Lane.move` 和任意 `Travel` 下保持。`Layout.Lane.span` 直接取该条件。
* `Safe.level` 对深度至多 $D$ 的正公式给出费用至多 $x+2D<j$。`Span.receive` 只传正公式，且参数变化保持费用。把 `Stopper.receive` 在该调用处改成以 $j$ 付费。具体先用 `Reserve.space` 得到落点 $y$ 和新末点 $t'$，两者均有 $E_j(b,\cdot)$，且 $b<y<t'$。以 $b$ 向 $t'$ 付 $j$，裁至 $f(y)$。$f(b)=t'$ 不早于原 $t$，$b$ 前全固定，满足原来的名字冻结条件。旧点像给 $E_j(f(b),f(y))$，所以旧末点上所有低于 $j$ 的边先过接缝到 $f(b)$，再传到 $f(y)$。这就是以 $j$ 为参数的 `early_landing`。
* 因而被接收的值先过第二个落点，再过此次新接缝，前一个落点上的储备则由 `Future` 搬到新末点。这与原 `Span.receive` 的结论完全相同，`Choose` 及以后的证明无需增强前提。

这里用到了真正的动态收费 $x+2D+1$。单凭固定 13 行的低层连接不能代替 (*)。

## 7　起始表的大小与读出

允许把 `Ready` 限定为下面这种实际摆放。给任意 $M,N$，从物理 14 起依次摆 $M$ 个连续七点入口，再摆连续 $q_0,\ldots,q_N$，末点 $q_N$，总宽

$$
 m=14+7M+(N+1).
$$
取 $K_m$。每个入口对所有 $q_i$ 有效，$q_i$ 的高度每步加一。`Layout.prepareLanes` 原来在下标 $i,\ i+2D+1,\ i+4D+18$ 处取 $x,e,y$。由于每个入口占七点，$b-x=7(2D+1)>2D+1$，所以 $M(b,t)=b>x+2D+1$，确有 (*)。原来关于 $y$ 的间距和次序要求也都满足。

`Setup.funded` 需要 $q_0+2D+3$ 行。取 $N=2D+5$，用 $q_{2D+4}$ 向 $q_N$ 付费，严格地多留一个单位，`At` 由 $E_{13}(q_0,q_{2D+4})$ 给出。这给任意有限尺度的 `Fuel`。故 `Layout.entrance` 的长度条件改为 $2D+4<N$，`Setup.emptyPrepared` 和 `CompleteBook.registered` 把所选 $2D+4$ 改为 $2D+5$。其余登记、填充和 `WeakUpper.service` 的 63 步界均不动。

于是对任一满足 `Source.proves false P` 的实际递归良序 $P$，沿 `finite_upper` 取有限簿册和深度界，再沿 `CompleteBook.via_service`、`WeakUpper` 选择上述 $M,N$。它们只依赖该有限证明。得到对每个 $i$ 都有 $\mathrm{Win}(P,(K_m,\{i\}))$。按 [World.Win 的定义](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/WeakTR/World.lean)，取当前问题为 $i$ 本身即得 $\operatorname{typein}_P(i)\le J_m$。因此

$$
 \operatorname{otp}(P)\le J_m+1\le J_{m+1}\le\sup_kJ_k,
$$
其中 $J_m<J_{m+1}$ 是直接真截短。这替换了 `World.sufficient` 中对 Y 基本列的读出。对所有这样的 $P$ 取上确界即证。

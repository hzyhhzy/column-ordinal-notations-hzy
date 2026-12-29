# BLBMS v2 的严格上界、BTBMS 嵌入与 iBLP 界 · [English](README.md)

对象为 @142857cs 的 BLBMS v2。取顶元的全部默认基本项以及它们的全部有限后裔，去掉顶元，保留零。每步结束时清除最右支上的星号，比较时忽略星号。Lean 4.33.1 的主结论为

$$
\lim(\mathrm{BLBMS\ v2}) <
\mathrm{PTO}(\Pi^2_1\text{-}\mathrm{CA}_0).
$$

[严格比较](Bound/Strict.lean) · [基本列与序型](Bound/Conclusions.lean) · [程序口径](Certificate.lean) · [换成 iBLP](Bound/Placement.lean) · [中文论证](../proof.zh-CN.md) · [BTBMS 嵌入](Compare/Strict.lean) · [两端定位](Interval/Bounds.lean)

另有一条可以单独复核的比较链。iBLP 用原版初始图，逐位取项。

$$
R(030111)<R(030112000111111111120001)<\lim(\mathrm{BTBMS})<\lim(\mathrm{BLBMS\ v2})<R(0302).
$$

同一个中间点还严格低于 $R(03011)$。它与两个极限的关系见[端点与下界](../interval.zh-CN.md)。两个极限的精确 iBLP 操作串和它们同 $\mathrm{PTO}(\mathsf{KP}_\omega+\exists\omega_1)$ 的比较仍未确定。

## 读定理

以下定理名省略 `BLBMS.` 前缀。

| 结论 | Lean 入口 |
| --- | --- |
| 对每个满足相邻条件的图，补全过程有唯一结果 | [`Coherent.total`](Bound/Total.lean) |
| 任一非空标准式与任意自然数下标有唯一下一项，有限燃料足够 | [`Standard.total`、`Standard.eval`](Bound/Total.lean) |
| 加入归一化截断不改变标准域，序关系恰好对应基本列可达性 | [`standard_iff`、`Standard.path_iff`](Bound/Conclusions.lean) |
| 展开与真截断的混合下降终止，整个标准字典序良序 | [`termination`、`wellOrder`](Bound/Strict.lean) |
| 全域序型严格小于一块三阶概括的证明论序数，两种程序口径都成立 | [`limit_lt_pi21`、`limit_lt_pi21Primitive`](Bound/Strict.lean) |
| 用种子序位的上确界定义极限也得到同一严格比较 | [`limit_eq_iSup`、`iSup_lt_pi21`](Bound/Conclusions.lean) |
| 存在理论可证良序的本原递归呈示，与整个标准序同构 | [`Number.exact_provable`](Certificate/Exact.lean) |
| 固定为每个矩阵取最小历史码时，序型精确相等，有限条真算术句足以补出该呈示的良序推导 | [`Number.codes`、`Number.exact_type`](Certificate/Canonical.lean) 和 [`Number.named_finite`](Certificate/Named.lean) |
| 整个 BTBMS 的良序及其到 BLBMS 标准式 `()(1^(2)())` 下方的嵌入 | [`Comparison.bt_wellOrder`、`Comparison.belowShell`、`Comparison.bt_lt_bl`](Compare/Strict.lean) |
| 把 BTBMS 的 3211 初段与弱岩浆 ω-Y 联系起来 | [`Comparison.omega_eq_cut`](Compare/Placement.lean) |
| 在普通 BTBMS 中通过两种前缀接合得到加法和乘以 ω 的幂的下界 | [`Interval.sum_le`](Interval/Sum.lean) 和 [`Interval.power`](Interval/Power.lean) |
| 取下一个 ε 数的所有有限次迭代都被一个具体标准项控制 | [`Interval.limit_le`](Interval/Limit.lean) 和 [`Interval.witness`](Interval/Witness.lean) |
| 实际 iBLP 图的序型和键序比较 | [`Interval.interval`、`Interval.keys_interval`、`Interval.below03011`](Interval/Bounds.lean) |

模型和证明论序数沿用 [IBLP-PTO-Lean 的三类演算](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/ThreeSort/Tower.lean)。理论是 `Tagged.T 1`，族量词只有一个全称块。低型部分允许数与数集量词，允许自由参数。两种口径分别用 `Fragments.size convention` 和 `Fragments.size Primitive.reading` 取可证良序程序的序型上确界。

## 证明经过哪些步骤

1. [Syntax](BLBMS/Syntax.lean)、[Rules](BLBMS/Rules.lean)、[Completion](BLBMS/Completion.lean) 用深度优先的顶点列实现有限运算。列顶点兼作列末引用。扫描目标只在一次操作期间保存。`Standard` 的定义只含种子和实际展开，字典序 `prior` 直接比较这些矩阵。
2. [WeightRay](Bound/WeightRay.lean)、[Reserve](Bound/Reserve.lean)、[Total](Bound/Total.lean) 控制一次补全的内部递归。这一步还没有用到整个标准序的良序性。它排除了靠扫描失败丢掉某条基本列分支的可能。
3. 用 [Frame](BLBMS/Frame.lean) 描述可见的列栈。前切接回从切口开始的后段，后切保留新末头再接回旧附高。[Weld](BLBMS/Weld.lean) 证明对接与截头、打开附高相容。[StarTrial](BLBMS/StarTrial.lean) 允许用已读的供体处理星头，物理附高可以多出补头。
4. [Transfer](Bound/Transfer.lean) 给出内部目标 `Uniform`。对解释域中任一满足一步闭包等式的数集，要证明它包含全部种子。用 [Stabilize](Bound/Stabilize.lean)、[Room](Bound/Room.lean)、[Merge](Bound/Merge.lean) 的标记、项闭包和试验，在 [AllSeeds](Bound/AllSeeds.lean) 中作模型内的数归纳。这包括非标准模型中的任意内部下标。
5. [Arithmetic](Bound/Arithmetic.lean) 把统一归纳转成严格不等式。全部历史码按结果排序，结果相同再比较码，故原矩阵序嵌入码序。`History.discharge` 消去辅助真算术前提，得到一个严格更大的、原理论可证良序的本原递归呈示。再对它作 [初段截取](Certificate/Exact.lean) 可得到精确序型。这个截点用存在性选取。对固定最小码程序，本文保留 `named_finite` 中的有限真算术前提。
6. [Placement](Bound/Placement.lean) 另行使用 `pi2_ca 0` 才得到 `lim(BLBMS) < R(0302)`。`Placement.bounded_child` 还给出某个有限下标的严格界。`Placement.exact_point` 给出严格初段内唯一同秩的标准图，`Placement.cut_equivalence` 给出初段同构。这里没有算出那个图的具体操作串。

第 4、5 步使用上游模型和演算模块。传递依赖中有 iBLP 语法和基础定理。直接比较的构建排除了 `ZThree.Equality`，全程无需先定位 BLBMS 在 iBLP 中的位置。

## 复验

只检查不依赖上游研究仓库的有限规则时，在本目录运行以下命令。第二条命令编译供对照测试使用的程序。

```sh
lake build BLBMS
lake build audit_blbms
```

完整比较还需要 Python 3.9 或更新版本、Git、与 `lean-toolchain` 相符的 Lean 和 Lake。下面的命令把外部依赖放在克隆目录之外。也可以给脚本传入已有的本地检出。

```sh
deps=$(mktemp -d)
git clone https://github.com/Phyrion1343/WO-PTO-Lean.git "$deps/pto"
git -C "$deps/pto" checkout --detach b4dc2463930f30eea58652e6055ad94e9380e1be
git clone https://github.com/zball-bz/IBLP-PTO-Lean.git "$deps/gap"
git -C "$deps/gap" checkout --detach 22a16f5008816ea8c52de9e37b3748202c3b0102
curl -fL -o "$deps/IBLP030.lean" https://raw.githubusercontent.com/hzyhhzy/laver-table-results/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean
(cd "$deps/pto" && lake exe cache get)
python3 verify.py --pto "$deps/pto" --gap "$deps/gap" --iblp "$deps/IBLP030.lean" --prepare --jobs 4 --with-upstream
```

- 加 `--direct` 只验直接的严格比较和程序结论。加 `--list` 只核对依赖源文件和列出 Lake 目标。
- 已经编译过 Lake 外部目标可以省去 `--prepare`。`--temp` 可指定临时目录的父目录。并发进程数由 `--jobs` 控制。
- 脚本将换行统一为 LF，核对固定版本的源文件摘要，在空临时目录中编译本项目与引用的 IBLP-PTO-Lean 模块，然后调用 WO-PTO-Lean 的 `Replay.lean` 联合重放。`--with-upstream` 追加重放导入的 WO-PTO-Lean 声明。预编译的 Mathlib 与 Lean 基础环境仍在信任范围内。
- 终点 `#print axioms` 只允许 `propext`、`Classical.choice`、`Quot.sound`。重放器会单列编译器生成的 `_unsafe_rec` 执行副本，逻辑递归定义及其证明仍由内核检查。

### 验证 BTBMS 和 iBLP 的比较

沿用上面的 `deps`。复核全部界时还要检出普通 BTBMS 的有限运算与共尾性、1-Y 的上游模块和弱 ω-Y 的 3211 等式。

```sh
git clone https://github.com/zball-bz/btbms-formalization.git "$deps/btb"
git -C "$deps/btb" checkout --detach 4f31c78af5b13e779a2a98c2e93db511be2ef83d
git clone https://github.com/Phyrion1343/TBMS-1Y-Lean.git "$deps/tb1"
git -C "$deps/tb1" checkout --detach be6ab829f27091d9d98b2e09d3d5532cc7a159e2
git clone https://github.com/cw-ggg/Weak-Omega-Y-BTBMS-3211.git "$deps/weak"
git -C "$deps/weak" checkout --detach af781a53d4b69c981321c2ca445356931ba1903e
python3 verify_chain.py --pto "$deps/pto" --gap "$deps/gap" --iblp "$deps/IBLP030.lean" \
  --btb "$deps/btb" --tb1 "$deps/tb1" --weak "$deps/weak" --prepare --jobs 4
```

- `verify.py` 只负责 BLBMS 的直接证明、呈示以及可选的 iBLP 上界。上面的 `verify_chain.py` 还覆盖 `Compare` 和 `Interval`，按实际导入取源文件闭包，导入的 WO-PTO-Lean 模块也从源文件编译。全链含本仓库 466 个模块，共 5,623 个模块。
- 要单独验证 BTBMS 到 BLBMS 的嵌入，可加 `--bt-only`，这时可以省去 `--tb1` 和 `--weak`。这个模式使用普通 BTBMS 的有限引理，不调用任何大基数假设。该模式也排除 `ZThree.Equality`。
- `--list` 用于核对源文件和查看外部目标。`--keep <新目录>` 保留全新构建目录。`--jobs` 影响并发量。默认的全链验证会比较构建前后的全部输入，再按拓扑顺序交给同一个内核重放器。模块名经文件传入，避免在 Windows 上超过命令行长度。重放器的检查逻辑沿用固定版本。
- 具体 iBLP 界只使用 $R(030111)\le\lim(\omega\text{-Y})$。与之相反的纸面界以及切口论文中 `()(1^(2))(2)` 的精确等号都没有作为 Lean 前提。

## 与原程序对照

[样本生成器](checks/fixtures.cjs) 使用仓库中的 [NER 快照](../../../external/BLBMS/BLBMS-v2.ne-rewritten.js)。在本目录运行以下命令。Windows 下可直接调用 `.lake/build/bin/audit_blbms.exe`。

```sh
node checks/fixtures.cjs 5000 36 fixtures.txt
lake exe audit_blbms fixtures.txt
```

每行由 [Replay](checks/Replay.lean) 比较扫描表、展开前后的顶点、深度、父地址、星位、归一化和强制插入次数。测试覆盖 9 个种子和 20,000 次基本列运算。此对照是有限样本测试，Lean 结论的定义域由 [Completion](BLBMS/Completion.lean) 给定。没有把 JavaScript 引擎或 NER 源码的通用语义作为已形式化的对象。

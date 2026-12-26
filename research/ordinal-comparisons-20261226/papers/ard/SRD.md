# 附录 A　隐根 SRD 的开放截断上界

以下是独立的纸面推导。SRD 取[隐根 SRPD](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/definition.zh-CN.md)。令 $S=[[0]]$，$\alpha_{\rm SRD}$ 是严格小于 $S$ 的生成式的序型。则

$$
 \boxed{\forall m\in\mathbb N\quad
 \rho_{\rm SRD}(S[m])<|O_2|_{\rm WO},\qquad
 \alpha_{\rm SRD}\le |O_2|_{\rm WO}=|W_0|_{\rm WO}.}
$$

这里 $O_2,W_0$ 采用 zball-bz 的[两块开放理论与弱递归](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/gap-next/weak.md)。本附录只给上界。为了将它接到另一仓库的某个具体 Y 词，还需相应的理论及 WO 口径对齐。

## A.1　一维、无 SELF、截到旧界

按 [WeakExact](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/WeakExact.lean) 和 [Recovery.same_program](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/Recovery.lean)，可在有 $O_2^{\rm cut}$ 所要求各局部层且这些层穷尽宇宙的模型中验证每个具体呈示。形式接口为 [Ground](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8/OneYTruth/BareGap/Theory.lean) 和 Layers。照[主文第 1 节](README.md)记作 $A,a$。头部、NoEnum 和统一的旧序数满射仍可用。此处不预设整块 $a$ 长的顶端表。

将主文第 2 节的键换成一项 $k$。对内部关系 $(r,p,j)$ 要求
$R_{f(j)}(f(r),f(p))$，$r\le p<j$。端点关系 $(r,p)$ 要求 $R_b(f(r),f(p))$，$r\le p<m$，没有 SELF。相应的允许性条件为 $f(r)<k$。控制仍取 $f(c)=x$，输出仍固定此前缀，且内部关系与端点关系同时成立。键减小使关系弱化。为了统一记号可在全体 $k<b$ 上定义 $R_b(k,x)$，所用图只会要求 $k\le x$。

与主文 2.1 一样，$b<a$ 的各实端点关系都由头部纯公式按需定义。现在对每个**已给** $\lambda<a$，只构造顶端局部表
$$
 T_\lambda(k,x)=R_a(k,x)\qquad(k\le\lambda,\ x<a).
$$

直接用 [Recurrence](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/Recurrence.lean) 和 [Recurrence.total_history](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/GapNext/BoundedTR.lean#L85)。指标集 $I=\lambda+1$，每行底集 $D=a$，秩界取 $\lambda+1<a$，各指标本身为秩。更新规则为主文 2 节的一维定义，输入内部与输出关系只用头部纯公式，端点输入只查 $f(r)<k$ 的早位。条件 $\operatorname{Low}$ 必须先作守卫。所有标签串及图形码量词都可限在 $A$ 或 $\omega$，因而更新谓词有界可定义。两份任意历史只要在严格早行的合法位一致，就给出相同的更新，恰满足该定理的 depends 条件。由同一有界首差论证，任意两份局部表在交集上一致。写 $R_a(k,x)$ 只是简称，无须把所有 $T_\lambda$ 取并。

## A.2　局部闭合给出的点

固定上述 $\lambda$，任选起点 $\gamma$。主文第 3 节的两个任务改为以下形式。

1. 对正见证，要求端点模板的每个键值 $\le\lambda$，反射出的见证也保留这个要求。$x=f(c)$ 仍不固定。其余内部关系可使用任意实端点。
2. 对失败见证，只测试 $k\le\lambda$、$x<u$ 的失败请求。

从 $u_0>\max(\lambda,\gamma,\omega)$ 开始。每个任务在固定表 $T_\lambda$ 下有界可定义。由主文 3.1、3.2 得任意高的局部好点 $\delta>\lambda$。在 $\delta$ 处按分歧键最小化，完全相同的正反论证给出
$$
 \begin{split}
 R_\delta(k,x)&\iff T_\lambda(k,x)
       &&(x<\delta,\ k\le\lambda),\\
 T_\lambda(k,\delta)&
       &&(k\le\lambda).
 \end{split} \tag{A1}
$$
第二式使用正见证闭合。测试 $k$ 时，来自真实输入的模板键值严格小于 $k$，故不超过 $\lambda$。输出见证的端点键值也不超过 $\lambda$，因此可应用第一式。输出不必继续满足原控制下的允许性。

## A.3　为何只需外部有限个局部表

把公共空根 $C_0$ 补回。从实际展开式直接得 $S[m]$ 的可见列为
$$
 C_1=[],\qquad C_j=[j-1]^{\,j-1}\qquad (2\le j\le m).
$$
$m=0$ 时无可见列。上式表示列表内有 $j-1$ 个相同父号。其第 $j$ 列内部关系取 $p=C_j[r]$，槽号 $r$ 从零开始。

关键是这些初始非空列的最大槽号为 $j-2$，**严格小于父号** $j-1$。先任取 $\omega<\delta_0<a$。对外部固定的 $m$，依次作 $i=1,\ldots,m$ 这 $m$ 次选取。第 $i$ 次用 $\lambda_i=\delta_{i-1}$ 的表，选 $\delta_i>\lambda_i$ 为 A.2 的好点。对每个 $j\ge2$，

$$
 T_{\lambda_{j-1}}(\delta_{j-2},\delta_{j-1})
 \ \Longrightarrow\
 T_{\lambda_j}(\delta_{j-2},\delta_{j-1})
 \ \Longrightarrow\
 R_{\delta_j}(\delta_{j-2},\delta_{j-1}).
$$

起点为 (A1) 第二式，中间一步由局部表相容，最后由 (A1) 第一式。弱化得到该列其余各槽。$\delta_0,\ldots,\delta_m$ 整串为一份旧码，因为外部只做固定有限次配对与拼接。这里并不从局部供给推断“在模型内对任意内部 $m$ 存在一串表”。特别地，$S$ 自己的第 1 列是 $[0]$，其最大槽号等于父号，这条初始化证明没有把 $S$ 本身包括进去。

## A.4　实际 SRD 反射保持表示

临时图最后可见列是 $j$，列长 $h>0$，控制父 $c=C_j[h-1]$，跨度 $d=j-c$。保有一份递增标签串 $f(0),\ldots,f(j)$，末标签 $\beta=f(j)$。对每列的每一槽都要求实际的内部关系成立。程序一次反射先将末列换成
$$
 C_j[\,{:}h-1\,]\mathbin{\frown} C_c[\,h-1{:}\,],
$$
再复制旧第 $c+1$ 至第 $j$ 列，临时末列在最后一次反射完成后才删除。该式的首段含原前 $h-1$ 槽，后段从来源列的第 $h-1$ 槽开始。

- 对此前 $j$ 列和原末列的首段取控制
  $R_\beta(f(h-1),f(c))$。首段槽号 $r<h-1$，皆为允许的端点关系。得新标签 $g(0),\ldots,g(j-1)<f(c)$，它们保有内部关系，固定 $c$ 以前的标签，并将首段指向 $f(c)$。
- 拼接 $f'=g\mathbin{\frown} f[c,j+1)$，仍严格递增，$f'(j)=f(c)$，临时末标签仍为 $\beta$。来源 $C_c$ 后段的槽号与父均严格小于 $c$，且其槽号原位不动，故相应关系正好在 $f'(j)$ 成立。
- 令 $\phi(i)=i$ 若 $i<c$，否则 $\phi(i)=i+d$。则 $f'(\phi(i))=f(i)$。搬运旧列中原槽 $r$ 到 $\phi(r)$，父同步搬运。若有槽 $c$，按实际规则在它的像前插入 $d$ 个同父槽，键均小于 $f'(\phi(c))$，由弱化得到。若没有槽 $c$，则没有补槽需要。所有被复制的列，包括临时末列，都因此表示成功。

每次反射仍保证列语法。旧末列接入来源尾后父号非增，若有来源尾则每个原保留父至少是 $c$，来源父都小于 $c$。新列长为 $\max(h-1,|C_c|)$，来源给出所需槽号上界。复制列按 $\phi$ 增槽时原父均至少为旧末槽号，故仍合法。这样可用内部有界归纳重复任意次，最后删除临时末列，得到全体标签严格小于 $\beta$ 的表示。删除情形直截取前缀。后代中可能有槽号等于父号，这个下降证明只用 $r\le p$。

## A.5　取上确界

主文第 5 节的证明应用于固定起点 $S[m]$ 的锥，零图只保留隐根并把值约定为零。可用同一脚本呈示，种子固定为 $S[m]$，正码按结果和脚本码比较，另加最大点。于是每个外部固定 $m$ 都有一个 $O_2^{\rm cut}$ 可证良序，其序型严格大于 $\rho_{\rm SRD}(S[m])$。在通常数上原生 SRD 的良序也可由[既有低段对应](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/7dfb848bd0f30da536f13da895e47091f45ef433/notations/SRPD/correspondence.zh-CN.md)取得。

每个 $S$ 的真后代必先通过某个 $S[m]$，这些项严格递增，故
$$
 \alpha_{\rm SRD}=\sup_{m<\omega}\rho_{\rm SRD}(S[m])\le |O_2|_{\rm WO}.
$$
到此不能将最后的 $\le$ 提升为 $<$。逐个 $m$ 的 WO 证明和统一的整域 WO 证明有不同的量词次序。

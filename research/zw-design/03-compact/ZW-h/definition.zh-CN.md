# ZW-h 的完整定义

给定非空词，取基本列时删掉末列。在它原来的位置接一串新列。列的第一个数字是高度，平常只写这个数字，按数字串字典序比较。空串是零。标准式从外顶端 `TOP` 有限次展开得到。

以下是可以直接用的完整程序。`n` 为自然数。只需要这个文件，比较直接用 `<` 和 `==`。

```python
TOP = [(float("inf"), [])]

def fs(a, n):
    if a == TOP: return [(h, []) for h in range(1,n+1)]
    *b, (h,W) = a or [(1, [])]
    if h == 1 or not n: return b
    if h > 2:
        rows = [(h-1,j-1,tuple(range(len(W)+j))) for j in range(n)]
        return b + [(h-1,W+rows[:j]) for j in range(n)]

    block = [(1, [])]
    for j,(g,i,f) in enumerate(W):
        V = [(t,k,tuple(map(f.index,m))) for t,k,m in W[j-len(f):j]]
        if i >= 0 and f[i] == i == len(V[i][2]):
            p = {r if r<i else x:r for r,x in enumerate(f) if r<i or V[r][0]<V[i][0]}
            V += [(t,k,tuple(p.get(x,len(f)+x) for x in m)) for t,k,m in W]
        block.append((g,V))
    return b + block*n
```

[下载 mini.py](mini.py) · [从裸数字串展开](bare.py) · [NE-Rewritten](ZW-h.ne-rewritten.js)

## 读法

顶端的第 $n$ 项为 $1,2,\ldots,n$。`inf` 只给顶端排序，普通列、表和下标都用整数。一列 $(h,W)$ 的 $W$ 是若干行 $(g,i,f)$，$g$ 为来源高度，$i$ 为切口，$f$ 是一列下标。位置从 0 数起。初始各表为空。

* $h=1$ 时只删末列。对任意非空词，取 $[0]$ 也只删末列。
* $h>2$ 时，先准备第 $j$ 行 $(h-1,j-1,(0,\ldots,|W|+j-1))$。写 $n$ 列，第 $j$ 列高度为 $h-1$，表为 $W$ 接准备好的前 $j$ 行。
* $h=2$ 时写一个块，重复 $n$ 遍。块首为 1。原表每一行 $(g,i,f)$ 随后给出一列，高度为 $g$。取紧邻该行以前的 $|f|$ 行，把其中所有下标按 $f^{-1}$ 换回去，得到表 $V$。若程序中的切口检查不通过，直接用 $V$。若通过，在 $V$ 后接一份 $W$，其中每个下标 $x$ 默认改成 $|V|+x$，但 $x<i$ 时不变，若 $x=f(r)$ 且 $r\ge i$ 对应的行高度低于切口行，则改成 $r$。

`f.index` 只在单射的一列下标中找唯一逆像。没有选取排列、组合、证明或下降路径的步骤。[连续区间引理](forms.zh-CN.md)保证逆像存在，[位置引理](upper.zh-CN.md)保证替换不冲突。[唯一读回](size.zh-CN.md)说明相同的数字前缀有相同的表，故对完整记录用 Python 自带的字典序也正确。

## 例子

```python
x = TOP
for n in [6, 2, 2, 3, 1]:
    x = fs(x, n)
print([h for h, _ in x])
print([h for h, _ in fs(x, 2)])
assert fs(x, 0) < fs(x, 2) < x < TOP
```

输出为

```text
[1, 2, 3, 4, 5, 5, 4, 3, 3, 2]
[1, 2, 3, 4, 5, 5, 4, 3, 3, 1, 5, 4, 3, 3, 1, 5, 4, 3, 3]
```

原词长 $w>0$ 时，结果长度恰为 $w-1+nb$，其中 $b$ 分别为 $0,1,1+|W|$，不会超过 $w$。此程序使用逐项逆查，时间上界为 $O(w^4+nw+n^2)$。若输入输出只保留普通式的数字，[线性版](stream.py)的时间对读写总量线性。

[返回首页](README.zh-CN.md) · [良序和上界](upper.zh-CN.md) · [下界](lower.zh-CN.md)

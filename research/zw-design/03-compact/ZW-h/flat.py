def fs(a, n):
    if a is None: return [(h, []) for h in range(1, n+1)]
    *b, (h,W) = a or [(1, [])]
    if h == 1 or n == 0: return b
    if h > 2:
        for _ in range(n):
            b.append((h-1,W))
            W = W + [(h-1, tuple(range(len(W))))]
        return b

    block = [(1, [])]
    for j, (g,f) in enumerate(W):
        d = {x:r for r,x in enumerate(f)}
        V = [(t,tuple(d[x] for x in m)) for t,m in W[j-len(f):j]]
        i = sum(t == g and r == len(m) for r,(t,m) in enumerate(V)) - 1
        if i >= 0 and f[i] == i == len(V[i][1]):
            p = {r if r<i else x:r for r,x in enumerate(f) if r<i or V[r][0]<V[i][0]}
            V += [(t,tuple(p.get(x,len(f)+x) for x in m)) for t,m in W]
        block.append((g,V))
    return b + block*n

TOP = [(float("inf"), [])]

def fs(a, n):
    if a == TOP: return [(h, []) for h in range(1,n+1)]
    *b, (h,W) = a or [(1, [])]
    if h == 1 or not n: return b
    if h > 2:
        cuts = [-1] + [j for j,(_,_,m) in enumerate(W) if len(m)==j]
        rows = [(h-1,cuts[j] if j<len(cuts) else len(W)+j-1,tuple(range(len(W)+j))) for j in range(n)]
        return b + [(h-1,W+rows[:j]) for j in range(n)]

    block = [(1, [])]
    for j,(g,i,f) in enumerate(W):
        V = [(t,k,tuple(map(f.index,m))) for t,k,m in W[j-len(f):j]]
        if i >= 0 and f[i] == i:
            p = {r if r<i else x:r for r,x in enumerate(f) if r<i or V[r][0]<V[i][0]}
            V += [(t,k,tuple(p.get(x,len(f)+x) for x in m)) for t,k,m in W]
        block.append((g,V))
    return b + block*n

def fs(a, n):
    if a is None: return [(h, []) for h in range(1, n+1)]
    *b, (h, W) = a or [(1, [])]
    if h == 1 or n == 0: return b
    if h > 2:
        L = len(W)
        for j in range(n):
            b.append((h-1, W))
            W = W + [(b[-1], j if j < L else 0, range(L+j))]
        return b
    block = [(1, [])]
    for (g,V), i, f in W:
        if f and f[i] == i == len(V[i][2]) and V[i][1] < g:
            p = {j if j<i else x: j for j,x in enumerate(f) if j<i or V[j][1]>V[i][1]}
            V = V + [(t,k,[p.get(x,len(V)+x) for x in m]) for t,k,m in W]
        block.append((g,V))
    return b + block*n


def key(a):
    return a is None, [h for h,_ in a or ()]

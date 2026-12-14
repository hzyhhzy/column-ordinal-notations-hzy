def fs(a, n):
    if a is None: return [(h, []) for h in range(1, n+1)]
    b = a[:-1]
    if not a or n == 0 or a[-1][0] == 1: return b
    h, W = a[-1]
    if h > 2:
        L = len(W)
        for j in range(n):
            b.append((h-1, W))
            r = -j-1 if j < L else min(j, h-1)
            W = W + [(b[-1], r, range(len(W)))]
        return b
    block = [(1, [])]
    for (g,V), r, f in W:
        i = -r-1
        s = r if r >= 0 else g if i == f[i] == len(V[i][2]) and -g <= V[i][1] < 0 else 0
        p = {j if j < i else x: j for j,x in enumerate(f)
             if i < 0 or j < i or V[j][1] > V[i][1]}
        E = [(t, min(q,s-1), [p.get(x,len(V)+x) for x in m])
             for t,q,m in W] if s else []
        block.append((g, V+E))
    return b + block*n


def key(a):
    return a is None, [h for h,_ in a or ()]

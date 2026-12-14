def fs(a, n):
    if a is None: return [(h, (), -1) for h in range(1, n+1)]
    *b, (h, W, p) = a or [(1, (), -1)]
    if h == 1 or not n: return b
    if h > 2:
        cuts = [-1] + [j for j, (_, _, f) in enumerate(W) if len(f) == j]
        if h > 4 and not W: cuts += [0]*(n-1)
        for j in range(n):
            i = cuts[j] if j < len(cuts) else len(W)-1
            b.append((h-1, W, p))
            if h == 3: p = len(b)-1
            else: W += ((len(b)-1, i, tuple(range(len(W)))),)
            if h == 3 and j == 0 and not any(c >= 0 and f[c] == c for _, c, f in W): W = ()
        return b
    block = [(a[p] if p >= 0 else (1, (), -1), False)]
    for t, i, f in W:
        g, V, q = a[t]
        live = i >= 0 and f[i] == i
        if live:
            u = {r if r < i else x: r for r, x in enumerate(f)
                 if r < i or a[V[r][0]][0] < a[V[i][0]][0]}
            V += tuple((s, k, tuple(u.get(x, len(V)+x) for x in m)) for s, k, m in W)
            q = p
        block.append(((g, V, q), live))
    for j in range(n):
        for (g, V, q), live in block:
            b.append((g, V, len(b)-len(block) if live and j else q))
    return b

def key(a):
    c = []
    for h, _, p in a or (): c.append(h + (c[p]-1 if p >= 0 else 0))
    return a is None, c

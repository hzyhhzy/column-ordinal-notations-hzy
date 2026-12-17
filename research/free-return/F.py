def F(n, h=4, A=()):
    for (k, _), B, f in A:
        for i, (r, C, _) in enumerate(B):
            if len(C) == i == f[i]:
                d = {x: j for j, x in enumerate(f) if B[j][0] < r}
                def u(x): return x if x < i else d.get(x, len(B) + x)
                n = F(n, k, B + tuple((s, P, tuple(map(u, p))) for s, P, p in A))
    for j in range(n if h else 0):
        n = F(n, h-1, A)
        A += (((h-1, j), A, range(len(A))),)
    return n + 1

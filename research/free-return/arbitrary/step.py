def step(h, A, n, i=None, S=()):
    if i is None:
        if not h: return
        for _ in range(n): A = A + [(h-1, A, range(len(A)))]
        return h-1, A
    k, B, f = A[n]
    if i >= len(B) or i != len(B[i][1]) or f[i] != i: return
    back = {f[j]: j for j in S if min(j, f[j]) > i}
    def u(x): return x if x < i else back.get(x, len(B) + x)
    return k, B + [(t, P, list(map(u, p))) for t, P, p in A]

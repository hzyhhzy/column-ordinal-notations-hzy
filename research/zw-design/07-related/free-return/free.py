def F(n, h=4, A=[]):
    for k, B, f in A:
        for i, (r, C, _) in enumerate(B):
            if len(C) == i == f[i]:
                back = {x: j for j, x in enumerate(f) if B[j][0] < r}
                def move(x):
                    return x if x < i else back.get(x, len(B) + x)
                n = F(n, k, B + [(s, P, list(map(move, p))) for s, P, p in A])
    if h:
        for _ in range(n):
            n = F(n, h-1, A)
            A = A + [(h-1, A, range(len(A)))]
    return n + 1

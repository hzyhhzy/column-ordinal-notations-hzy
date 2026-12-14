def children(h, A):
    for k, B, f in A:
        for i, (r, C, _) in enumerate(B):
            if len(C) == i == f[i]:
                back = {x: j for j, x in enumerate(f) if B[j][0] < r}
                def move(x):
                    return x if x < i else back.get(x, x + len(B))
                yield k, B + [(s, P, list(map(move, p))) for s, P, p in A]
    while h:
        yield h-1, A
        A = A + [(h-1, A, range(len(A)))]

from itertools import combinations


def returns(A):
    for pos, (k, B, f) in enumerate(A):
        for i, (_, C, _) in enumerate(B):
            if len(C) != i or f[i] != i:
                continue
            pairs = [(x, j) for j, x in enumerate(f) if min(j, x) > i]
            for size in range(len(pairs)+1):
                for subset in combinations(pairs, size):
                    u = dict(subset)
                    def move(x):
                        return x if x < i else u.get(x, len(B)+x)
                    tail = [(t, P, tuple(map(move, p))) for t, P, p in A]
                    yield (pos, i, subset), (k, B+tail)


def grow(h, A, n):
    assert h > 0 and n >= 0
    for _ in range(n):
        A = A + [(h-1, A, tuple(range(len(A))))]
    return h-1, A


def choose(A, pos, i, subset):
    k, B, f = A[pos]
    assert len(B[i][1]) == i == f[i]
    u = {f[j]:j for j in subset}
    assert all(min(x, j)>i for x,j in u.items())
    def move(x):
        return x if x < i else u.get(x, len(B)+x)
    return k, B + [(t, P, tuple(map(move, p))) for t, P, p in A]

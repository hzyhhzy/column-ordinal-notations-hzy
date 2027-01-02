"""Free Return. (h, A, full) includes the root iff full is true."""

from itertools import islice


def limit(n): return [(n, [], True)]


def kind(a):
    if not a: return "zero"
    return "limit" if not a[-1][2] else "successor"


def pred(a):
    *b, (h, A, _) = a
    if h: return b + [(h, A, False)]
    return b + [(k, B, True) for k, B in children(0, A)]


def expand(a, n):
    if not a: return []
    if a[-1][2]: return pred(a)
    *b, (h, A, _) = a
    count = len(list(children(0, A))) + n
    return b + [(k, B, True) for k, B in islice(children(h, A), count)]


def children(h, A):
    for k, B, f in A:
        for i, (r, C, _) in enumerate(B):
            if len(C) == i == f[i]:
                back = {x: j for j, x in enumerate(f) if B[j][0] < r}

                def move(x):
                    return x if x < i else back.get(x, x + len(B))

                yield k, B + [(s, P, list(map(move, p))) for s, P, p in A]
    while h:
        yield h - 1, A
        A = A + [(h - 1, A, range(len(A)))]

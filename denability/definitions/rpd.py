"""RPD. Each column is a set of (level, parent, root) triples."""


def limit(n): return [set(), {(k, 0, 0) for k in range(n + 1)}]


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] else "successor"


def pred(a): return a[:-1]


def expand(A, n):
    if not A or not A[-1] or not n: return A[:-1]
    x = len(A) - 1
    K, c, r = max(A[-1], key=lambda e: (e[0], e[2], e[1]))
    B = [set() for _ in range(x + n * (x - c))]
    for b in range(n + 1):

        def move(i):
            return i if i < c else i + b * (x - c)

        for j, column in enumerate(A[:-1]):
            for k, p, q in column:
                B[move(j)].update((k, move(p), u) for u in range(move(q) + 1))
        if b < n:
            for k, p, q in A[-1]:
                for u in range(move(q) + 1):
                    if k < K or k == K and u < move(r):
                        B[move(x)].add((k, move(p), u))
    return B

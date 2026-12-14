"""GWC on signed integers. Python 3.10+, no imports.

One natural number per column, with an optional dot (a minus in Python).
Compare the absolute values lexicographically. Inputs must be standard.
"""
TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural number required")
    return (1,)*n if n < 2 else (1, n)


def counts(A):
    return TOP if A is TOP else tuple(map(abs, A))


def scan(A):
    """Recover depths, final row count, tier, grade and start of the batch."""
    h = d = r = g = 0
    depths, first = [], None
    for i, a in enumerate(A):
        c = abs(a)
        u = c-h-max(2, d)
        if a < 0:
            if not g:                     # start the next tier
                d += (r == 0)
                r, first = r+1, None
            elif first is None:           # a sibling of the previous column
                first = i-1
        elif r and u > 0:
            if u < r:
                r, first = u, None
        else:
            h = min(c-1, h+1)
            d, r, first = c-h-1, 0, None
        g = c-h-max(2, d)-r if r else 0
        depths.append(h)
    return depths, d, r, g, first


def options(V, W, i, R):
    """V[i] holds slots, W[i] the strength of each incoming injection."""
    offers = set()
    for (t, f), s in W[i].items():
        if s:
            offers.add((t, s, f))
        for j, k in enumerate(V[t]):
            if k > 0 and V[i][f[j]] > 0:
                M = tuple(l if l < j else f[l] if abs(x) < k else -1
                          for l, x in enumerate(V[t]))
                offers.add((t, R, M))

    def covers(above, below):
        t, s, M = above
        u, a, N = below
        return (above != below and t == u and s >= a
                and all(y < 0 or x == y for x, y in zip(M, N)))

    return [v for v in sorted(offers) if not any(covers(o, v) for o in offers)]


def targets(A, d, r, first):
    """Rebuild only the active part, starting at its first pair of siblings."""
    if first is None:
        return ()
    b = abs(A[-1])-1
    # Rows still indistinguishable at this depth can travel as one.
    D = min(d, 2+sum(abs(a) == b for a in A[first:]))
    packet = tuple(range(1, D+1))
    V, W = {}, {}
    for i in range(first, len(A)):
        c = abs(A[i])
        if i == first:
            start = abs(A[i-1])+1
            v, w = (), {}
        elif A[i] < 0:
            start = abs(A[i-1])
            v = V[i-1]
            w = {**W[i-1], (i-1, tuple(range(len(v)))): r+2}
        else:                             # the (i-p)-th return from p
            t, s, M = table[i-p-1]
            start = abs(A[t])
            v, w = list(V[t]), W[t].copy()
            inv = {j: k for k, j in enumerate(M) if j >= 0}
            for j, x in enumerate(V[p]):
                if j not in inv:
                    inv[j] = len(v)
                    v.append(-abs(x))
            for (u, f), a in W[p].items():
                key = u, tuple(inv[j] for j in f)
                w[key] = max(w.get(key, 0), min(a, s-1))
        V[i] = tuple(v) + packet*(start-max(c, b+1))
        W[i] = w
        if c == b or i == len(A)-1:
            p, table = i, options(V, W, i, r+2)
    return tuple(abs(A[t]) for t, s, M in table)


def expand(A, n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    if A is TOP:
        return seed(n)
    if not A or not n or A[-1] == 1:
        return A[:-1]

    H, d, r, g, first = scan(A)
    B, y = A[:-1], abs(A[-1])-1
    if not d:
        p = len(B)-1
        while H[p] != H[-1]-1:
            p -= 1
        return B + ((y,) + B[p+1:])*n
    if not g:
        if r <= 1:
            z = d-r
            sign = -1 if z else 1
            return B + (y,) + tuple(sign*(y+i+(z == 1)) for i in range(1, n))
        return B + tuple(range(y, y+n+r-1))
    B += (-y if A[-1] < 0 else y,)
    if g > 1:
        return B + (-y,)*(n-1)
    return B + targets(A, d, r, first) + (y,)*(n-1)


if __name__ == "__main__":
    A = seed(4)
    for n in (3, 2, 2, 1, 1):
        A = expand(A, n)
        print(A, "->", counts(A))

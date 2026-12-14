"""GWC-B on signed integers. Python 3.10+, no imports.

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


def options(A, V, W, i, R, b):
    """A wire supplies its own cuts, independently of every other wire."""
    offers = set()
    single = len({t for t, f in W[i]}) == 1
    for (t, f), s in W[i].items():
        if single or abs(A[t]) == b+1:
            if s or any(k > 0 and V[i][f[j]] > 0 for j, k in enumerate(V[t])):
                offers.add((t, 0, ()))
            continue
        if s:
            offers.add((t, s, f))
        high = 0 if s < R else V[t][-1]
        for j in reversed(range(len(f))):
            k = V[t][j]
            if k > high and V[i][f[j]] > 0:
                high = k
                M = tuple(l if l < j else f[l] if abs(x) < k else -1
                          for l, x in enumerate(V[t]))
                offers.add((t, R, M))
    return sorted(offers)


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
            # Same-size sources are from this batch. Only its last sibling stays.
            w = {e: a for e, a in W[i-1].items() if len(e[1]) < len(v)}
            w[i-1, tuple(range(len(v)))] = r+2
        elif i-p > len(table):            # a new copy of the same return block
            V[i], W[i], p = V[p], W[p], i
            continue
        else:
            t, s, M = table[i-p-1]
            start = abs(A[t])
            v, w = list(V[t]), W[t].copy()
            if s:
                inv = {j: k for k, j in enumerate(M) if j >= 0}
                for j, x in enumerate(V[p]):
                    if j not in inv:
                        inv[j] = len(v)
                        v.append(-abs(x))
                for (u, f), a in W[p].items():
                    if u != t:
                        key = u, tuple(inv[j] for j in f)
                        w[key] = max(w.get(key, 0), min(a, s-1))
        V[i] = tuple(v) + packet*(start-max(c, b+1))
        W[i] = w
        if c == b or i == len(A)-1:
            p, table = i, options(A, V, W, i, r+2, b)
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
        return B + tuple(range(y, y+n*(r-1)))
    B += (-y if A[-1] < 0 else y,)
    if g > 1:
        return B + (-y,)*(n-1)
    back = targets(A, d, r, first)
    return B + back + ((y,) + back)*(n-1)


if __name__ == "__main__":
    A = seed(3)
    for n in (3, 3, 2, 3, 1):
        A = expand(A, n)
        print(A, "->", counts(A))

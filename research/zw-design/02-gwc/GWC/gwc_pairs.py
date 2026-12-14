"""GWC with two integers per column. Python 3.10+, no imports.

A nonpositive tag sets the tier to its opposite. A positive tag is a
backward distance inside this tier. Only a return needs the wiring table.
"""
TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural number required")
    return ((1, 0),) * n if n < 2 else ((1, 0), (n, 0))


def counts(A):
    return TOP if A is TOP else tuple(c for c, _ in A)


def scan(A):
    """Decode the depths, rows, tier and remaining grade from left to right."""
    h = d = r = 0
    depths = []
    for c, tag in A:
        if tag:
            if not r:
                d += 1
            if tag < 0:
                r = -tag
        else:
            h = min(h+1, c-1)
            d, r = c-h-1, 0
        depths.append(h)
    g = c-h-max(2, d)-r if r else 0
    return depths, d, r, g


def choices(S, W, V, R):
    """Keep maximal options per source. A missing image is -1."""
    candidates = set()
    for (t, f), s in W.items():
        if s:
            candidates.add((t, s, f))
        for j, k in enumerate(V[t]):
            if k > 0 and S[f[j]] > 0:
                M = tuple(l if l < j else f[l] if abs(b) < k else -1
                          for l, b in enumerate(V[t]))
                candidates.add((t, R, M))

    def beats(o, p):
        t, a, M = o
        u, b, N = p
        return (t == u and a >= b and o != p and
                all(y < 0 or x == y for x, y in zip(M, N)))

    return sorted(p for p in candidates if not any(beats(o, p) for o in candidates))


def return_counts(A, d, r):
    """Read just the final group. V holds signed slots and W incoming wires."""

    b = A[-1][0]-1
    first = len(A)-1
    while A[first][1] > 0:
        first -= 1
    # Unsplit bottom rows travel together. Each return can separate just one.
    depth = sum(c == b for c, a in A[first:]) + 1
    packet = tuple(range(1, min(d, depth+1)+1))
    V, W, L = {}, {}, {}
    for i in range(first, len(A)):
        c, a = A[i]
        p = i-a
        if i == first:                     # fresh grade on a ladder
            start = A[i-1][0]+1
            v, w = (), {}
        elif A[p][0] > b:                  # next in a growth batch
            start = A[p][0]
            v = V[p]
            w = {**W[p], (p, tuple(range(len(v)))): r+2}
        else:                              # the a-th return at p
            t, s, M = L[p][a-1]
            start = A[t][0]
            v, w = list(V[t]), W[t].copy()
            inv = {j: k for k, j in enumerate(M) if j >= 0}
            for j, k in enumerate(V[p]):
                if j not in inv:
                    inv[j] = len(v)
                    v.append(-abs(k))
            for (u, f), q in W[p].items():
                key = u, tuple(inv[j] for j in f)
                w[key] = max(w.get(key, 0), min(q, s-1))
        V[i] = tuple(v) + packet * (start-max(c, b+1))
        W[i] = w
        if c == b or i == len(A)-1:
            L[i] = choices(V[i], W[i], V, r+2)
    return [A[t][0] for t, s, M in L[len(A)-1]]


def expand(A, m):
    if type(m) is not int or m < 0:
        raise ValueError("natural index required")
    if A is TOP:
        return seed(m)
    if not A or not m or A[-1][0] == 1:
        return A[:-1]

    B, (c, a) = A[:-1], A[-1]
    H, d, r, g = scan(A)
    h = H[-1]
    if not d:
        p = len(B)-1
        while H[p] != h-1:
            p -= 1
        return B + (((c-1, 0),) + B[p+1:]) * m
    if not g:
        if r <= 1:
            z = d-r
            base = c-1 + int(z == 1)
            return B + ((c-1, 0),) + tuple((base+i, -i if z else 0) for i in range(1, m))
        return B + tuple((c-1+i, 1-r) for i in range(m+r-1))
    B += ((c-1, a),)
    if g > 1:
        return B + ((c-1, 1),) * (m-1)
    back = tuple((v, j) for j, v in enumerate(return_counts(A, d, r), 1))
    return B + back + ((c-1, -r),) * (m-1)


if __name__ == "__main__":
    A = seed(4)
    for n in (3, 2, 2, 1, 1):
        A = expand(A, n)
        print(A, "->", counts(A))

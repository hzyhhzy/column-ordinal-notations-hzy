"""ZW-r. Each column holds a positive height and a table of return addresses."""


def limit(n): return [(h, []) for h in range(1, n + 1)]


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1][0] > 1 else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    if not a: return []
    *b, (h, W) = a
    if h == 1 or n == 0: return b
    if h > 2:
        cuts = [-1] + [j for j, (_, _, m) in enumerate(W) if len(m) == j]
        for j in range(n):
            i = cuts[j] if j < len(cuts) else len(W) - 1
            b.append((h - 1, W))
            W = W + [(b[-1], i, range(len(W)))]
        return b
    block = [(1, [])]
    for (g, V), i, f in W:
        if i >= 0 and f[i] == i:
            p = {
                j if j < i else x: j
                for j, x in enumerate(f)
                if j < i or V[j][0][0] < V[i][0][0]
            }
            V = V + [(t, k, [p.get(x, len(V) + x) for x in m]) for t, k, m in W]
        block.append((g, V))
    return b + block * n

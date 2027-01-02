"""TBMS. A column consists of (value, height expression) runs, bottom first.
A vertical coordinate is a list of height expressions in Cantor normal form.
"""

from bisect import bisect_left, bisect_right


ONE = [[]]


def limit(n):
    t = ONE
    for _ in range(n):
        t = [[], [(1, t)]]
    return t


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    if not a or not a[-1]: return a[:-1]
    col = a[-1]
    x, h = col[-1]
    if h != ONE:
        smaller = expand(h, n)
        cuts = [i for i, c in enumerate(smaller) if not c] + [len(smaller)]
        return a[:-1] + [col[:-1] + [(x, smaller[i:j]) for i, j in zip(cuts, cuts[1:])]]

    v = list(map(levels, a))
    p = parents(a, v)
    r = p[-1][-1]
    offset = []
    for j, (x, h) in enumerate(col):
        k = bisect_right(v[r], v[-1][j - 1] if j else [])
        diff = x - (a[r][k][0] if k < len(a[r]) else 0)
        if diff <= 0:
            break
        offset.append((diff, h))
    # Mark how far the translation rises in each copy.
    bounds = [[] for _ in a]
    bounds[r] = v[-1][-2] if len(col) > 1 else []
    for i in range(r + 1, len(a) - 1):
        pos = []
        for j, high in enumerate(v[i]):
            parent = p[i][j]
            if parent < r or pos >= bounds[parent]:
                break
            if high >= bounds[parent]:
                pos = bounds[parent]
                break
            pos = high
        bounds[i] = pos
    result = a[:-1]
    for k in range(1, n + 1):
        for i in range(r, len(a) - 1):
            part = merge(offset, [(0, h) for h in bounds[i]], True)
            result.append(merge(a[i], [(k * x, h) for x, h in part]))
    return result


def levels(col):
    out = []
    pos = []
    for _, h in col:
        while pos and pos[-1] < h:
            pos.pop()
        pos.append(h)
        out.append(pos.copy())
    return out


def parents(a, v):
    rows = []
    for i, c in enumerate(a):
        row = []
        p = i - 1
        for j, (x, _) in enumerate(c):
            pos = v[i][j - 1] if j else []
            while p >= 0:
                k = bisect_right(v[p], pos)
                if k >= len(a[p]) or a[p][k][0] < x:
                    break
                if j == 0:
                    p -= 1
                else:
                    p = rows[p][bisect_left(v[p], pos)]
            if p < 0:
                break
            row.append(p)
        rows.append(row)
    return rows


def merge(a, b, truncate=False):
    """Walk the two lists of runs together. Retain only their overlap for a cut."""
    i = j = 0
    out = []
    while i < len(a) and j < len(b):
        x, h = a[i]
        y, k = b[j]
        out.append((x + y, min(h, k)))
        i += int(h <= k)
        j += int(k <= h)
    return out if truncate else out + a[i:] + b[j:]

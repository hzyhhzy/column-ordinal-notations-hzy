"""Exact horizontal and vertical changes of parameters. No search in these maps."""
from math import comb

from mcs_omega import expand, seed


def row(t, m):
    if t < 1 or m < 0:
        raise ValueError("require t >= 1, m >= 0")
    return expand(seed(t + 3), m)


def height(cell):
    h, f = cell
    return max(h - f[0][0], 0)


def order(a):
    return max((height(t) for w in a for t in w), default=0)


def offsets(a, t):
    d = []
    for j, w in enumerate(a):
        s = d[-1] + 1 if w and height(w[0]) == t else 0
        if s:
            assert w[0] == (j - s + t, ((j - s, j),))
        assert all(height(cell) < t for cell in w[bool(s):])
        d.append(s)
    return d


def lift(a, r):
    """Vertical shift where all cells still have positive order."""
    assert all(height(cell) for w in a for cell in w)
    return tuple(tuple((h + r, f) for h, f in w) for w in a)


def stretch(a, t, r, slot=1):
    """Add r positions to offset slot in EVERY group; no FS calls."""
    assert slot > 0 and r >= 0
    offset = offsets(a, t)
    widths = [r + 1 if v == slot else 1 for v in offset]
    pos = [0]
    for width in widths:
        pos.append(pos[-1] + width)
    out = []
    for j, w in enumerate(a):
        for k in range(widths[j]):
            new = []
            for h, f in w:
                c = f[0][0]
                if h == c + t:
                    new.append((pos[c] + t, ((pos[c], pos[j] + k),)))
                    continue
                grade = pos[h] if h <= c else pos[c] + h - c
                pairs = []
                for u, v in f:
                    assert offset[u] == offset[v]
                    size = k + 1 if v == j else widths[v]
                    pairs.extend((pos[u] + s, pos[v] + s) for s in range(size))
                new.append((grade, tuple(pairs)))
            out.append(tuple(new))
    return tuple(out)


def walk(a, path):
    for n in path:
        a = expand(a, n)
    return a


def front(t, m, path):
    """Return (last index, span, first source, superscript).

    None for the last three means the remaining column is empty.
    The map is z -> z+span from first source to last index minus span.
    Runtime depends on path length and integer bit lengths, not diagram area.
    """
    k = len(path)
    if t < 1 or k > m or any(i < 0 for i in path):
        raise ValueError("requires t >= 1 and at most m nonnegative indices")
    x = m-k
    positive = [i for i in path if i]
    if not positive:
        return (x,x,0,t) if x else (0,None,None,None)
    span = m - next(j for j, v in enumerate(path) if v)
    for b in positive[:t-1]:
        span *= b
        x += span
    if len(positive) < t:
        return x, span, 0, t-len(positive)
    tail = positive[t-1:]
    x += sum(tail)*span
    if tail[0] == 1:
        return x, span, sum(tail[1:])*span, 0
    c = (sum(tail)-len(tail))*span
    h = (tail[0]-1)*span - (len(tail)-1)
    assert 1 <= h <= c
    return x, span, c, h


def seam_cost(m, b):
    """Ticks to empty (not delete) column b*m in P_(1,m)[b]."""
    if m < 1 or b < 1:
        raise ValueError("m and b must be positive")
    total = 0
    for a in range(1, b+1):
        R = (a-1)*m + 1
        d = b-a
        for l in range(min(a-1, d)+1):
            total += (a-l)*comb(d, l)*R**(d-l+1)
    return total


def block_counts(t, m, b):
    """Return the first and the common remaining countdown in block b.

    Each block of P_(t,m)[n] has size m. For m=1 there is no interior.
    """
    if min(t, m, b) < 1:
        raise ValueError("t, m, b must be positive")
    if t >= 2:
        return t+1, (t+1)*(b*m+t+1)+1 if m > 1 else None
    T = seam_cost(m,b)
    interior = T + 2 + seam_cost(m,b+1) - b*(b*m+1) if m > 1 else None
    return T+1, interior


def gap_path(t, m, n=2):
    """Expose a gap of length m with at least n-1 losses on the next [1]."""
    if t < 1 or m < 2 or n < 2:
        raise ValueError("require t >= 1, m >= 2, n >= 2")
    return [1]*(t-1) + [2] + [1]*(m-1) + [n] + [0]*(m-1) + [1] + [0]*(m-2)

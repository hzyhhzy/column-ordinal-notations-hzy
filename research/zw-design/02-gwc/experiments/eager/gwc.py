"""GWC (Graded Wire Columns). Exact rules for standard words, Python 3.10+.

A word is a tuple of columns. Wires refer to earlier columns. Common prefixes
are immutable. A positive slot is marked. Its absolute value is the row.
"""
from dataclasses import dataclass, replace


@dataclass(frozen=True, eq=False)
class Column:
    h: int                     # depth
    d: int = 0                 # rows, zero for ordinary columns
    r: int = 0                 # tier
    g: int = 0                 # grade
    slots: tuple = ()          # a word on ±1, ..., ±d
    wires: tuple = ()          # (source, strength, tuple of images)

    @property
    def digit(self):
        if self.r:
            return self.h + max(2, self.d) + self.r + self.g
        return self.h + self.d + 1


TOP = None


def seed(n):
    return (Column(0),) * n if n < 2 else (Column(0), Column(1, n-2))


def counts(A):
    return TOP if A is TOP else tuple(x.digit for x in A)


def connect(x, s, f):
    """Include all the wires coming through x."""
    yield x, s, f
    for t, a, b in x.wires:
        yield t, min(s, a), tuple(f[j] for j in b)


def offers(x):
    """A positive-to-positive match releases a cut before that slot."""
    for t, s, f in x.wires:
        if not t.g:
            continue
        if s:
            yield t, s, frozenset(enumerate(f))
        for i, k in enumerate(t.slots):
            if k > 0 and x.slots[f[i]] > 0:
                older = {(j, j) for j in range(i)}
                lower = {(j, f[j]) for j, v in enumerate(t.slots) if abs(v) < k}
                yield t, x.r + 2, frozenset(older | lower)


def returns(A):
    """Keep the maximal offers. Read the images in each row in input order."""
    groups = {}
    for t, s, M in offers(A[-1]):
        L = groups.setdefault(t, [])
        if not any(a >= s and M <= N for a, N in L):
            L[:] = [(a, N) for a, N in L if a > s or not N.issubset(M)]
            L.append((s, M))
    pos = {t: i for i, t in enumerate(A)}
    for t in sorted(groups, key=pos.get):
        def order(offer):
            s, M = offer
            rows = [[] for _ in range(t.d)]
            for i, j in sorted(M):
                rows[abs(t.slots[i])-1].append(j)
            return s, rows

        for s, M in sorted(groups[t], key=order):
            yield t, s, M


def restore(p, t, s, M):
    """Keep t, identify paired slots and append the rest as negative slots."""
    slots = list(t.slots)
    inv = {j: i for i, j in M}
    for j, v in enumerate(p.slots):
        if j not in inv:
            inv[j] = len(slots)
            slots.append(-abs(v))
    f = tuple(inv[j] for j in range(len(p.slots)))
    wires = dict.fromkeys(t.wires + tuple(connect(p, s-1, f)))
    return replace(t, slots=tuple(slots), wires=tuple(wires))


def expand(A, m):
    """Return A[m]. Nothing is truncated."""
    if type(m) is not int or m < 0:
        raise ValueError("natural index required")
    if A is TOP:
        return seed(m)
    if not A or not m or not A[-1].h:
        return A[:-1]

    x, B = A[-1], A[:-1]
    h, d, r = x.h, x.d, x.r
    if not d:
        j = len(B) - 1
        while B[j].h != h-1:
            j -= 1
        return B + ((Column(h-1),) + B[j+1:]) * m
    if not x.g:
        if r <= 1:
            b, z = h + r, d - r
            first = Column(b, max(0, z-1))
            rest = (Column(b, z, i) if z else Column(b+i) for i in range(1, m))
            return B + (first, *rest)
        return B + tuple(Column(h, d, r-1, i) for i in range(m+r-1))

    p = last = replace(x, g=x.g-1)
    out = [p]
    out.extend(restore(p, *item) for item in returns(A))
    for _ in range(m-1):
        identity = tuple(range(len(last.slots)))
        last = replace(p, slots=p.slots + tuple(range(1, d+1)),
                       wires=tuple(connect(last, r+2, identity)))
        out.append(last)
    return B + tuple(out)


if __name__ == "__main__":
    for i in range(6):
        a = expand(seed(4), i)
        print(i, counts(a), "->", counts(expand(a, 2)))

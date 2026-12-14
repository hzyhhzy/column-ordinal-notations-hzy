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
    if type(n) is not int or n < 0:
        raise ValueError("natural number required")
    return (Column(0),) * n if n < 2 else (Column(0), Column(1, n-2))


def counts(A):
    return TOP if A is TOP else tuple(x.digit for x in A)


def offers(x):
    """A positive-to-positive match releases a cut before that slot."""
    for t, s, f in x.wires:
        if s:
            yield t, s, f
        for i, k in enumerate(t.slots):
            if k > 0 and x.slots[f[i]] > 0:
                cut = tuple(j if j < i else f[j] if abs(v) < k else -1
                            for j, v in enumerate(t.slots))
                yield t, x.r+2, cut


def covers(a, b):
    """-1 is a hole. Does pairing a include every pair of b?"""
    return all(v == -1 or u == v for u, v in zip(a, b))


def returns(A):
    groups = {}
    for t, s, f in offers(A[-1]):
        L = groups.setdefault(t, [])
        if not any(a >= s and covers(b, f) for a, b in L):
            L[:] = [(a, b) for a, b in L if a > s or not covers(f, b)]
            L.append((s, f))
    pos = {t: i for i, t in enumerate(A)}
    for t in sorted(groups, key=pos.get):
        for s, f in sorted(groups[t]):
            yield t, s, f


def restore(x, t, s, M):
    """Keep t, identify paired slots and append the rest as negative slots."""
    slots = list(t.slots)
    inv = {j: i for i, j in enumerate(M) if j >= 0}
    for j, v in enumerate(x.slots):
        if j not in inv:
            inv[j] = len(slots)
            slots.append(-abs(v))
    best = {(u, f): a for u, a, f in t.wires}
    for u, a, f in x.wires:
        key = u, tuple(inv[j] for j in f)
        best[key] = max(best.get(key, 0), min(a, s-1))
    wires = tuple((u, a, f) for (u, f), a in best.items())
    return replace(t, slots=tuple(slots), wires=wires)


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

    if x.g == 1:              # returns need no new targets
        blank = Column(h, d, r)
        back = tuple(restore(x, *item) for item in returns(A))
        return B + (blank,) + back + (blank,) * (m-1)

    # All copies get the same new marked slots. Later copies see earlier ones.
    slots = x.slots + tuple(range(1, d+1))
    identity = tuple(range(len(slots)))
    out, wires = [], x.wires
    for _ in range(m):
        y = replace(x, g=x.g-1, slots=slots, wires=wires)
        out.append(y)
        wires += ((y, r+2, identity),)
    return B + tuple(out)


if __name__ == "__main__":
    for i in range(6):
        a = expand(seed(4), i)
        print(i, counts(a), "->", counts(expand(a, 2)))

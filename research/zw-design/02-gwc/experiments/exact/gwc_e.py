"""GWC-E, stacked returns. Python 3.10+. Standard words only."""
from dataclasses import dataclass, replace


@dataclass(frozen=True, eq=False)
class Column:
    h: int                       # depth
    d: int = 0                   # number of rows
    r: int = 0                   # tier
    g: int = 0                   # grade
    k: int = 0                   # distance from root, counting a gate i as i+2
    i: int = 0                   # index of a terminal column
    slots: tuple = ()            # positive slots are marked
    wires: frozenset = frozenset()

    @property
    def digit(self):
        if self.r:
            return self.h + max(2, self.d) + self.r + self.k + self.g + self.i
        return self.h + self.d + 1


TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural number required")
    return (Column(0),)*n if n < 2 else (Column(0), Column(1, n-2))


def counts(A):
    return TOP if A is TOP else tuple(x.digit for x in A)


def options(x):
    """One direct return and possibly one marked cut per row."""
    for t, s, f in x.wires:
        if s:
            yield t, s, f
        high = x.d if s == x.r+2 else 0
        for i in reversed(range(len(f))):
            k = t.slots[i]
            if k > high and x.slots[f[i]] > 0:
                high = k
                M = tuple(j if j < i else f[j] if abs(v) < k else -1
                          for j, v in enumerate(t.slots))
                yield t, x.r+2, M


def glue(x, t, a, M):
    """Restore t. Carry the wires from all other sources into this copy."""
    slots = list(t.slots)
    image = {j: i for i, j in enumerate(M) if j >= 0}
    for i, v in enumerate(x.slots):
        if i not in image:
            image[i] = len(slots)
            slots.append(-abs(v))
    best = {(u, f): s for u, s, f in t.wires}
    for u, s, f in x.wires:
        if u is not t:
            key = u, tuple(image[j] for j in f)
            best[key] = max(best.get(key, 0), min(s, a-1))
    wires = frozenset((u, s, f) for (u, f), s in best.items())
    return replace(t, slots=tuple(slots), wires=wires)


def expand(A, n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    if A is TOP:
        return seed(n)
    if not A or not n or not A[-1].h:
        return A[:-1]

    B, x = A[:-1], A[-1]
    h, d, r = x.h, x.d, x.r
    if not d or (not x.g and x.k):
        j = len(B)-1
        while (B[j].k if d else B[j].h) >= (x.k if d else h):
            j -= 1
        first = B[j] if d else Column(h-1)
        return B + ((first,) + B[j+1:])*n
    if not x.g:
        if r <= 1:
            b, z = h+r, d-r
            first = Column(b, max(0, z-1))
            rest = (Column(b, z, i) if z else Column(b+i) for i in range(1, n))
            return B + (first, *rest)
        q = r-1
        return B + tuple(Column(h, d, q, i) for i in range(n))

    if x.g == 1:
        if x.i:
            return B + tuple(replace(x, k=x.k+(x.i+1)*j, i=x.i-1) for j in range(n))
        pos = {t: j for j, t in enumerate(B)}
        back = sorted(set(options(x)), key=lambda v: (pos[v[0]], v[1], v[2]))
        block = [Column(h, d, r, k=x.k)]
        block.extend(replace(glue(x, *v), k=x.k+1) for v in back)
        return B + tuple(replace(c, k=c.k+j) for j in range(n) for c in block)

    # The final batch numbers its copies. Higher batches link adjacent copies.
    slots = x.slots + tuple(range(1, d+1))
    first = replace(x, g=x.g-1, slots=slots)
    if first.g == 1:
        return B + tuple(replace(first, i=j) for j in range(n))
    f = tuple(range(len(slots)))
    batch = [first]
    for _ in range(1, n):
        line = (batch[-1], r+2, f)
        batch.append(replace(first, wires=x.wires | {line}))
    return B + tuple(batch)


if __name__ == "__main__":
    for n in range(6):
        print(n, counts(expand(seed(4), n)))

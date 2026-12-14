"""GWC-L, the local growth rule. Python 3.10+. Standard words only."""
from dataclasses import dataclass, replace


@dataclass(frozen=True, eq=False)
class Column:
    h: int                       # depth
    d: int = 0                   # number of rows
    r: int = 0                   # tier
    g: int = 0                   # grade
    slots: tuple = ()            # positive slots are marked
    wires: frozenset = frozenset()

    @property
    def digit(self):
        if self.r:
            return self.h + max(2, self.d) + self.r + self.g
        return self.h + self.d + 1


TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural number required")
    return (Column(0),)*n if n < 2 else (Column(0), Column(1, n-2))


def counts(A):
    return TOP if A is TOP else tuple(x.digit for x in A)


def options(x):
    """Each wire works independently. Keep a cut at a new row maximum."""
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
    """Keep t. Identify matched slots. Append the rest unmarked."""
    slots = list(t.slots)
    image = {j: i for i, j in enumerate(M) if j >= 0}
    for i, v in enumerate(x.slots):
        if i not in image:
            image[i] = len(slots)
            slots.append(-abs(v))
    moved = {(u, min(s, a-1), tuple(image[j] for j in f)) for u, s, f in x.wires}
    return replace(t, slots=tuple(slots), wires=t.wires | moved)


def expand(A, n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    if A is TOP:
        return seed(n)
    if not A or not n or not A[-1].h:
        return A[:-1]

    B, x = A[:-1], A[-1]
    h, d, r = x.h, x.d, x.r
    if not d:
        j = len(B)-1
        while B[j].h != h-1:
            j -= 1
        return B + ((Column(h-1),) + B[j+1:])*n
    if not x.g:
        if r <= 1:
            b, z = h+r, d-r
            first = Column(b, max(0, z-1))
            rest = (Column(b, z, i) if z else Column(b+i) for i in range(1, n))
            return B + (first, *rest)
        return B + tuple(Column(h, d, r-1, i) for i in range(n+r-1))

    if x.g == 1:
        blank = Column(h, d, r)
        pos = {t: i for i, t in enumerate(B)}
        back = sorted(set(options(x)), key=lambda v: (pos[v[0]], v[1], v[2]))
        return B + (blank,) + tuple(glue(x, *v) for v in back) + (blank,)*(n-1)

    # Every new copy sees the same old wires and at most one new wire.
    slots = x.slots + tuple(range(1, d+1))
    f = tuple(range(len(slots)))
    first = replace(x, g=x.g-1, slots=slots)
    batch = [first]
    for _ in range(1, n):
        line = (batch[-1], r+2, f)
        batch.append(replace(first, wires=x.wires | {line}))
    return B + tuple(batch)


if __name__ == "__main__":
    for n in range(6):
        print(n, counts(expand(seed(4), n)))

"""GWC-S. Exact rule on standard words. Python 3.10+."""
from dataclasses import dataclass, replace


@dataclass(frozen=True, eq=False)
class Task:
    g: int                              # live grade, at least 2
    slots: tuple = ()                   # signed row numbers
    wires: frozenset = frozenset()      # (source, strength, position map)
    wait: int = 0                       # pauses of a grade-2 task


@dataclass(frozen=True)
class Column:
    h: int
    d: int = 0
    r: int = 0
    live: tuple = ()                    # independent tasks
    pending: tuple = ()                 # saved packets, rightmost first

    @property
    def g(self):
        return max((t.g for t in self.live), default=int(bool(self.pending)))

    @property
    def digit(self):
        if self.r:
            return self.h + max(2, self.d) + self.r + self.g
        return self.h + self.d + 1


TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    return (Column(0),)*n if n < 2 else (Column(0), Column(1, n-2))


def counts(A):
    return TOP if A is TOP else tuple(x.digit for x in A)


def options(x, full):
    """Use each positive edge and any visible record-high row cuts."""
    for t, s, f in x.wires:
        if s:
            yield t, s, f
        high = 0
        if s == full:
            continue
        for j in reversed(range(len(f))):
            k = t.slots[j]
            if k > high and x.slots[f[j]] > 0:
                high = k
                cut = tuple(i if i < j else f[i] if abs(v) < k else -1
                            for i, v in enumerate(t.slots))
                yield t, full, cut


def restore(x, t, s, cut):
    """Keep t's own wires and bring in the wires from the other sources."""
    v = list(t.slots)
    image = {j: i for i, j in enumerate(cut) if j >= 0}
    for j, row in enumerate(x.slots):
        if j not in image:
            image[j] = len(v)
            v.append(-abs(row))
    w = {(u, f): a for u, a, f in t.wires}
    for u, a, f in x.wires:
        if u is not t:
            key = u, tuple(image[j] for j in f)
            w[key] = max(w.get(key, 0), min(a, s-1))
    return Task(t.g, tuple(v), frozenset((u, a, f) for (u, f), a in w.items()))


def call(tasks, full):
    for x in tasks:
        if x.wait:
            yield replace(x, wait=x.wait-1)
        else:
            for offer in options(x, full):
                yield restore(x, *offer)


def grow(x, i, prev, rows, full):
    if x.g == 2:
        return replace(x, wait=x.wait+i)
    v = x.slots + rows
    w = x.wires
    if i:
        w = w | {(prev, full, tuple(range(len(v))))}
    return Task(x.g-1, v, w)


def blank(h, d, r, g=0):
    return Column(h, d, r, (Task(g),) if g >= 2 else (), ((),) if g == 1 else ())


def expand(A, n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    if A is TOP:
        return seed(n)
    if not A or not n or not A[-1].h:
        return A[:-1]
    B, x = A[:-1], A[-1]
    h, d, r, g = x.h, x.d, x.r, x.g
    if not d:
        j = len(B)-1
        while B[j].h != h-1:
            j -= 1
        return B + ((Column(h-1),) + B[j+1:])*n
    if not g:
        if r <= 1:
            b, z = h+r, d-r
            first = Column(b, max(0, z-1))
            rest = (Column(b, z, i) if z else Column(b+i) for i in range(1, n))
            return B + (first, *rest)
        q = r-1
        return B + tuple(blank(h, d, q, i) for i in range(q*n))
    if g == 1:
        y = Column(h, d, r, x.pending[-1], x.pending[:-1])
        block = (blank(h, d, r), y) if y.g else (blank(h, d, r),)
        return B + block*n
    if g == 2:
        R = tuple(call(x.live, r+2))
        return B + tuple(Column(h, d, r, (), x.pending+(R,)*i)
                         for i in range(1, n+1))
    rows = tuple(range(1, d+1))
    batch = []
    prev = x.live
    for i in range(n):
        prev = tuple(grow(t, i, p, rows, r+2) for t, p in zip(x.live, prev))
        batch.append(Column(h, d, r, prev, x.pending))
    return B + tuple(batch)


if __name__ == "__main__":
    A = seed(3)
    for i in (3, 5, 2, 2, 1, 1, 1, 2, 3):
        A = expand(A, i)
        print(i, counts(A))

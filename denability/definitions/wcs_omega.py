"""WCS, a column notation. The empty tuple is zero.

Slots are column indices. Each column inherits the slots and raw wires
of its base. A mark is a slot where base == source. Slot 0 is absent.
"""

from typing import NamedTuple
from collections import defaultdict


class Column(NamedTuple):
    height: tuple[int, int]  # (layer, row), bottom (0, 0)
    level: int  # type of the slot
    base: int
    source: int
    wire: tuple[tuple[int, int], ...]

    def marked(self):
        return self.base == self.source


BOTTOM = (0, 0)
ONE = Column(BOTTOM, 0, 0, 0, ())


def limit(n):
    if n <= 1:
        return (ONE,) * n
    return ONE, Column((n - 1, 1), 1, 0, 0, ())


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1].height != BOTTOM else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    if not a or n == 0 or a[-1].height == BOTTOM: return a[:-1]
    x = parent = len(a) - 1
    h = a[x].height
    out = [*a[:-1], a[x]._replace(height=lowered(h))]
    back = controls(a)
    for j in range(1, n):
        row = lowered(h, j)
        diag = tuple((p, p) for p in slots(out, parent) if out[p].level <= cap(row))
        out.append(Column(row, min(j, cap(row)), parent, parent, diag))
        parent = len(out) - 1
        jump = next(back, None)
        if jump:
            t, m, z = jump
            rev = {(v, u) for u, v in m}
            rev.add((z, len(out)))
            out.append(Column(a[t].height, a[z].level, t, x, tuple(sorted(rev))))
    return tuple(out)


def slots(a, t):
    result = []
    while t:
        result.append(t)
        t = a[t].base
    return tuple(reversed(result))


def lowered(height, j=0):
    d, r = height
    if r > 1:
        return d, r - 1
    return (d - 1, j + 1) if d > 1 else BOTTOM


def cap(height):
    return max(1, height[0])


def links(a):
    """Raw and derived links into x, before testing the height condition.
    Trace a mark and, when required, an argument along the SAME path.
    Crossing a base merely inherits a link. Only a wire can start one.
    """
    x = len(a) - 1
    live = slots(a, x)
    pending = [set() for _ in a]
    for p in live:
        if a[p].marked():
            k = a[p].level
            for v in live if k > 1 else (0,):
                if a[v].level == k - 1:
                    pending[x].add((p, v, p, v))
        yield a[p].source, a[p].wire

    for i in range(x, 0, -1):
        if not pending[i]:
            continue
        _, _, b, t, wire = a[i]
        pre = defaultdict(list)
        pre[0] = [0]
        for u, v in wire:
            pre[v].append(u)
        for p, v, f, g in pending[i]:
            if i not in (f, g):
                pending[b].add((p, v, f, g))
            for e in pre[f]:
                for u in pre[g]:
                    pending[t].add((p, v, e, u))
                    if e == p:
                        diag = {(w, w) for w in live if w < p}
                        yield t, tuple(sorted(diag | ({(u, v)} if v else set())))


def controls(a):
    """Newest source first; then lexicographic relations, slot order outside."""
    h = a[-1].height
    k = cap(lowered(h))
    pairs = {
        (t, tuple((i, j) for i, j in m if a[i].level <= k))
        for t, m in links(a)
        if a[t].height >= h
    }
    by_source = sorted(pairs, key=lambda p: (-p[0], p[1]))
    for z in slots(a, len(a) - 1):
        if a[z].level <= k:
            for t, m in by_source:
                yield t, m, z

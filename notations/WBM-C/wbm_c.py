"""WBM-C, wired Bashicu matrices with Cantor sums.

Each empty column starts a new summand. All its addresses start at zero.

TOP is the external limit. A nonempty matrix column of colour d contains
one position at each level 1..d. Wires are triples (level, left, right).
Identity wires on a marked column are implicit.
"""
from collections import defaultdict
from typing import NamedTuple


class Column(NamedTuple):
    d: int                       # colour (zero for an empty column)
    p: tuple[int, ...]           # ordinary matrix parents, bottom first
    q: int                       # number of live rows
    b: int                       # base
    a: int                       # source
    m: tuple[tuple[int, int, int], ...] = ()


TOP = None
EMPTY = Column(0, (), 0, 0, 0)


def seed(n):
    return (EMPTY,) * n if n < 2 else (EMPTY, Column(n-1, (0,), 1, 0, 0))


def spine(A, i):
    items = []
    while i:
        items.append(i)
        i = A[i].b
    return items[::-1]


def table(A, i):
    c = A[i]
    if c.a != c.b:
        return frozenset(c.m)
    return frozenset((h, p, p) for p in spine(A, c.b) for h in range(1, c.d+1))


def links(A):
    """A raw wire or the simultaneous transport of a mark and its argument."""
    x = len(A)-1
    d, V = A[x].d, spine(A, x)
    work = [set() for _ in A]
    for p in V:
        yield A[p].a, table(A, p), 0
        if A[p].b == A[p].a:
            work[x].add((1, p, 0, p, 0))
            for k in range(2, d+1):
                work[x].update((k, p, v, p, v) for v in V)

    for i in range(x, 0, -1):
        if not work[i]:
            continue
        b, t = A[i].b, A[i].a
        pre = defaultdict(list)
        pre[0, 0] = [0]
        for k, s, r in table(A, i):
            pre[k, r].append(s)
        for k, p, v, f, g in work[i]:
            if i not in (f, g):
                work[b].add((k, p, v, f, g))
            for e in pre[k, f]:
                for u in pre[k-1, g]:
                    work[t].add((k, p, v, e, u))
                    if e == p:
                        m = table(A, p)
                        yield t, (m | {(k-1, u, v)} if k > 1 else m), p


def returns(A):
    """One copy contains all return columns. Remove dominated tables."""
    x = len(A)-1
    d, q = A[x].d, A[x].q
    if d < 2 or q < 2 or not any(c.q >= q for c in A[:-1]):
        return
    choices = defaultdict(dict)
    for t, m, p in links(A):
        if A[t].q >= q:
            choices[t][m] = min(p, choices[t].get(m, p))
    for t, family in sorted(choices.items()):
        for m, p in sorted(family.items(), key=lambda it: sorted(it[0])):
            if p and any(m < other for other in family):
                continue
            if p:
                carry = [p]
            else:
                covered = {(h, v) for h, _, v in m}
                carry = [z for z in spine(A, x)
                         if any((h, z) not in covered for h in range(1, d+1))]
            for z in carry or [x]:
                yield t, tuple((h, v, u) for h, u, v in sorted(m)), z


def summands(A):
    """Split a non-top word at its empty columns. Indices start anew."""
    start = 0
    for i, column in enumerate(A):
        if i and not column.d:
            yield A[start:i]
            start = i
    if A:
        yield A[start:]


def last_start(A):
    return next(i for i in range(len(A)-1, -1, -1) if not A[i].d)


def parts(A, first_matrix_only=False):
    """Generate copies separated by None, or just their first matrix block."""
    x = len(A)-1
    c = A[x]
    p, r, d = c.p[-1], len(c.p)-1, c.d
    if not p and not r:
        # A whole-root cut always preserves the internal data of a copy.
        j = 1
        while True:
            if x == 1 and d > 1:
                t = j - 1
                yield Column(d-1, (t,)*j, j, t, t)
            else:
                yield from A[:-1]
            if first_matrix_only:
                return
            yield None
            j += 1

    # Inside the very first matrix block, no address depends on a return slot.
    back = [] if first_matrix_only else list(returns(A))
    width = x-p+len(back)

    def shift(i, j):
        return i if not j or i < p else x + (j-1)*width + i-p

    last = 0
    j = 0
    while True:
        j += 1
        for i in range(p, x):
            if i == p:
                P = tuple(shift(z, j-1) for z in c.p[:r]) + A[p].p[r:]
            else:
                P = tuple(shift(z, j) for z in A[i].p)
            y = shift(i, j)
            q = min(len(P), max(0, c.q-1))
            if y == x:
                yield c._replace(p=P, q=q)
            else:
                yield Column(d, P, q, last, last)
            last = y
        if first_matrix_only:
            return
        for offset, (t, m, z) in enumerate(back):
            y = x + (j-1)*width + x-p + offset
            wire = m + tuple((k, z, y) for k in range(1, d+1))
            yield Column(d, A[t].p, A[t].q, t, x, tuple(sorted(wire)))
        yield None


def expand(A, n, *, stop=None):
    """Compute A[n], or just its first stop columns when a width is given."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a natural number")
    if stop is not None and (type(stop) is not int or stop < 0):
        raise ValueError("expected a natural width")
    if A is TOP:
        return seed(n)[:stop]
    if stop is not None and stop < len(A):
        return A[:stop]
    if not A or not n or not A[-1].d:
        return A[:-1]
    out = list(A[:-1])
    block = A[last_start(A):]
    first_only = stop is not None and stop <= len(out) + len(block) - 1 - block[-1].p[-1]
    for c in parts(block, first_only):
        if c is None:
            n -= 1
            if n == 0:
                break
        else:
            out.append(c)
            if stop is not None and len(out) == stop:
                break
    return tuple(out)


def towers(A):
    """Stacks indexed by matrix row; an empty suffix has weight one."""
    rows = []
    for c in A:
        f = [1]*(len(c.p)+1)
        for j in range(len(c.p)-1, -1, -1):
            p = c.p[j]
            use = j < len(A[p].p)
            f[j] = f[j+1] + (rows[p][j] if use else 1)
        rows.append(f)
    return rows


def counts(A):
    if A is TOP:
        return TOP
    out = []
    for block in summands(A):
        for i, w in enumerate(towers(block)):
            out.append(w[0] + (block[i].d - 1 if i == 1 else 0))
    return tuple(out)


def add(A, B):
    """Ordinal sum of two ordinary standard words."""
    if A is TOP or B is TOP:
        raise ValueError("expected two finite words")
    if not B:
        return A
    first = counts(next(summands(B)))
    left = []
    for block in summands(A):
        if counts(block) < first:
            break
        left.extend(block)
    return tuple(left) + B


def reduce_at_tip(A, target):
    """Jump over a run of first-seam reductions without traversing it."""
    c = A[-1]
    if target == 1:
        return EMPTY
    if len(A) == 2 and target <= c.d:
        return seed(target)[1]
    rows = towers(A)
    remaining = counts(A)[-1] - target
    q = max(0, c.q-remaining)
    P = list(c.p)
    while remaining:
        t = P.pop()
        j = len(P)
        tail = A[t].p[j:] if A[t].d == c.d else ()
        size = rows[t][j] if tail else 1
        if remaining >= size:
            remaining -= size
        else:
            P.extend(tail)
            remaining -= 1
    return c._replace(p=tuple(P), q=q)


def from_counts(word):
    if word is TOP:
        return TOP
    w = tuple(word)
    if not w:
        return ()
    if w[0] != 1 or any(type(i) is not int or i < 1 for i in w):
        raise ValueError("a standard word starts with 1 and has positive digits")
    if len(w) == 1:
        return seed(1)
    A = seed(w[1]+1)
    for i in range(1, len(w)):
        head = A[:i+1]
        block = head[last_start(head):]
        old = counts(block)[-1]
        if old < w[i]:
            raise ValueError(f"unreachable at column {i}")
        if old > w[i]:
            B = A[:i] + (reduce_at_tip(block, w[i]+1),)
            A = expand(B, len(w)-i, stop=len(w))
    return A


if __name__ == "__main__":
    L = seed(3)
    epsilon = from_counts((1, 2, 4))
    A = add(add(L, L), epsilon)
    print("2 copies of the BMS limit followed by epsilon_0:", counts(A))
    print("fourth term:", counts(expand(A, 4)))
    print("S4[5]:", counts(expand(seed(4), 5)))

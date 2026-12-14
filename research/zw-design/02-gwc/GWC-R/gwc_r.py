"""GWC-R. Python 3.10+. A word is a tuple of columns, TOP is None.

All nonzero references are positions in the same head, starting at one
right after the ordinary root. A whole head can be copied without relabeling.
"""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    h: int                         # outer depth
    d: int = 0                     # rows
    r: int = 0                     # tier
    m: int = -1                    # -1 ordinary, 0 bar, 1 atom, >=2 program
    k: int = 0                     # local tree depth
    p: int = 0                     # previous packet
    q: int = 0                     # previous return in a packet
    slots: tuple = ()
    wires: tuple = ()              # (source position, strength, injection)


TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    return (Col(0),)*n if n < 2 else (Col(0), Col(1, n-2))


def choices(H, x):
    """All usable calls, most recent source first."""
    R = x.r+2
    calls = set()
    for j, s, f in x.wires:
        if s:
            calls.add((j, s, f))
        if s == R:
            continue
        v = H[j].slots
        high = 0
        for i in reversed(range(len(v))):
            if v[i] > high and x.slots[f[i]] > 0:
                high = v[i]
                M = tuple(a if a < i else f[a] if abs(b) < high else -1
                          for a, b in enumerate(v))
                calls.add((j, R, M))
    return sorted(calls, key=lambda v: (-v[0], v[1], v[2]))


def transmit(H, x, j, strength, M):
    """Restore H[j] and attach other inputs. Skip an unchanged wire set."""
    t = H[j]
    slots = list(t.slots)
    image = {v: i for i, v in enumerate(M) if v >= 0}
    for i, v in enumerate(x.slots):
        if i not in image:
            image[i] = len(slots)
            slots.append(-abs(v))
    data = {(u, f): s for u, s, f in t.wires}
    for u, s, f in x.wires:
        if u != j:
            key = (u, tuple(image[a] for a in f))
            data[key] = max(data.get(key, 0), min(s, strength-1))
    wires = tuple(sorted((u, s, f) for (u, f), s in data.items()))
    if wires != t.wires:
        return replace(t, slots=tuple(slots), wires=wires)


def returns(H, x):
    last = 0
    for j, s, M in choices(H, x):
        if j != last:
            yield H[j]
            last = j
        y = transmit(H, x, j, s, M)
        if y is not None:
            yield y


def expand(A, n):
    """Full expansion. No comparisons of ordinal values or choice of branches."""
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    if A is TOP:
        return seed(n)
    if not A or not n or not A[-1].h:
        return A[:-1]
    B, x = A[:-1], A[-1]
    h, d, r, m, k = x.h, x.d, x.r, x.m, x.k
    if not d or (m < 0 and k):
        i = len(B)-1
        if d:
            while B[i].m >= 0 or B[i].k != k-1:
                i -= 1
            return B + B[i:]*n
        while B[i].h != h-1:
            i -= 1
        return B + ((Col(h-1),) + B[i+1:])*n
    if m < 0:
        if r <= 1:
            b, z = h+r, d-r
            first = Col(b, max(0, z-1))
            rest = (Col(b, z, i) if z else Col(b+i) for i in range(1, n))
            return B + (first, *rest)
        return B + tuple(Col(h, d, r-1, i-1) for i in range(n))

    i = len(B)-1
    while B[i].m >= 0:
        i -= 1
    H = B[i:]
    if m == 0:
        return B + tuple(replace(y, k=k+j) for j in range(1, n+1) for y in H)
    if m == 1:
        return B + (H[x.p] if x.p else Col(h, d, r, 0, k),)*n
    if m > 2:
        slots = (x.slots if x.wires else ()) + tuple(range(1, d+1))
        f = tuple(range(len(slots)))
        y = replace(x, m=m-1, slots=slots)
        out = [y]
        for j in range(1, n):
            line = (len(H)+j-1, r+2, f)
            out.append(replace(y, wires=y.wires + (line,)))
        return B + tuple(out)

    packet = tuple(returns(H, x))
    p, out = x.p, []
    for _ in range(n):
        q = x.q
        if packet:
            for t in packet:
                out.append(replace(t, p=p, q=q))
                q = len(H)+len(out)-1
        else:
            out.append(replace(H[q], p=p) if q else Col(h, d, r, 1, k, p))
        p = len(H)+len(out)-1
    return B + tuple(out)


def counts(A):
    if A is TOP:
        return TOP
    word = []
    for x in A:
        b = x.h + max(2, x.d) + x.r + x.k
        if x.m < 0:
            H, F, Q, D = [x], [0], [0], [0]
            word.append(b if x.r else x.h+x.d+1)
        else:
            f = max((j for j, _, _ in choices(H, x)), default=0)
            F.append(max(0, x.m-1) + F[f])
            Q.append(F[-1] + Q[x.q])
            D.append(1 + Q[-1] + D[x.p] if x.m else 0)
            word.append(b + 2 + D[-1])
            H.append(x)
    return tuple(word)


if __name__ == "__main__":
    A = expand(expand(seed(3), 3), 5)
    for n in range(6):
        print(n, counts(expand(A, n)))

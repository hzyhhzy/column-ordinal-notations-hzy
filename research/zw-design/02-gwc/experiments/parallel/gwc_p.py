"""GWC-P. Python 3.10+. A word is a tuple of columns, TOP is None.

All nonzero references are positions in the same head, starting at one
right after the ordinary root. A whole head can be copied without relabeling.
"""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    h: int                         # outer depth
    d: int = 0                     # rows
    r: int = 0                     # tier
    m: int = -1                    # -1 ordinary, 0 bar, 1 call, >1 grow
    k: int = 0                     # local tree depth
    p: int = 0                     # same position in the previous packet
    b: int = 0                     # return point, if newer than the wires
    slots: tuple = ()
    wires: tuple = ()              # (source position, strength, injection)


TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    return (Col(0),)*n if n < 2 else (Col(0), Col(1, n-2))


def front(x):
    """Most recent input. The return point requires no slot map."""
    return x.b or (x.wires[-1][0] if x.wires else 0)


def choices(H, x):
    """Only an older body with more free stages can take the latest argument."""
    if not x.wires:
        return []
    m = H[front(x)].m
    R = x.r+2
    calls = set()
    for j, s, f in x.wires:
        if not 1 < m < H[j].m:
            continue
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


def binds(H, x):
    """Whether there is a body to receive the first argument."""
    if not x.wires:
        return False
    m = H[front(x)].m
    for j, s, f in x.wires:
        if 1 < m < H[j].m and (s or any(k > 0 and x.slots[f[i]] > 0
                                          for i, k in enumerate(H[j].slots))):
            return True
    return False


def transmit(H, x, j, strength, M):
    """Restore H[j]. Only wires of different grades cross the call."""
    t = H[j]
    slots = list(t.slots)
    image = {v: i for i, v in enumerate(M) if v >= 0}
    for i, v in enumerate(x.slots):
        if i not in image:
            image[i] = len(slots)
            slots.append(-abs(v))
    data = {(u, f): s for u, s, f in t.wires}
    for u, s, f in x.wires:
        if H[u].m != t.m:
            key = (u, tuple(image[a] for a in f))
            data[key] = max(data.get(key, 0), min(s, strength-1))
    wires = tuple(sorted((u, s, f) for (u, f), s in data.items()))
    return replace(t, b=x.b, slots=tuple(slots), wires=wires)


def returns(H, x):
    """For a real call, first bind the input, then give each body this binding."""
    f = front(x)
    if f:
        calls = choices(H, x)
        if not calls:
            yield H[f]
            return
        yield Col(x.h, x.d, x.r, 2, x.k, b=f)
        for j, s, M in calls:
            yield transmit(H, x, j, s, M)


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
    if m > 1:
        y = replace(x, m=m-1)
        if m <= 3:
            return B + (y,) + tuple(replace(y, b=len(H)+i) for i in range(n-1))

        slots = (x.slots if x.wires else ()) + tuple(range(1, d+1))
        f = tuple(range(len(slots)))
        y = replace(y, slots=slots)
        out = [y]
        for j in range(1, n):
            line = (len(H)+j-1, r+2, f)
            out.append(replace(y, b=0, wires=y.wires + (line,)))
        return B + tuple(out)

    packet = tuple(returns(H, x))
    if not packet:
        return B + (H[x.p] if x.p else Col(h, d, r, 0, k),)*n
    width, out = len(packet), []
    for i in range(n):
        base = len(H)+len(out)
        for j,t in enumerate(packet):
            p = base+j-width if i else x.p
            out.append(replace(t, p=p, b=base if j else t.b))
    return B + tuple(out)


def counts(A):
    if A is TOP:
        return TOP
    word = []
    for x in A:
        b = x.h + max(2, x.d) + x.r + x.k
        if x.m < 0:
            H, F, D = [x], [0], [0]
            word.append(b if x.r else x.h+x.d+1)
        else:
            f = front(x)
            F.append(x.m + F[f] + 2*binds(H, x))
            D.append(F[-1] + D[x.p])
            word.append(b + 2 + D[-1])
            H.append(x)
    return tuple(word)


if __name__ == "__main__":
    A = expand(expand(seed(3), 3), 5)
    for n in range(6):
        print(n, counts(expand(A, n)))

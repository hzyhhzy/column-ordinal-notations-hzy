"""GWC-T on standard words. Zero-based slots, local column numbers from 1."""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    h: int
    d: int = 0
    r: int = 0
    m: int = -1
    k: int = 0
    p: int = 0
    b: int = 0
    z: int = 0
    f: int = 0
    slots: tuple = ()
    pending: tuple = ()    # each entry is (source, strength, slot map)


def faces(H, x, wires):
    R = x.r+2
    for a, (j, s, f) in enumerate(wires):
        yield a, s, f
        if s < R:
            v, high = H[j].slots, 0
            for i in reversed(range(len(v))):
                if v[i] > high and x.slots[f[i]] > 0:
                    high = v[i]
                    M = tuple(k if k < i else f[k] if abs(w) < high else -1
                              for k, w in enumerate(v))
                    yield a, R, M


def read(H, x):
    """Return the frozen wires and the selected argument indices."""
    path = []
    while x.f:
        y = H[x.f]
        while y.f and H[y.f].m == y.m:
            y = H[y.f]
        path.append((x.f, y))
        x = y
    wires, selected = (), set()
    for j, y in reversed(path):
        if y.f:
            gap = H[y.f].m - y.m - 1
            for i, (k, _, _) in enumerate(faces(H, y, wires)):
                if i == gap:
                    selected.add(k)
                    break
        first = (j, y.r+2, tuple(range(len(y.slots))))
        wires = (first,) + wires + y.pending
        selected = {i+1 for i in selected}
    return wires, selected


def transfer(H, x):
    if not x.f:
        return replace(H[x.pending[0][0]], b=x.b, z=x.z)
    y, R = H[x.f], x.r+2
    arrivals = x.pending
    target, power, M = x.f, R, tuple(range(len(y.slots)))
    if y.f and H[y.f].m == y.m+1:
        wires, selected = read(H, x)
        for i, (k, s, f) in enumerate(faces(H, x, wires)):
            if i == y.m-3 and s and H[wires[k][0]].m > y.m+1:
                target, power, M = wires[k][0], s, f
                arrivals += tuple(wires[a] for a in [0, *sorted(selected)])
                break
    t = replace(H[target], b=x.b, z=x.z)
    if not arrivals:
        return t
    slots = list(t.slots)
    pos = {a: i for i, a in enumerate(M) if a >= 0}
    for i, v in enumerate(x.slots):
        if i not in pos:
            pos[i] = len(slots)
            slots.append(-abs(v))
    new = tuple((u, min(s, power-1), tuple(pos[a] for a in f))
                for u, s, f in arrivals if H[u].m != t.m)
    return replace(t, slots=tuple(slots), pending=new+t.pending)


def expand(A, n):
    """None is the top. Natural numbers only."""
    if A is None:
        return (Col(0),)*n if n < 2 else (Col(0), Col(1, n-2))
    B = A[:-1]
    if not A or not n or not A[-1].h:
        return B
    x = A[-1]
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
        if r > 1:
            return B + tuple(Col(h, d, r-1, i-1) for i in range(n))
        b, v = h+r, d-r
        rest = (Col(b, v, i) if v else Col(b+i) for i in range(1, n))
        return B + (Col(b, max(0, v-1)), *rest)

    i = len(B)-1
    while B[i].m >= 0:
        i -= 1
    H = B[i:]
    if m == 0:
        return B + tuple(replace(y, k=k+j) for j in range(1, n+1) for y in H)
    if m == 1:
        if x.z and (x.f or x.pending):
            y = transfer(H, x)
        elif x.z or x.f:
            y = replace(H[x.z or x.f], b=x.b)
        elif x.b:
            y = H[x.b]
        else:
            return B + (H[x.p] if x.p else Col(h, d, r, 0, k),)*n
        y = replace(y, p=x.p)
    else:
        y = replace(x, m=m-1)
        if m > 3:
            v = x.slots if x.f or x.pending else ()
            y = replace(y, slots=v+tuple(range(1,d+1)))

    # Each later copy points to the one just before it.
    def link(j):
        if m == 1:
            return replace(y, p=j)
        if m == 2:
            return replace(y, b=j)
        if m == 3:
            return replace(y, z=j)
        return replace(y, f=j, z=0, pending=())

    return B + (y,) + tuple(link(len(H)+j) for j in range(n-1))

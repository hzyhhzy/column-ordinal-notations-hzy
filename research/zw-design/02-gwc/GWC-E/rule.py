"""GWC-E on standard words. Zero-based slots, local column numbers from 1."""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    d: int = 0                     # positive program type from 2
    r: int = 0                     # tier
    m: int = -1                    # -1 root or matrix, 0 bar, 1 call, >1 grow
    h: int = 0                     # tree depth
    rows: tuple = ()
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


def root(x):
    return x.m < 0 and not x.rows


def matrix(A, n):
    """At the bottom cut, duplicate only the innermost complete tree."""
    L, h = len(A)-1, A[-1].h
    x = A[-1].rows
    p, r = x[-1], len(x)-1
    B = A[:-1]
    i = L-1
    if not p and not r:
        while B[i].h != h or not root(B[i]):
            i -= 1
        return B + B[i:]*n
    while B[i].h == h and B[i].rows:
        i -= 1
    w = L-i-p

    def move(j, a):
        return j + (a*w if j>=p else 0)

    out = []
    for a in range(1,n+1):
        tail = B[i+p].rows[r:] if p else ()
        head = tuple(move(t,a-1) for t in x[:r]) + tail
        out.append(Col(h=h,rows=head))
        for y in B[i+p+1:]:
            out.append(Col(h=h,rows=tuple(move(t,a) for t in y.rows)))
    return B + tuple(out)


def open_root(x,n):
    """Lower one unit. A higher row alternates ordinary units and bars."""
    d,r,h = x.d,x.r,x.h
    if r>1:
        return tuple(Col(d,r-1,m,h-1) for m in range(n))
    if d>2:
        return tuple(Col(d-1,1+j//2,-1+j%2,h-j%2) for j in range(n))
    return tuple(Col(h=h-1,rows=(j,)*(j+1)) for j in range(n))


def expand(A, n):
    """None is the top. Natural numbers only."""
    if A is None:
        if n<2:
            return (Col(),)*n
        return (Col(), Col(n-1,1,h=1) if n>2 else Col(rows=(0,)))
    B = A[:-1]
    if not A or not n:
        return B
    x = A[-1]
    m = x.m
    if x.rows:
        return matrix(A,n)
    if m<0:
        return B + open_root(x,n) if x.d else B
    if m==0:
        return B + tuple(Col(x.d,x.r,h=x.h+i) for i in range(1,n+1))

    i = len(B)
    while A[i].m>0:
        i -= 1
    H = B[i:]
    if m == 1:
        if x.z and (x.f or x.pending):
            y = transfer(H, x)
        elif x.z or x.f:
            y = replace(H[x.z or x.f], b=x.b)
        elif x.b:
            y = H[x.b]
        else:
            return B + (H[x.p],)*n
        y = replace(y, p=x.p)
    else:
        y = replace(x, m=m-1)
        if m > 3:
            v = x.slots if x.f or x.pending else ()
            y = replace(y, slots=v+tuple(range(1,x.d+1)))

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

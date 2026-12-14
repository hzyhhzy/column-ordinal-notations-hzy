"""GWC-P on standard words. Zero-based slots, local column numbers from 1."""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    d: int = 0                     # 0 for an ordinary parent column
    r: int = 0                     # active grade
    m: int = 0                     # 0 ordinary or unactivated, >0 program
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


def matrix(A,n):
    """The same BMS reflection at every ordinary cut, including the root."""
    B,x = A[:-1],A[-1].rows
    if not x:
        return B
    p,r = x[-1],len(x)-1
    w = len(B)-p

    def move(v,t):
        return tuple(j+t*w if j>=p else j for j in v)

    out = []
    for t in range(1,n+1):
        out.append(Col(rows=move(x[:r],t-1)+B[p].rows[r:]))
        for y in B[p+1:]:
            out.append(y if y.d else Col(rows=move(y.rows,t)))
    return B + tuple(out)


def expand(A,n):
    """None is the top. Each call takes one natural index."""
    if A is None:
        if n<2:
            return (Col(),)*n
        return (Col(), Col(n-1) if n>2 else Col(rows=(0,)))
    B = A[:-1]
    if not A or not n:
        return B
    x = A[-1]
    m,d = x.m,x.d
    if not d:
        return matrix(A,n)
    if not m:
        j = len(B)-1
        while B[j].d:
            j -= 1
        k = len(B)-1-j
        if k:
            return B + (Col(rows=(j,j)),) + tuple(Col(d,k,i) for i in range(1,n))
        if d==2:
            return B + tuple(Col(rows=(j+i,)*(i+1)) for i in range(n))
        return B + (Col(d-1),)*n

    i = len(B)
    while A[i].m:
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

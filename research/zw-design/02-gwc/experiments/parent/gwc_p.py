"""GWC-P. Python 3.10+. A word is a tuple of columns, TOP is None.

Ordinary rows use absolute zero-based indices. Only the program
references are local. The preceding ordinary column is local 0.
"""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    d: int = 0                     # 0 for an ordinary parent column
    r: int = 0                     # active grade
    m: int = 0                     # 0 ordinary or unactivated, >0 program
    rows: tuple = ()               # local parent table, BMS order
    p: int = 0                     # same position in the previous packet
    b: int = 0                     # previous call, independent of program wires
    j: int = 0                     # which face is currently exposed
    picked: tuple = ()             # ports used in an application
    hold: int = 0                  # required return if no fresh port is created
    active: int = 0                # visible prefix of the wire list
    slots: tuple = ()
    wires: tuple = ()              # (source position, strength, injection)


TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    return expand(None,n)


def faces(H, x):
    """Each wire begins with its own face. Shared positive positions add cuts."""
    R = x.r+2
    for k, (j, s, f) in enumerate(x.wires):
        if k >= x.active:
            break
        yield k, s, f
        if s == R:
            continue
        v, high = H[j].slots, 0
        for i in reversed(range(len(v))):
            if v[i] > high and x.slots[f[i]] > 0:
                high = v[i]
                M = tuple(a if a < i else f[a] if abs(b) < high else -1
                          for a, b in enumerate(v))
                yield k, R, M


def face(H, x, advance=0):
    return next((o for a, o in enumerate(faces(H, x)) if a == x.j+advance), None)


def base(x):
    return x.hold or (x.wires[0][0] if x.wires else 0)


def chosen(H, x, advance=0):
    """Jump only when the front and its picked predecessor form a triangle."""
    w = x.wires
    if not w:
        return None
    if 1 in x.picked:
        y = H[w[0][0]]
        pick = face(H, x, advance)
        if pick and pick[1] and y.wires and y.wires[0][0] == w[1][0]:
            if H[w[1][0]].m < H[w[pick[0]][0]].m:
                return pick
    return 0, w[0][1], w[0][2]


def target(H, x):
    opt = chosen(H, x, max(0, x.m-3))
    if opt:
        return x.wires[opt[0]][0]
    return 0


def receiver(H, x):
    return target(H, x) if x.hold else 0


def transmit(H, x):
    """The first wire carries pending arguments. A jump also sends the picks."""
    k, strength, M = chosen(H, x)
    t = replace(H[x.wires[k][0]], b=x.b, hold=x.hold)
    if not x.active or (not k and x.active == len(x.wires)):
        return t
    slots = list(t.slots)
    image = {v: i for i, v in enumerate(M) if v >= 0}
    for i, v in enumerate(x.slots):
        if i not in image:
            image[i] = len(slots)
            slots.append(-abs(v))
    extra = []
    bundle = (0, *x.picked) if k else ()
    for i in tuple(range(x.active, len(x.wires))) + bundle:
        u, s, f = x.wires[i]
        if H[u].m != t.m:
            extra.append((u, min(s, strength-1), tuple(image[a] for a in f)))
    a = t.active
    return replace(t, slots=tuple(slots),
                   wires=t.wires[:a]+tuple(extra)+t.wires[a:])


def direct(H, x):
    if base(x):
        if receiver(H, x):
            return transmit(H, x)
        return replace(H[base(x)], b=x.b)
    return H[x.b] if x.b else None


def grow(H, x, n):
    """First copy advances. Each other copy looks one step to its left."""
    y = replace(x, m=x.m-1)
    if x.m == 2:
        return (y,) + tuple(replace(y, b=len(H)+i) for i in range(n-1))
    if x.m == 3:
        return (y,) + tuple(replace(y, hold=len(H)+i) for i in range(n-1))
    opt = face(H, x)
    seen = set(x.picked)
    if opt:
        seen.add(opt[0])
    picked = tuple(i+1 for i in sorted(seen))
    slots = (x.slots if x.wires else ()) + tuple(range(1, x.d+1))
    identity = tuple(range(len(slots)))
    y = replace(y, slots=slots)
    out = [replace(y, j=x.j+1 if x.wires else 0)]
    for i in range(n-1):
        f = len(H)+i
        wire = (f, x.r+2, identity)
        out.append(replace(y, hold=0, j=0, active=len(x.wires)+1, wires=(wire,)+x.wires, picked=picked))
    return tuple(out)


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
    if m > 1:
        return B + grow(H, x, n)
    t = direct(H, x)
    if t is None:
        return B + (H[x.p],)*n
    return B + (replace(t,p=x.p),) + tuple(replace(t,p=len(H)+i) for i in range(n-1))


def detour(H, x):
    """Length of the first path before the mandatory return, using frozen data."""
    total, queue = 0, []
    while True:
        w = x.wires
        if x.active:
            k = chosen(H, x, max(0, x.m-3))[0]
            t = H[w[k][0]]
            frozen = [j for j, s, f in w[x.active:]]
            args = [w[i][0] for i in (0, *x.picked)] if k else []
            queue = [j for j in queue + frozen + args if H[j].m != t.m]
        else:
            if not w and not queue:
                return total
            t = H[queue[0] if queue else w[0][0]]
            queue = []
        x = t
        total += x.m


def towers(A, x):
    w = [1]*(len(x)+1)
    for i in range(len(x)-1,-1,-1):
        t = A[x[i]]
        w[i] = w[i+1] + (t[i] if i<len(t) else 1)
    return w


def counts(A):
    if A is None:
        return None
    out,rows = [],[]
    for i,x in enumerate(A):
        if not x.d:
            rows.append(towers(rows,x.rows))
            out.append(rows[-1][0])
            H=[x]
            L,F,D=[0],[0],[0]
            c=out[-1]
            k=0
            continue
        rows.append([])
        if not x.m:
            out.append(c+(3 if k else x.d))
            k+=1
        else:
            length = x.m + L[base(x)]
            if x.hold:
                length += detour(H,x)
            L.append(length)
            H.append(x)
            F.append(L[-1]+F[x.b])
            D.append(F[-1]+D[x.p])
            out.append(c+D[-1])
    return tuple(out)


def via(*ns):
    A = None
    for n in ns:
        A = expand(A, n)
    return A

"""GWC-U. Python 3.10+. A word is a tuple of columns, TOP is None.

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
    b: int = 0                     # previous call, independent of program wires
    f: int = 0                     # continuation for the high part
    j: int = 0                     # which face is currently exposed
    picked: tuple = ()             # ports used in an application
    z: int = 0                     # first body to run
    arg: object = None             # second body for a pair
    later: object = None           # already scheduled second body
    fire: bool = False             # run the plan before resuming f
    slots: tuple = ()
    wires: tuple = ()              # (source position, strength, injection)


TOP = None


def seed(n):
    if type(n) is not int or n < 0:
        raise ValueError("natural index required")
    return (Col(0),)*n if n < 2 else (Col(0), Col(1, n-2))


def faces(H, x):
    """Each wire begins with its own face. Shared positive positions add cuts."""
    R = x.r+2
    for k, (j, s, f) in enumerate(x.wires):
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


def face(H, x):
    return next((o for a, o in enumerate(faces(H, x)) if a == x.j), None)


def target(H, x):
    opt = face(H, x)
    return x.wires[opt[0]][0] if opt and opt[1] else 0


def transmit(H, x):
    """Pass only picked ports. The restored program uses the caller's continuation."""
    k, strength, M = face(H, x)
    j = x.wires[k][0]
    t = H[j]
    slots = list(t.slots)
    image = {v: i for i, v in enumerate(M) if v >= 0}
    for i, v in enumerate(x.slots):
        if i not in image:
            image[i] = len(slots)
            slots.append(-abs(v))
    data = {(u, f): s for u, s, f in t.wires}
    for i in x.picked:
        u, s, f = x.wires[i]
        if u != j:
            key = (u, tuple(image[a] for a in f))
            data[key] = max(data.get(key, 0), min(s, strength-1))
    wires = tuple((u, s, f) for (u, f), s in data.items())
    return replace(t, p=0, b=0, f=0, slots=tuple(slots), wires=wires)


def direct(H, x):
    if x.fire and x.z:
        return replace(H[x.z], b=x.b, f=x.f, later=x.arg)
    if x.later:
        return replace(x.later, b=x.b, f=x.f)
    if x.f:
        return replace(H[x.f], b=x.b)
    return H[x.b] if x.b else None


def plan(H, x):
    t = target(H, x)
    if t:
        y = transmit(H, x)
        if x.wires[0][0] != t or y.wires != H[t].wires:
            return y
    return None


def grow(H, x, n):
    y = replace(x, m=x.m-1)
    if x.m == 2:
        return (y,) + tuple(replace(y, b=len(H)+i) for i in range(n-1))
    if x.m == 3:
        return (y,) + tuple(replace(y, f=len(H)+i, later=None, fire=True) for i in range(n-1))
    if x.m == 4:
        z = x.wires[0][0] if x.wires else 0
        y = replace(y, z=z, j=0, wires=(), slots=(), picked=())
        return (y,) + tuple(replace(y, f=len(H)+i, z=len(H)+i,
                                    arg=plan(H, x) if not i else None) for i in range(n-1))
    opt = face(H, x)
    seen = set(x.picked)
    if opt:
        seen.add(opt[0])
    picked = tuple(i+1 for i in sorted(seen))
    slots = (x.slots if x.wires else ()) + tuple(range(1, x.d+1))
    identity = tuple(range(len(slots)))
    y = replace(y, slots=slots)
    out = [replace(y, j=x.j+1)]
    for i in range(n-1):
        f = len(H)+i
        wire = (f, x.r+2, identity)
        out.append(replace(y, f=f, j=0, wires=(wire,)+x.wires, picked=picked))
    return tuple(out)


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
        return B + grow(H, x, n)
    t = direct(H, x)
    if t is None:
        return B + (H[x.p] if x.p else Col(h, d, r, 0, k),)*n
    return B + (replace(t,p=x.p),) + tuple(replace(t,p=len(H)+i) for i in range(n-1))


def counts(A):
    if A is TOP:
        return TOP
    word = []
    for x in A:
        b = x.h + max(2, x.d) + x.r + x.k
        if x.m < 0:
            H = [x]
            L, F, D = [0], [0], [0]
            word.append(b if x.r else x.h+x.d+1)
        else:
            plus = x.later.m if x.later else 0
            if x.fire and x.z:
                plus = H[x.z].m + (x.arg.m if x.arg else 0)
            L.append(x.m + plus + L[x.f])
            H.append(x)
            F.append(L[-1] + F[x.b])
            D.append(F[-1] + D[x.p])
            word.append(b + 2 + D[-1])
    return tuple(word)


if __name__ == "__main__":
    A = expand(expand(seed(3), 3), 5)
    for n in range(6):
        print(n, counts(expand(A, n)))

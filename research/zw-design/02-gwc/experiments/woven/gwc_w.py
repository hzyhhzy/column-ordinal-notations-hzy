"""GWC-W. Python 3.10+. A word is a tuple of columns, TOP is None.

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
    return (Col(0),)*n if n < 2 else (Col(0), Col(1, n-2))


def faces(H, x):
    """Each wire begins with its own face. Shared positive positions add cuts."""
    R = x.r+2
    for k, (j, s, f) in enumerate(x.wires):
        if k>=x.active:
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


def linked(H, x):
    """Does its immediate wire go to a peer?"""
    return bool(x.active and x.wires[0][1] == x.r+2
                and H[x.wires[0][0]].m == x.m)


def chosen(H, x, advance=0):
    left = next(faces(H, x), None)
    if left and linked(H, H[x.wires[0][0]]):
        return left
    return face(H, x, advance) or left


def target(H, x):
    opt = chosen(H, x, max(0, x.m-3))
    if opt and opt[1] and opt[0] < x.active:
        return x.wires[opt[0]][0]
    return 0


def receiver(H, x):
    return target(H, x) if x.hold else 0


def transmit(H, x):
    """Pass selected and still pending ports. The restored program uses the caller's continuation."""
    k, strength, M = chosen(H, x)
    j = x.wires[k][0]
    t = H[j]
    slots = list(t.slots)
    image = {v: i for i, v in enumerate(M) if v >= 0}
    for i, v in enumerate(x.slots):
        if i not in image:
            image[i] = len(slots)
            slots.append(-abs(v))
    data = list(t.wires)
    for i in x.picked + tuple(range(x.active,len(x.wires))):
        u, s, f = x.wires[i]
        if H[u].m != t.m:
            e = (u, min(s, strength-1), tuple(image[a] for a in f))
            if not any(z==e[0] and a>=e[1] and g==e[2] for z,a,g in data):
                data.append(e)
    return replace(t, b=x.b, hold=x.hold, slots=tuple(slots), wires=tuple(data))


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
            t = receiver(H, x)
            length = x.m + L[base(x)]
            while t:
                length += H[t].m
                t = target(H, H[t])
            L.append(length)
            H.append(x)
            F.append(L[-1] + F[x.b])
            D.append(F[-1] + D[x.p])
            word.append(b + 2 + D[-1])
    return tuple(word)


if __name__ == "__main__":
    A = expand(expand(seed(3), 3), 5)
    for n in range(6):
        print(n, counts(expand(A, n)))

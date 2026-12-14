"""GWC-F. Ordinary BMS parents and complete return forests. Python 3.10+.

TOP is None. Column addresses and row numbers start at zero.
A program stores a number of unused levels plus its incoming wires.
Without either of these, just keep the ordinary parent rows.
"""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    rows: tuple = ()
    d: int = 0            # row count on U and in a program
    r: int = 0            # r=0, d>0 denotes U; r>0 denotes a program
    h: int = 0            # unused levels
    slots: tuple = ()     # signed row numbers
    wires: tuple = ()     # earlier column, strength, injection


TOP = None


def program(rows, d, r, h, slots=(), wires=()):
    return Col(rows,d,r,h,slots,wires) if h or wires else Col(rows)


def offers(A, x):
    """A raw wire and its record cuts. Keep the maximal pairings."""
    R = x.r+2
    def candidates():
        for t,s,f in x.wires:
            if s:
                yield t,s,f
            high = 0 if s<R else x.d
            v = A[t].slots
            for i in reversed(range(len(v))):
                if v[i]>high and x.slots[f[i]]>0:
                    high = v[i]
                    M = tuple(k if k<i else f[k] if abs(w)<high else -1
                              for k,w in enumerate(v))
                    yield t,R,M

    def covers(f,g):
        return all(j<0 or i==j for i,j in zip(f,g))

    groups = {}
    for t,s,f in candidates():
        group = groups.setdefault(t,[])
        if any(a>=s and covers(g,f) for a,g in group):
            continue
        group[:] = [(a,g) for a,g in group if a>s or not covers(f,g)]
        group.append((s,f))
    return [(t,s,f) for t in sorted(groups) for s,f in sorted(groups[t])]


def restore(A, x, t, s, M):
    """Restore the target and install the complete calling environment."""
    y = A[t]
    V = list(y.slots)
    inv = {v:i for i,v in enumerate(M) if v>=0}
    for j,k in enumerate(x.slots):
        if j not in inv:
            inv[j] = len(V)
            V.append(-abs(k))
    W = {(u,f):a for u,a,f in y.wires}
    for u,a,f in x.wires:
        if A[u].h==y.h:
            continue
        key = u,tuple(inv[i] for i in f)
        W[key] = max(W.get(key,0),min(a,s-1))
    return replace(y,slots=tuple(V),wires=tuple((u,a,f) for (u,f),a in W.items()))


def matrix(B, x, n):
    if not x.rows:
        return B
    p,q = x.rows[-1], len(x.rows)-1
    w = len(B)-p
    def shift(a,i):
        return a+i*w if a>=p else a
    def move(y,i):
        return replace(y,rows=tuple(shift(v,i) for v in y.rows),
                       wires=tuple((shift(t,i),s,f) for t,s,f in y.wires))
    out = []
    for i in range(1,n+1):
        lo = tuple(shift(a,i-1) for a in x.rows[:q])
        out.append(replace(B[p],rows=lo+B[p].rows[q:]))
        out.extend(move(y,i) for y in B[p+1:])
    return B+tuple(out)


def expand(A,n):
    if A is None:
        if n<2:
            return (Col(),)*n
        return (Col(),Col((0,)) if n==2 else Col(d=n-1))
    B = A[:-1]
    if not A or not n:
        return B
    x = A[-1]
    d,r,h = x.d,x.r,x.h
    if not d:
        return matrix(B,x,n)
    if not r:
        o = len(B)-1
        while B[o].d:
            o -= 1
        r = len(B)-o-1
        if not r:
            if d==2:
                return B+tuple(Col((o+i,)*(i+1)) for i in range(n))
            return B+(Col(d=d-1),)*n
        forest = []
        for i in range(n):
            p = len(B)+i-1
            W = ((p,r+2,()),) if i>1 else ()
            forest.append(program((p,) if i else (o,o),d,r,i,(),W))
        return B+tuple(forest)

    if h:
        V = x.slots+(tuple(range(1,d+1)) if h>1 else ())
        F = tuple(range(len(V)))
        W = x.wires
        batch = []
        for i in range(n):
            prev = len(B)+i-1
            y = program((prev,) if i else x.rows,d,r,h-1,V,W)
            batch.append(y)
            if y.h:
                W = x.wires+((prev+1,r+2,F),)
        return B+tuple(batch)

    children = [restore(A,x,*v) for v in offers(A,x)]
    out = []
    for i in range(n):
        p = len(B)+len(out)
        out.append(Col(x.rows))
        out.extend(replace(y,rows=(p,)) for y in children)
    return B+tuple(out)


def counts(A):
    if A is None:
        return None
    W = []
    for i,x in enumerate(A):
        if x.d and not x.r:
            o = i-1
            while A[o].d:
                o -= 1
            w = [W[o][0]+(x.d if i==o+1 else 3)]
        else:
            w = [1]*(len(x.rows)+1)
            for k in reversed(range(len(x.rows))):
                parent = W[x.rows[k]]
                w[k] = w[k+1]+(parent[k] if k<len(parent) else 1)
            w[0] += x.h+bool(x.wires)
        W.append(w)
    return tuple(w[0] for w in W)


def via(*steps):
    A = None
    for n in steps:
        A = expand(A,n)
    return A

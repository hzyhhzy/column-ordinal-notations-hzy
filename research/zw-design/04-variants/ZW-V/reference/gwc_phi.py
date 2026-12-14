"""GWC-Phi Return. Ordinary BMS reflection and shared control forests.

This is the mathematical reference for standard words. A word and a forest
are tuples of immutable columns. Pass compact=True throughout to use the
same lossless grouping of negative positions as the NER script. Roots inside a forest have no parent.
A control points at a whole earlier forest, shared between columns.
The empty tuple is zero, None is the external limit. Python 3.10+.
"""
from dataclasses import dataclass, replace


@dataclass(frozen=True)
class Col:
    rows: tuple = ()      # ordinary parent indices in this word
    d: int = 0            # number of rows in one packet of marked slots
    r: int = 0            # zero on seed U and on ordinary columns
    a: tuple = ()         # control forest, with its own local addresses
    slots: tuple = ()     # signed row numbers
    wires: tuple = ()     # source, strength, injection


TOP = None


def record(rows, d, r, a, slots=(), wires=()):
    return Col(rows,d,r,a,slots,wires) if a or wires else Col(rows)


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


def cohort(A,t):
    """Earliest sibling. Inherited full wires have shorter sources."""
    y = A[t]
    return min([t]+[u for u,p,f in y.wires
                    if p==y.r+2 and len(f)==len(y.slots)])


def extra(slots,paired,kept,compact):
    """Append unused positions literally, or keep their first index per row."""
    used = {i for _,_,f in kept for i in f} if compact else None
    reserve = set()
    for j,v in enumerate(slots):
        if j in paired:
            continue
        k = abs(v)
        if compact and j not in used:
            if k in reserve:
                continue
            reserve.add(k)
        yield j,-k


def restore(A, x, t, s, M, compact=False):
    """Restore t and pass the inputs from other batches."""
    y = A[t]
    V = list(y.slots)
    inv = {v:i for i,v in enumerate(M) if v>=0}
    group = cohort(A,t)
    keep = [(u,a,f) for u,a,f in x.wires if cohort(A,u)!=group]
    for j,v in extra(x.slots,inv,keep,compact):
        inv[j] = len(V)
        V.append(v)
    W = {(u,f):a for u,a,f in y.wires}
    for u,a,f in keep:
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


def stride(B,x):
    """Ordinary ancestors up to the local root, including that root."""
    p=0
    while len(x.rows)==1:
        x=B[x.rows[0]]
        p+=not x.d
    return p


def levels(F,n,compact,p=1):
    """Read the n controls in one pass. They are prefixes of a single forest."""
    first=int(bool(F[-1].a))
    last=first+(n-1)*p
    G=expand(F,last,compact=compact)
    w=(len(G)-len(F)+1)//last if last else 0
    return [G[:len(F)-1+(first+j*p)*w] for j in range(n)]


def expand(A,n,*,compact=False):
    if A is None:
        if n<2:
            return (Col(),)*n
        return (Col(),Col((0,)) if n==2 else Col(d=n-1))
    B=A[:-1]
    if not A or not n:
        return B
    x=A[-1]
    d,r,a=x.d,x.r,x.a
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
        F=()
        for j in range(n):
            F+=(record((j-1,) if j else (),d,r,F),)
        def attach(j,t):
            return replace(t,rows=(len(B)+j-1,) if j else (o,o))
        return B+tuple(attach(j,t) for j,t in enumerate(F))

    if a:
        same = not a[-1].rows
        batch = [a[:-1]]*n if same else levels(a,n,compact,stride(B,x))
        V = x.slots+(tuple(range(1,d+1)) if same and len(a)>1 else ())
        W = x.wires
        result = []
        for j,b in enumerate(batch):
            p = len(B)+j
            y = record((p-1,) if j else x.rows,d,r,b,V,W)
            result.append(y)
            if same and b:
                W+=((p,r+2,tuple(range(len(V)))),)
        return B+tuple(result)

    children = [restore(A,x,*v,compact=compact) for v in offers(A,x)]
    out = []
    for _ in range(n):
        p = len(B)+len(out)
        out.append(Col(x.rows))
        out.extend(replace(y,rows=(p,)) for y in children)
    return B+tuple(out)


def counts(A):
    if A is None:
        return None
    cache = {id(()):0}

    def size(F):
        if id(F) not in cache:
            cache[id(F)] = sum(1+size(z.a) for z in F)
        return cache[id(F)]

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
            w[0] += size(x.a)+bool(x.wires)
        W.append(w)
    return tuple(w[0] for w in W)


def via(*steps,compact=False):
    A = None
    for n in steps:
        A = expand(A,n,compact=compact)
    return A

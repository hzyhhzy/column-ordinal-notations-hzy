"""Read the largest controller, or construct the exact inverse boundary.

These operations concern a standalone, reachable forest at fixed d,r.
No ordinal calculations or large repeated subtractions are needed.
"""
from gwc_phi import Col, record, counts, expand


def diagonal(m, d=2, r=1):
    F = ()
    for i in range(m):
        F += (record((i-1,) if i else (), d, r, F),)
    return F


def maximum(F):
    """The local lower boundary is Φ(J(P)). Return P and the equality test."""
    if not F:
        raise ValueError("zero is below the first value")
    i = max(range(len(F)), key=lambda j: counts(F[j].a))
    return F[i].a, i == len(F)-1


def change(ids, old, n, width=1):
    """Prefix lengths in the enclosing chain after old[n]. The rule for n=0
    also handles truncation to a prefix which ends inside a copied block."""
    m = len(old)
    if not n or not old[-1].rows:
        return [i for i in ids if i < m-1]+[m-1]
    start = 1 if old[-1].a else 0
    return ids[:-1]+[m-1+k*width for k in range(start,n+1)]


def enclosing(D, ids, d=2, r=1):
    return tuple(record((i-1,) if i else (), d, r, D[:j])
                 for i,j in enumerate(ids))


def boundaries(D, d=2, r=1, *, compact=False):
    """Read a local forest D from left to right.

    Each emitted number j stands for the controller D[:j]. The certificate
    can include equal entries, or jump over the interior of a copied block.
    Ancestor steps cost one each. A whole run through nonempty controllers
    is skipped using the already known target digit.
    """
    weights = counts(D)
    m = len(D)
    if m < 2:
        return list(range(m+1))
    i = next((j for j,w in enumerate(weights) if w != (2<<j)-1),m)
    ids = list(range(i+1))
    if i == m:
        return ids
    x = diagonal(i+1,d,r)[i]
    memo = {}
    def total(F):
        if id(F) not in memo:
            # Keep the object alive while its identity is in the cache.
            memo[id(F)] = (F,sum(1+total(y.a) for y in F))
        return memo[id(F)][1]

    def cut(y, u):
        a = y.a
        j = 0
        while u and u >= 1+total(a[j].a):
            u -= 1+total(a[j].a)
            j += 1
        b = a[:j]
        if u:
            b += (cut(a[j],u-1),)
        marks = sum(not z.rows for z in a[max(len(b),1):])
        v = y.slots+tuple(range(1,y.d+1))*marks
        return record(y.rows,y.d,y.r,b,v,y.wires)

    while i < m:
        target = weights[i]
        # x has strictly larger weight than the desired column. Recover
        # the last one-step predecessor. Every ordinary step climbing one
        # parent and every discarded terminal emits the prefix of length i.
        while True:
            if not x.rows:
                raise ValueError("inaccessible forest")
            p, = x.rows
            base = 1+weights[p]
            if x.wires and target <= base:
                ids.append(i)
            if target >= base:
                y = cut(x,target+1-base-int(bool(x.wires)))
                break
            ids.append(i)
            if target == base-1:
                y = Col(x.rows)
                break
            x = D[p]

        if i == m-1:
            return ids+[m]
        origin = D[:i]+(y,)
        old_i = i
        n = 1
        while True:
            # The generator used by NER can also stop inside a block.
            # This reference version materializes the final block.
            F = expand(origin,n,compact=compact)
            actual = counts(F)
            while i < min(len(F),m) and weights[i] == actual[i]:
                i += 1
            if i == m:
                return ids+[m]
            if i < len(F):
                if i == old_i or actual[i] < weights[i]:
                    raise ValueError("inaccessible forest or different parameters")
                x = F[i]
                break
            ids.append(i)
            n += 1
    raise AssertionError("unreachable")


def phi(D, d=2, r=1, *, compact=False):
    """Unique standard forest of local rank Φ_{d,r}(J(D))."""
    return enclosing(D,boundaries(D,d,r,compact=compact),d,r)

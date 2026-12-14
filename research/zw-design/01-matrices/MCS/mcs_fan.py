"""A multicolumn variant of ungrouped MCS. The old binary alphabet is enough.

A new table uses each earlier copy as a source, nearest first.
arity=2 is literally mcs.fs. By default every earlier copy participates.
Set grouped=True throughout a run to restrict creation to a single group.
Use on reachable finite expressions. No automatic resource limits.
"""
from mcs import seed, key, show, carry, seam


def fs(a, n, arity=None, *, grouped=False):
    if arity is not None and arity < 2:
        raise ValueError("arity counts source and target columns, minimum 2")
    if a is None:
        return seed(n)
    if not n or not a or not a[-1]:
        return a[:-1]

    h, f = a[-1][-1]
    c, p, j = f[0][0], *f[-1]
    move, d = dict(f), j-p

    def step(z):
        if z is None or z < c:
            return z
        return z+d if z >= p else move.get(z)

    out = list(a[:-1])
    history = [list(range(j+1))]
    for b in range(1, n+1):
        prev = history[-1]
        now = [step(z) for z in prev]
        for i in range(p, j):
            word = list(carry(a[-1][:-1], prev) if i==p else carry(a[i], now))
            if h and (not grouped or i==c or a[i] and
                      a[i][0][0]==c+1 and a[i][0][1][0][0]==c):
                for lag in range(1,b+1):
                    s = b-lag if arity is None else b-min(lag,arity-1)
                    src = history[s]
                    g = tuple((src[z], now[z]) for z in range(c,i+1) if now[z] is not None)
                    word.append((src[h-1], g))
            if i==p:
                word.extend(seam(word, a[p], c, now))
            out.append(tuple(word))
        history.append(now)
    return tuple(out)

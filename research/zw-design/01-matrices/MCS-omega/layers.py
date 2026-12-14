"""d synchronized layers over the previous seed. Layers are ordinary terms.

The logical step uses no physical coordinates and does not need t.
The physical witness uses MCS-omega itself, including its usual tail test.
"""
from mcs_omega import expand, move, seed


def diagonal(t, d, n):
    if min(t,d) < 1 or n < 0:
        raise ValueError("need t,d>0, n>=0")
    return (expand(seed(t+2),n),)*d


def encode(rows, t):
    d = len(rows)
    x = len(rows[0])
    assert all(len(r)==x for r in rows)
    out = []
    for j in range(x):
        for s, row in enumerate(rows):
            w = [(d*j+t, ((d*j, d*j+s),))] if s else []
            for h, f in row[j]:
                c = f[0][0]
                assert h-c<t
                code = d*h if h<=c else d*c+h-c
                g = tuple((d*u+l,d*v+l) for u,v in f
                          for l in range(s+1 if v==j else d))
                w.append((code,g))
            out.append(tuple(w))
    return tuple(out)


def choose(rows):
    return next((s for s in reversed(range(len(rows))) if rows[s] and rows[s][-1]), None)


def layered_step(rows, n, s=None):
    """Use topmost nonempty layer unless s is explicitly chosen."""
    if s is None:
        s = choose(rows)
    if not n or s is None:
        return tuple(a[:-1] for a in rows)
    h, f = rows[s][-1][-1]
    c, (p,x) = f[0][0], f[-1]
    D = x-p
    table = dict(f)

    def go(z):
        if z is None or z < c:
            return z
        return z+D if z >= p else table.get(z)

    def registration(i, b, prev, cur):
        if not h:
            return ()
        direct = h > c+1
        grade = h-1 if direct else prev[h-1]
        arrows = tuple((z if direct else prev[z],cur[z]) for z in range(c,i+1)
                       if cur[z] is not None)
        return ((grade,arrows),)*(1 if direct else b)

    active = expand(rows[s],n)
    out = [list(a[:-1]) for a in rows]
    cur = list(range(x+1))
    lower = ()
    for b in range(1,n+1):
        prev,cur = cur,[go(z) for z in cur]
        for i in range(p,x):
            j = i+b*D
            added = registration(i,b,prev,cur)
            for u,a in enumerate(rows):
                if u==s:
                    w = active[j]
                elif i==p and u<s:
                    w = tuple(move(a[x],prev))+lower
                else:
                    w = tuple(move(a[i],cur))+added
                out[u].append(w)
        # The last body of this copy gives the next seam on lower layers.
        lower = registration(x,b,prev,cur)
    return tuple(tuple(a) for a in out)


def physical_step(a, d, n, s, verify_ticks=0):
    """Realize a layer choice. Optionally check the grade reduction literally."""
    if not n or s is None:
        return a[:-d], 0
    a = a[:len(a)-d+s+1]
    h,f = a[-1][-1]
    c = f[0][0]
    ticks = 0
    if d>1 and 0<h<=c:
        assert h%d==0
        target = a[:-1]+(a[-1][:-1]+((h-d+1,f),),)
        if verify_ticks:
            while a != target:
                if ticks>=verify_ticks:
                    raise RuntimeError("literal seam budget")
                a=expand(a,1)[:len(a)]
                ticks+=1
        a=target
    result = expand(a,n)
    return result[:len(result)-s], ticks

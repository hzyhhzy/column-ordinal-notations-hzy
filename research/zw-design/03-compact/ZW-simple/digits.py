from itertools import count


def stream(d, W):
    if d > 1:
        V = W
        for j in count():
            t = d, V
            yield t
            r = -j-1 if j < len(W) else min(j, d)
            V = V + [(t, r, range(len(V)))]
    while True:
        yield 1, []
        for (g,V), r, f in W:
            i = -r-1
            s = r if r >= 0 else g if i == f[i] == len(V[i][2]) and -g <= V[i][1] < 0 else 0
            p = {j if j < i else x: j for j,x in enumerate(f)
                 if i < 0 or j < i or V[j][1] > V[i][1]}
            E = [(t, min(q,s-1), [p.get(x,len(V)+x) for x in m])
                 for t,q,m in W] if s else []
            yield g, V+E


def read(a):
    rows = ((i, []) for i in count(1))
    out = []
    for d in a:
        h, W = t = next(rows)
        if type(d) is not int or not 1 <= d <= h: raise ValueError(a)
        if d < h:
            rows = stream(d, W)
            t = next(rows)
        out.append(t)
    return out


def fs(a, n):
    if type(n) is not int or n < 0: raise ValueError(n)
    if a is None: return list(range(1,n+1))
    if not a: return []
    h, W = read(a)[-1]
    block = [] if h == 1 else [h-1] if h > 2 else [1] + [g for (g,_),_,_ in W]
    return a[:-1] + block*n

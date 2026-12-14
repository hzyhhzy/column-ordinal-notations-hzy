from itertools import count


def stream(d, W):
    if d > 1:
        marks = [-1] + [k for k,(_,_,f) in enumerate(W) if k==len(f)]
        V = W
        for j in count():
            t = d, V
            yield t
            i = marks[j] if j<len(marks) else len(V)-1
            V = V + [(t, i, range(len(V)))]
    while True:
        yield 1, []
        for (g,V), i, f in W:
            if i >= 0 and f[i] == i == len(V[i][2]):
                p = {j if j<i else x: j for j,x in enumerate(f) if j<i or V[j][0][0]<V[i][0][0]}
                V = V + [(t,k,[p.get(x,len(V)+x) for x in m]) for t,k,m in W]
            yield g, V


def read(a):
    rows = ((h, []) for h in count(1))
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
    block = [] if h == 1 else [h-1] if h > 2 else [1] + [t[0] for t,_,_ in W]
    return a[:-1] + block*n

def fs(a, n):
    if not a: return list(range(1, n+1)) if a is None else []
    h, W, start = 0, [], 0
    for t,d in enumerate(a):
        if h == 0: g,B,j,f = t+1, [], 0, ()
        elif h > 1: g,B,j,f = h, W, t-start, ()
        else:
            r = (t-start) % (len(W)+1)
            g,B,j,f = W[r-1] if r else (1,[],0,())
        if type(d) is not int or not 1 <= d <= g: raise ValueError(a)
        if d == g and t+1 < len(a): continue

        V = B + [(g,B,k,range(len(B)+k)) for k in range(j)]
        cuts = [-1] + [r for r,(_,_,_,m) in enumerate(B) if len(m)==r]
        i = cuts[j] if j < len(cuts) else len(V)-1
        if f and i >= 0 and f[i] == i:
            p = {k if k<i else x:k for k,x in enumerate(f) if k<i or V[k][0]<V[i][0]}
            V += W if t+1 == len(a) else [(u,E,l,[p.get(x,len(f)+x) for x in m]) for u,E,l,m in W]
        h, W, start = d, V, t
    if h == 1 or not n: return a[:-1]
    return a[:-1] + ([h-1] if h>2 else [1]+[z[0] for z in W])*n

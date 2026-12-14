def grow(g,V,W,i):
    if g:
        y = (g-1,V,W)
        for _ in range(i): y = (g-1,V+[1,2],W+[(y,3,range(len(y[1])))])
        return [y]
    H,C = [],[]
    for r in reversed(range(len(W))):
        (b,P,J),s,f = W[r]
        A = [(s,f)] if s else []
        A += [(3,[t if t<j else f[t] if abs(v)<k else -1 for t,v in enumerate(P)])
              for j,k in enumerate(P) if b and s<3 and k>0 and V[f[j]]>0]
        for a,M in A:
            if not H:
                H,C = [(b,P,J)],[(b,P,J)]
                continue
            if not b: continue
            u = {v:t for t,v in enumerate(M) if v>=0}
            U = [(Y,min(c,a-1),[u.get(t,len(P)+t) for t in h]) for Y,c,h in W[:r]+W[r+1:]]
            C.insert(len(C) if a>1 else 0,(b,P+[-abs(v) for v in V],J+U))
    return H+[T for j in range(1,i+1) if (T:=step(C,j)) is not None]

def step(S,i):
    for k in range(len(S)-1,-1,-1):
        x = S[k]
        if type(x)==list: return S[:k]+[T for j in range(i+1) if (T:=step(x,j)) is not None]
        if T:=grow(*x,i): return S[:k]+T

def fs(A,n):
    if A is None: return [[(n-1,[],[])]] if n else []
    return step(A,n-1) if A else []

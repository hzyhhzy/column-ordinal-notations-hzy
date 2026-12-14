def calls(V,W):
    C = []
    for r,((b,P,J),s,f) in enumerate(W):
        A = [(s,f)] if s else []
        A += [(3,[t if t<j else f[t] if abs(v)<k else -1 for t,v in enumerate(P)])
              for j,k in enumerate(P) if s<3 and k>0 and V[f[j]]>0]
        for a,M in A:
            u = {v:t for t,v in enumerate(M) if v>=0}
            U = [(Y,min(c,a-1),[u.get(t,len(P)+t) for t in h]) for Y,c,h in W[:r]+W[r+1:]]
            C.append((b,P+[-abs(v) for v in V],J+U))
    return tuple(C)

def step(S,i):
    if not S: return
    T,x = S[:-1],S[-1]
    if type(x)==list: return T+[t for j in range(i+1) if (t:=step(x,j)) is not None]
    if not x: return T+[t for j in range(1,i+1) if (t:=step(T,j)) is not None]
    g,V,W = x[-1]
    if g==1: return T+[x[:-1]+calls(V,W)]*i
    y = (g-1,V,W)
    T.append(x[:-1]+(y,))
    for _ in range(i):
        y = (g-1,V+[1,2],W+[(y,3,range(len(y[1])))])
        T.append(x[:-1]+(y,))
    return T

def fs(A,n):
    if A is None: return [[((n-1,[],[]),)]] if n>1 else [[]]*n
    return step(A,n-1) if A else []

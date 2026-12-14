def seed(g): return ((),(((g,),0),))

def choices(g,V,W,i):
    T,R = ([(g-1,V,W)] if g>2 else []),[]
    if T:
        for _ in range(i): T = [(g-1,V+[1,2],W+[(T[0],3,range(len(T[0][1])))])]
        return T
    for (b,P,J),s,f in reversed(W):
        A = [(s,f)] if s else []
        A += [(3,[t if t<j else f[t] if abs(v)<k else -1 for t,v in enumerate(P)])
              for j,k in enumerate(P) if b>2 and s<3 and k>0 and V[f[j]]>0]
        for a,M in A:
            if not T: T.append((b,P,J)); continue
            if b==2 or a==1 and not P: continue
            u = {v:t for t,v in enumerate(M) if v>=0}
            U = [(Y,min(c,a-1),[u.get(t,len(P)+t) for t in h]) for Y,c,h in W]
            (R if a>1 else T).append((b,P+[-abs(v) for v in V],J+U))
    T+=R or T[:1]
    return T[:1]+[Q for j in range(i) if (Q:=step(T[1:],j+1)) is not None]

def step(S,i):
    for k in range(len(S)-1,-1,-1):
        if type(x:=S[k])==list: return S[:k]+[Q for j in range(i+1) if (Q:=step(x,j)) is not None]
        if T:=choices(*x,i): return S[:k]+T


def key(x): return x+(float('inf'),) if x else ()

def child(x,i): return (x[0]-1,) if len(x)==1 and x[0]>0 and not i else x+(i,)

def prev(x):
    while len(x)>1 and not x[-1]: x = x[:-1]
    return child(x[:-1],x[-1]-1) if len(x)>1 else ()

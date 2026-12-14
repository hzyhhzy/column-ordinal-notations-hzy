def seed(g): return ((),(((g,),0),))

def choices(g,V,W,i):
    T = [(g-1,V,W)] if g>2 else []
    if T:
        for j in range(i):
            T.append((g-1,V+[1,2],W+[(T[j],3,range(len(T[j][1])))]))
        return T
    for (b,P,J),s,f in reversed(W):
        k,A = (len(P) if s==3 else 0), ([(s,f)] if s else [])
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                A.append((3,[t if t<j else f[t] if abs(v)<k else -1 for t,v in enumerate(P)]))
        for a,M in A:
            u = {v:t for t,v in enumerate(M) if v>=0}
            U = [(Y,min(c,a-1),[u.get(t,len(P)+t) for t in h]) for Y,c,h in W]
            T.append((b,P+[-abs(v) for v in V],J+U))
    return [W[-1][0]]+T[1:] if W and W[-1][1]==3 else T

def branch(D,i):
    X,R = D[-1],[]
    if type(X)==tuple:
        A,T = X
        Y = fs(A,i+(A[1][0][0][0]==-2),T)
        return D[:-1]+[(Y,T)]*(len(Y)>1)
    if len(X)==1:
        g,V,W = X[0]
        if g==1: return D[:-1]
        T = choices(g,V,W,i)
        if g>2: return D[:-1]+[[T[-1]]]
        if not T:
            for _ in range(i+1): R = [(seed(-2),R)]
            return D[:-1]+R
        if W[-1][1]==3: R.append([T[0]])
    for j in range(i):
        B = [z for x in X for z in choices(*x,j)]
        T = [B,B] if B else []
        for _ in range(j): T = [(seed(-2),T)]
        R.append((seed(-1),T))
    return D[:-1]+R

def key(x): return x+(float('inf'),) if x else ()

def child(x,i): return (x[0]-1,) if len(x)==1 and x[0]>0 and not i else x+(i,)

def leaf(x,T=()):
    D = T if x[0]<0 else [[(x[0],[],[])]]*(x[0]>0)
    for i in x[1:]: D = branch(D,i)
    return not D

def prev(x):
    while len(x)>1 and not x[-1]: x = x[:-1]
    return child(x[:-1],x[-1]-1) if len(x)>1 else ()

def fs(A,n,T=(),test=leaf):
    if A is None: return seed(n-1) if n else ()
    if not A or not n or not A[-1]: return A[:-1]
    B,C,(h,p) = A[:-1],A[-1][:-1],A[-1][-1]
    if not test(h,T):
        j = 0
        while C and key(child(h,j))<=key(C[-1][0]): j += 1
        return B+tuple(C+((child(h,j+i),p),) for i in ([n-1] if h[0]==-2 else range(n)))
    r,w = prev(h),len(B)-p
    if r and (not C or C[-1][0]!=r): C += ((r,p),)
    U = tuple((a,q) for a,q in B[p] if key(a)>key(r))
    if h[0]<0 and not r and not p: return B
    if h[0]==-2 and n==1: return B+(C,)*bool(C)
    n -= h[0]==-2 and (w>1 or bool(U))
    def move(Y,i): return tuple((a,q+i*w if q>=p else q) for a,q in Y)
    for i in range(n): B += (move(C,i)+U,)+tuple(move(Y,i+1) for Y in A[p+1:-1])
    return B

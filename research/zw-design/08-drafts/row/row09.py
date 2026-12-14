def seed(g): return ((),(((g,),0),))

def choices(X,i):
    g,V,W = X
    T = ()
    if g>1:
        Y,P = (g-1,V,W), V+[1,2]
        for _ in range(i):
            T += (Y,)
            Y = (g-1,P,W+((Y,3,tuple(range(len(Y[1])))),))
        return T+(Y,)
    for (b,P,J),s,f in reversed(W):
        k,A = (len(P) if s==3 else 0), ([(s,f)] if s else [])
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                A.append((3,tuple(t if t<j else f[t] if abs(v)<k else -1 for t,v in enumerate(P))))
        for a,M in A:
            u = {v:t for t,v in enumerate(M) if v>=0}
            U = ((Y,min(c,a-1),tuple(u.get(t,len(P)+t) for t in h)) for Y,c,h in W)
            T += ((b,P+[-abs(v) for v in V],J+tuple(U)),)
    if W and W[-1][1]==3: T = (W[-1][0],)+T[1:]
    return T

def branch(D,i):
    X,L = D[-1],D[:-1]
    if len(X)==2:
        A,T = X
        Y = fs(A,i,T)
        if i and not Y[len(A)-1]: Y = A[:-1]
        return L+((Y,T),)*(len(Y)>1)
    S, = X
    if len(S)==1:
        T = choices(S[0],i)
        if S[0][0]>1: return L+(((T[-1],),),)
        if len(T)<2: return branch(L+((seed(-1),((T,),)*bool(T)),),i+1)
        L += (((T[0],),),)
    for j in range(i + (len(S)>1)):
        B = sum((choices(Y,j) for Y in S),())
        L += ((seed(-1),((B,),)*(j+1)*bool(B)),)
    return L

def key(x): return x+(float('inf'),) if x else ()

def child(x,i): return (x[0]-1,) if len(x)==1 and x[0]>0 and not i else x+(i,)

def leaf(x,T=()):
    D = T if x[0]<0 else ((((x[0],[],()),),),)*(x[0]>0)
    for i in x[1:]: D = branch(D,i)
    return not D

def prev(x):
    while len(x)>1 and not x[-1]: x = x[:-1]
    return child(x[:-1],x[-1]-1) if len(x)>1 else ()

def fs(A,n,T=()):
    if A is None: return seed(n-1) if n else ()
    B = A[:-1]
    if not A or not n or not A[-1]: return B
    C,(h,p) = A[-1][:-1],A[-1][-1]
    if not leaf(h,T):
        j = 0
        while C and key(child(h,j))<=key(C[-1][0]): j += 1
        return B+tuple(C+((child(h,j+i),p),) for i in range(n))
    r,w = prev(h),len(B)-p
    if r and (not C or C[-1][0]!=r): C += ((r,p),)
    U = tuple((a,q) for a,q in B[p] if key(a)>key(r))
    def move(Y,i): return tuple((a,q+i*w if q>=p else q) for a,q in Y)
    for i in range(n): B += (move(C,i)+U,)+tuple(move(Y,i+1) for Y in A[p+1:-1])
    return B

O = ()
def arm(h,E=((),()),p=-1): return ((p,(O,),h,E),)
def root(p): return O if p<0 else ((p,(O,)),)
def seed(W): return O, ((0,(W,)),)

def chain(g,E,n):
    for _ in range(n):
        yield g,E
        P,A = E
        E = P+((g,) if g else ()), A+((g,E,tuple(range(len(P)))),)

def joins(E):
    P,A = E
    D = [(i,g,B,f) for g,B,f in A for i,x in enumerate(f) if i==x and P[i]>0 and B[0][i]>0]
    b = max((t[0] for t in D),default=-1)
    for i,g,(Q,F),f in reversed(D):
        if i!=b: continue
        u = {j if j<i else x:j for j,x in enumerate(f) if j<i or abs(Q[j])<Q[i]}
        extra = [x for x in range(len(P)) if x not in u]
        u.update((x,y) for y,x in enumerate(extra,len(Q)))
        R = Q+tuple(-abs(P[x]) for x in extra)
        yield g,(R,F+tuple((k,T,tuple(map(u.get,m))) for k,T,m in A))

def stage(p,h,E,n,l):
    if h<0:
        g,V = E
        if not g and (D:=tuple(joins(V))):
            I = range(1,n+1) if h==-1 else (-h-1,)*n
            return (root(p),)+tuple(arm(-j-1,t,p) for j in I for t in D)
        if h==-1: return stage(p,g,V,n,l)
        A = (root(p),)
        for _ in range(n): A += stage(p,g,V,-h-1,l+len(A))
        return A
    if not h:
        while not h and (t:=next(joins(E),None)): h,E=t
        if h: return (root(p),)+stage(p,h,E,n,l+1)
    if h: return tuple(arm(g,V,p) for g,V in chain(h-1,E,n))
    body = tuple(arm(g or -1,V if g else (g,V),0) for g,V,_ in E[1][-1:])
    Q = (O,root(0))+body+(root(1),((0,(O,)),(0,(O,O))))
    A = ()
    for i in range(n):
        A += root(p if not i else l+2*i-1), ((l+2*i,(Q,)),)
        Q = seed(Q)
    return A

def skip(W): return len(W[-1][0])>2 or W[-1][-1][0]<len(W)-2

def fs(A,n):
    if A is None: return (arm(n-2),) if n>1 else (O,)*n
    B = A[:-1]
    if not n or not A or not A[-1]: return B
    C = A[-1]
    if len(C[0])>2: return B+stage(C[0][0],*C[0][2:],n,len(B))
    U,(b,t) = C[:-1],C[-1]
    m,W = len(B)-b,t[-1]
    def move(F,j): return tuple((p+(p>=b)*j*m,*r) for p,*r in F)
    for j in range(n):
        V,s = move(U,j),U[-1][1] if U else ()
        a = () if not W else (fs(W,j+1-skip(W)),) if W[-1] else (W[:-1],)*(j+1)
        for q in a:
            s = tuple(y for y in s if y>=q)+(q,)
            V += ((b+j*m,s),)
        V += tuple((p,r) for p,r in A[b] if r>s)
        B += (V,)+tuple(move(F,j+1) for F in A[b+1:b+m])
    return B

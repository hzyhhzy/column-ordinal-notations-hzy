def joins(E):
    P,A = E
    for g,B,f in A:
        Q,F = B
        yield g,B
        for i,a in enumerate(Q):
            if a<=0 or f[i]!=i or P[i]<=0: continue
            u = {x:x for x in range(i)}
            u.update((x,j) for j,x in enumerate(f) if abs(Q[j])<a)
            R = list(Q)
            for x,b in enumerate(P):
                if x not in u:
                    u[x]=len(R)
                    R.append(-abs(b))
            yield g,(tuple(R),F+tuple((k,T,tuple(map(u.get,m))) for k,T,m in A))

def chain(h,E,n):
    for j in range(n):
        yield h,E
        P,A=E
        E=P+((h,) if h else ()),A+((h,E,tuple(range(len(P)))),)

O=()
def arm(h=0,E=((),()),p=-1): return ((p,(O,),h,E),)
def root(p): return () if p<0 else ((p,(O,)),)
def seed(Q): return (O,((0,(Q,)),))

def stage(p,h,E,n,l):
    if h: return tuple(arm(g,V,p) for g,V in chain(h-1,E,n))
    body=tuple(arm(g,V,0) for g,V in joins(E))
    Q=(O,root(0))+body+(root(1),((0,(O,)),(0,(O,O))))
    A=()
    for i in range(n):
        A+=(root(p if not i else l+2*i-1),((l+2*i,(Q,)),))
        Q=seed(Q)
    return A

def fs(A,n):
    if A is None: return (arm(n-2),) if n>1 else (O,)*n
    B=A[:-1]
    if not n or not A or not A[-1]: return B
    C=A[-1]
    if len(C[0])>2: return B+stage(C[0][0],*C[0][2:],n,len(B))
    U,(b,t)=C[:-1],C[-1]
    m=len(B)-b
    def move(F,j):
        return tuple((p+(p>=b)*j*m,*r) for p,*r in F)
    W=t[-1]
    end=W[-1] if W else ()
    d=bool(end) and (not end[0][2] if len(end[0])>2 else end[-1][0]<len(W)-2)
    for j in range(n):
        V,s=move(U,j),U[-1][1] if U else ()
        a=() if not W else ((W[:-1],)*(j+1) if not W[-1] else (fs(W,j+1-d),))
        for q in a:
            s=tuple(y for y in s if y>=q)+(q,)
            V+=((b+j*m,s),)
        V+=tuple((p,r) for p,r in A[b] if r>s)
        B+=(V,)+tuple(move(F,j+1) for F in A[b+1:b+m])
    return B

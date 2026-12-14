O = ()
def root(p): return O if p<0 else ((p,(O,)),)
def arm(X,p=-1): return ((p,(O,),X),)

def gate(P,A):
    C = [(i,r) for r in A for i,x in enumerate(r[2]) if i==x and i<r[3] and min(P[i],r[1][0][i])>0]
    b = max((i for i,r in C),default=-1)
    return b,[r for i,r in C if i==b]

def save(g,E):
    P,A = E
    b = len(P) if g else gate(P,A)[0]
    return P+((g,) if g else ()), A+((g,E,tuple(range(len(P))),b),)

def focus(h,P,A,wide=False):
    if h: return [(h,(P,A))]
    i,D = gate(P,A)
    H,wide = [],wide or i==0
    def key(g,B,f,b): return (len(B[1]),tuple(x for x in f if abs(P[x])<P[i]))
    K = {key(*r):r for r in D} if wide else {}
    for _,(_,F),f,_ in D if wide else ():
        for k,B,m,b in F:
            if i<b and m[i]==i and B[0][i]>0: K.pop(key(k,B,(f[x] for x in m),b),None)
    for g,(Q,F),f,_ in D[-1:]+[r for r in K.values() if r is not D[-1]]:
        u = {j if j<i else x:j for j,x in enumerate(f) if j<i or abs(Q[j])<P[i]}
        J = [x for x in range(len(P)) if x not in u]
        u.update((x,y) for y,x in enumerate(J,len(Q)))
        R = Q+tuple(-abs(P[x]) for x in J)
        H += focus(g,R,F+tuple((k,T,tuple(map(u.get,m)),b) for k,T,m,b in A),wide)
    return H

def stage(p,D,Z,n,l):
    H = [t for h,E in D for t in focus(h,*E)]
    if H:
        A = () if D[0][0] else (root(p),)
        for _ in range(n):
            Z = tuple((h-1,E) for h,E in H),Z
            A += (arm(Z,p),)
            H = [(h,save(h-1,E)) for h,E in H]
        return A
    body = (arm(Z,0),) if Z else ()
    Q = (O,root(0))+body+(root(1),((0,(O,)),(0,(O,O))))
    A = ()
    for i in range(n):
        A += root(p if not i else l+2*i-1), ((l+2*i,(Q,)),)
        Q = O,((0,(Q,)),)
    return A

def skip(W): return len(W[-1][0])>2 or W[-1][-1][0]<len(W)-2

def fs(A,n):
    if A is None: return (arm((((n-2,(O,O)),),O)),) if n>1 else (O,)*n
    B = A[:-1]
    if not n or not A or not A[-1]: return B
    if len((C:=A[-1])[0])>2: return B+stage(C[0][0],*C[0][2],n,len(B))
    U,b,m,W = C[:-1],C[-1][0],len(B)-C[-1][0],C[-1][1][-1]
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

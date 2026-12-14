one,omega = ((0,()),), ((0,()),(1,()))

def unpack(R,S,D):
    if D and D[-1][0]==2*one: D = D[:-1]
    while D and D[-1][0]==3*one:
        _,V,W = D[-1]
        X,Z = next((e for e in reversed(W) if e[3]==R),((),None)),[]
        for B,P,L,s,f in (e for e in W if e[1] is not X[1]):
            k,opt = (len(P) if s==R else 0), ([(s,f)] if s else [])
            for j in reversed(range(len(P))):
                if P[j]>k and V[f[j]]>0:
                    k = P[j]
                    opt.append((R,tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))))
            for a,M in opt:
                u = {v:i for i,v in enumerate(M) if v>=0}
                U = ((b,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e)) for b,Q,J,c,e in W if Q is not P and Q is not X[1])
                Z.append((B,P+[-abs(v) for v in V],L+tuple(U)))
        H = D[:-1]+(X[:3],)*bool(X[0])
        if not Z: return S,H,True
        S,D = S+(H,),H+tuple(Z)
    return S,D,False

def wrap(t,U=one): return U+((len(U),t),)
def T(d,r,A=()): return d,r,(),(wrap((-d,r,(),(((A,[],()),),)),()) if A and A!=one else A)

def parts(X,n):
    Y,m = fs(X,n),len(X)-1
    return [X[:m]]+[Y[:len(Y)-i*(1 if X[-1][1] else (len(Y)-m)//n)] for i in reversed(range(n))]

def step(t,n):
    d,r,B,K = t
    if d<0:
        S,D,repeat = unpack(r+2,K[:-1],K[-1])
        if repeat: return [(d,r,(),S+(D,)*(i+1)) for i in range(n+1)]
        if not D:
            out = [(d,r,(),S)] if S else []
            for i in range(n+1): out.append((1,1,(),wrap(out[-1])+one*(i==0) if out else ()))
            return out
        A,V,W = D[-1]
        P,L,out = V+list(range(1,1-d)),W,[]
        for i,X in enumerate(parts(A,n)):
            Y = (X,V,W) if A[-1]!=one[0] else (X,P if i else V[:],L)
            out.append((d,r,(),S+(D[:-1]+(Y,),)*(X!=one)) if S or X!=one else ())
            L = W+((*Y,r+2,tuple(range(len(Y[1])))),)
        return out
    if B and B[-1]!=one[0]: return [(d,r,Y,K) for Y in parts(B,n)]
    out = [(d,r,B[:-1],K)] if B else []
    b = wrap(out[0])+one if B else ()
    if K and K[-1]!=one[0]: out.extend((d,r,b,Y) for Y in parts(K,n))
    elif K:
        for i in range(n+1): out.append((d,r,wrap(out[-1]) if i else b,K[:-1]))
    elif d==r==1: out += (out or [()])*n
    else:
        for i in range(n+(r>1)):
            a = wrap(out[-1],omega) if i and r>1 else wrap(out[0],omega)+one if B else omega
            out.append(T(d,r-1,a) if r>1 else T(d-1,i+1,a))
    return out

def fs(X,n):
    if X is None: return wrap(T(n,1)) if n else ()
    if not X or not n or X[-1]==one[0]: return X[:-1]
    P,(h,t) = X[:-1],X[-1]
    if t: return P+tuple((h+i,y) for i,y in enumerate(step(t,n)))
    p = max(i for i,x in enumerate(P) if x[0]==h-1)
    return P+(((h-1,()),)+(((h,P[p][1]),) if P[p][1] else ())+P[p+1:])*n

one,omega = ((0,()),), ((0,()),(1,()))

def lower(d,R,H,A,V,W,n):
    if A==3*one: return [H]*(n+1)
    if A!=4*one:
        P,L,out = V+list(range(1,d+1)),W,[]
        for i,X in enumerate(parts(A,n)):
            Y = (X,V,W) if A[-1]!=one[0] else (X,P if i else V[:],L)
            out.append(H+((Y,),)*(X not in (one,2*one)) if H or X!=one else None)
            L = W+((*Y,R,tuple(range(len(Y[1])))),)
        return out
    X = next((e[:3] for e in reversed(W) if e[3]==R),(3*one,[],()))
    Z = [X] if X[0]!=3*one else []
    for B,P,L,s,f in W:
        if s==R and len(W)==1: continue
        k,opt = (len(P) if s==R else 0), ([(s,f)] if s else [])
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                opt.append((R,tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))))
        for a,M in opt:
            u = {v:i for i,v in enumerate(M) if v>=0}
            U = ((b,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e)) for b,Q,J,c,e in W if Q is not P)
            Z.append((B,P+[-abs(v) for v in V],L+tuple(U)))
    return [H+((X,),)+(tuple(Z or [X]),)*i for i in range(n+1)]

def wrap(t,U=one): return U+((len(U),t),)
def T(d,r,A=()):
    return d,r,(),(wrap((-d,r,(),(((((A,[],()),),)*(A!=2*one),),)),()) if A and A!=one else A)

def parts(X,n):
    Y,m = fs(X,n),len(X)-1
    return [X[:m]]+[Y[:len(Y)-i*(1 if X[-1][1] else (len(Y)-m)//n)] for i in reversed(range(n))]

def step(t,n):
    d,r,B,K = t
    if d<0:
        S,F = K[:-1],K[-1]
        G = [tuple(v for v in c if v is not None) for c in zip(*(lower(-d,r+2,D[:-1],*x,n) for D in F if D for x in D[-1]))]
        if G:
            keep = len(F)!=1 or len(F[0][-1])!=1 or G[0]==G[1]
            return [(d,r,(),S+tuple(filter(None,G[0 if keep else i:i+1]))) if S or G[i] else () for i in range(n+1)]
        out = [(d,r,(),S)] if S else []
        for i in range(n+1): out.append((1,1,(),wrap(out[-1])+one*(i==0) if out else ()))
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

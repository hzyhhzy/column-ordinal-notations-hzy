one,omega = ((0,()),), ((0,()),(1,()))

def normal(d,r,A,V,W):
    if A!=2*one: return d,r,(),(A,V,W)
    X = next((e for e in reversed(W) if e[3]),None)
    if not X: return T(1,1)
    R,S = r+2,[]
    for B,P,L,s,f in reversed(W):
        if P is X[1]: continue
        k,opt = (len(P) if s==R else 0), ([(s,f)] if s else [])
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                opt.append((R,tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))))
        for a,M in opt:
            u = {v:i for i,v in enumerate(M) if v>=0}
            U = ((b,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e)) for b,Q,J,c,e in W if Q is not P)
            S.append((a,(B,P+[-abs(v) for v in V],L+tuple(U))))
    if not any(a>1 for a,Y in S):
        x = normal(d,r,*X[:3])
        return 1,1,(),wrap(x)+(one if x[0]<0 else ())
    if len(S)==1: return normal(d,r,*S[0][1])
    y = ()
    for a,Y in sorted(S,key=lambda z:z[0]>1):
        x = wrap((d,r,(),Y))
        y = (1,1,wrap((0,0,wrap((1,1,wrap(y),x)),()))+one,x) if y else (d,r,(),Y)
    return y

def wrap(t,U=one): return U+((len(U),t),)
def T(d,r,A=()): return d,r,(),(wrap((-d,r,(),(A,[],())),()) if A and A!=one else A)

def parts(X,n):
    Y,m = fs(X,n),len(X)-1
    return [X[:m]]+[Y[:len(Y)-i*(1 if X[-1][1] else (len(Y)-m)//n)] for i in reversed(range(n))]

def step(t,n):
    d,r,B,K = t
    if d<0:
        A,V,W = K
        if A==2*one: return step(normal(d,r,*K),n)
        P,L,out = V+list(range(1,1-d)),W,[]
        for i,X in enumerate(parts(A,n)):
            Y = (X,V,W) if A[-1]!=one[0] else (X,P if i else V[:],L)
            out.append((d,r,(),Y) if X!=one else ())
            L = W+((*Y,r+2,tuple(range(len(Y[1])))),)
        return out
    if B and B[-1]!=one[0]: return [(d,r,Y,K) for Y in parts(B,n)]
    out = [(d,r,B[:-1],K)] if B else []
    b = wrap(out[0])+one if B else ()
    if not d:
        for i in range(n+1): out.append((1,1,(),wrap(out[-1]) if i else b))
    elif K and K[-1]!=one[0]: out.extend((d,r,b,Y) for Y in parts(K,n))
    elif K:
        for i in range(n+1):
            out.append((d,r,wrap(out[-1]) if i else b,K[:-1]))
    elif d==r==1: out += (out or [()])*n
    else:
        for i in range(n+(r>1)):
            a = wrap(out[-1],omega) if i and r>1 else wrap(out[0],omega)+one if B else omega
            out.append(T(d,r-1,a) if r>1 else T(d-1,i+1,a))
    return out

def fs(X,n):
    if X is None: return one+((1,T(n,1)),) if n else ()
    if not X or not n or X[-1]==one[0]: return X[:-1]
    P,(h,t) = X[:-1],X[-1]
    if t: return P+tuple((h+i,y) for i,y in enumerate(step(t,n)))
    p = max(i for i,x in enumerate(P) if x[0]==h-1)
    return P+(((h-1,()),)+(((h,P[p][1]),) if P[p][1] else ())+P[p+1:])*n

def digit(h,t): return 1+digit(h,step(t,1)[0]) if t else h+1

one,omega = ((0,()),), ((0,()),(1,()))

def calls(R,V,W):
    for i,(A,P,L,s,f) in enumerate(reversed(W)):
        k,options = (len(P) if s==R else 0), [(s,f)] if s else []
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k,M = P[j],tuple(i if i<j else f[i] if abs(v)<P[j] else -1 for i,v in enumerate(P))
                options.append((R,M))
        if options and (len(W)==1 or s==R and not any(e[3] for e in W[len(W)-i:])): yield A,P,L
        else:
            for a,M in options:
                u = {v:i for i,v in enumerate(M) if v>=0}
                U = ((B,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e))
                     for B,Q,J,c,e in W if Q is not P)
                yield A,P+[-abs(v) for v in V],L+tuple(U)

def wrap(t,U=()): return U+((len(U),t),)
def T(d,r,A=()): return d,r,(),(wrap((-d,r,(),(A,[],()))) if A and A!=one else A)

def parts(X,n):
    Y,m = fs(X,n),len(X)-1
    return [X[:m]]+[Y[:len(Y)-i*(1 if X[-1][1] else (len(Y)-m)//n)] for i in reversed(range(n))]

def step(t,n):
    d,r,B,K = t
    if d<0:
        (A,V,W),y = K,()
        if A==2*one:
            for x in reversed(tuple(calls(r+2,V,W))):
                a = d,r,(),x
                def V1(t): return 1,1,(wrap(t) if t else ())+one,wrap(a)
                z = V1((0,0,wrap(V1(y)),())) if y else a if x[0]==2*one else V1(())
                y = 0,z,(),wrap(z)
            return step(y or T(1,1),n)
        P,L,out = V+list(range(1,1-d)),W,[]
        for i,X in enumerate(parts(A,n)):
            Y = (X,V,W) if A[-1]!=one[0] else (X,P if i else V[:],L)
            out.append((d,r,(),Y) if X!=one else ())
            L = W+((*Y,r+2,tuple(range(len(Y[1])))),)
        return out
    if B and B[-1]!=one[0]: return [(d,r,Y,K) for Y in parts(B,n)]
    out = [(d,r,B[:-1],K)] if B else []
    b = wrap(out[0],() if d else one)+one if B else ()
    if d==r==0:
        for i in range(n+1): out.append((1,1,(),wrap(out[-1]) if i else b))
    elif K and K[-1]!=one[0]: out.extend((d,r,b,Y) for Y in parts(K,n))
    elif K:
        for i in range(n+1):
            out.append((d,r,wrap(out[-1],() if d else one) if i else b,K[:-1]))
    elif not d or d==r==1: out += [r]*(n+1) if not d and not B else (out or [()])*n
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

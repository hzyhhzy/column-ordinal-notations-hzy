one,omega = ((0,()),), ((0,()),(1,()))

def calls(R,V,W):
    for i,(A,P,L,s,f) in enumerate(reversed(W)):
        k,options = (len(P) if s==R else 0), [(s,f)] if s else []
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                M = tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))
                options.append((R,M))
        if options and (len(W)==1 or not i and s==R): yield A,P,L
        else:
            for a,M in options:
                u = {v:i for i,v in enumerate(M) if v>=0}
                U = ((B,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e))
                     for B,Q,J,c,e in W if Q is not P)
                yield A,P+[-abs(v) for v in V],L+tuple(U)

def T(d,r,A=()): return d,r,(),(((0,(-d,r,(),(A,[],()))),) if A and A!=one else A)

def step(t,n):
    d,r,B,K = t
    if d<0:
        A,V,W = K
        if A==2*one:
            y = ()
            for x in reversed(tuple(calls(r+2,V,W))):
                a,B = (d,r,(),x), ((0,(0,0,(),y)),) if y else ()
                z = a if not B and x[0]==2*one else (1,1,B+one,((0,a),))
                y = 0,z,(),((0,z),)
            return step(y or T(1,1),n)
        P,L,out = V+list(range(1,1-d)),W,[]
        for i in range(n+1):
            X = fs(A,i)
            Y = (X,V,W) if A[-1]!=one[0] else (X,P if i else V[:],L)
            out.append((d,r,(),Y) if X!=one else ())
            L = W+((*Y,r+2,tuple(range(len(Y[1])))),)
        return out
    if B and B[-1]!=one[0]: return [(d,r,fs(B,i),K) for i in range(n+1)]
    out = [K] if d==r==0 else [(d,r,B[:-1],K)] if B else []
    b = ((0,out[0]),)+one if B else ()
    if d==r==0:
        for i in range(n): out.append((1,1,(),((0,out[-1]),)))
    elif K and K[-1]!=one[0]: out.extend((d,r,b,fs(K,i)) for i in range(n+1))
    elif K:
        if not B: out.append((d,r,(),K[:-1]))
        for j in range(n+bool(B)):
            out.append((d or 1,r if d else 1,b if b and not j else ((0,out[-1]),),K[:-1]))
    elif not d or d==r==1: out += [r]*(n+1) if not d else (out or [()])*n
    else:
        for i in range(n+(r>1)):
            out.append(T(d,r-1,omega+b) if r>1 else T(d-1,i+1,omega+b))
            if r>1: b = ((0,out[-1]),)
    return out

def fs(X,n):
    if X is None: return one+((1,T(n,1)),) if n else ()
    if not X or not n or X[-1]==one[0]: return X[:-1]
    P,(h,t) = X[:-1],X[-1]
    if t: return P+tuple((h+i,y) for i,y in enumerate(step(t,n)))
    p = max(i for i,x in enumerate(P) if x[0]==h-1)
    tag = ((h,P[p][1]),) if P[p][1] else ()
    return P+(((h-1,()),)+tag+P[p+1:])*n

def digit(h,t): return 1+digit(h,step(t,1)[0]) if t else h+1

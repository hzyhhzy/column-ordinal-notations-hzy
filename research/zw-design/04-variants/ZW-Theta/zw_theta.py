one,omega = ((0,()),), ((0,()),(1,()))

def calls(R,V,W):
    first = True
    for A,P,L,s,f in reversed(W):
        k,options = (len(P) if s==R else 0), [(s,f)] if s else []
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                M = tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))
                options.append((R,M))
        if options and (len(W)==1 or first and s==R): yield A,P,L
        else:
            for a,M in options:
                u = {v:i for i,v in enumerate(M) if v>=0}
                U = ((B,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e))
                     for B,Q,J,c,e in W if Q is not P)
                yield A,P+[-abs(v) for v in V],L+tuple(U)
        if options: first = False

def T(d,r,A=()): return d,r,(),((((A,[],()),) if A!=one else (),),) if A else ()

def step(t,n):
    d,r,B,K = t
    if B and B[-1]!=one[0]: return [(d,r,fs(B,i),K) for i in range(n+1)]
    out = [(d,r,B[:-1],K)] if B else []
    b = ((0,out[0]),)+one if B else ()
    if K and K[-1]:
        U,S = K[-1][:-1],K[-1][-1]
        G = [S[:-1]]*(n+1)
        for A,V,W in S[-1:]:
            P,L = V+list(range(1,d+1)),W
            for i in range(n+1):
                X = fs(A,i)
                if X==one: G[i] += tuple(calls(r+2,V,W))
                elif A[-1]!=one[0]: G[i] += ((X,V,W),)
                else:
                    Y = X,P if i else V[:],L
                    G[i] += (Y,)
                    L = W+((*Y,r+2,tuple(range(len(Y[1])))),)
                    while i and G[i][-1][0]==2*one and any(calls(r+2,V,W)):
                        G[i] = G[i][:-1]+tuple(calls(r+2,*G[i][-1][1:]))
        Q = [U+tuple(G[:i+1]) for i in range(n+1)] if S else [U]*n
        out.extend((d,r,b,K[:-1]+tuple(Q[:i])) for i in range(len(Q)+1))
    elif K:
        if not B: out.append((d,r,(),K[:-1]))
        for j in range(n+bool(B)):
            out.append((d,r,b if b and not j else ((0,out[-1]),),K[:-1]))
    elif d==r==1: out += (out or [()])*n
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

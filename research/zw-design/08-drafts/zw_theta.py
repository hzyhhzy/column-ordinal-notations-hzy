one = ((0,()),)
omega = one + ((1,()),)

def calls(R,V,W,fresh=0):
    S,back = [],()
    for A,P,L,s,f in W[:len(W)-fresh]:
        options = [(s,f)] if s and (s>fresh or W[-1][0]==one) else []
        k = P[-1] if s==R else 0
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                M = tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))
                options.append((R,M))
        if not fresh and A==one: back = ((A,P,L),)
        for a,M in (options if A!=one else ()):
            u = {v:i for i,v in enumerate(M) if v>=0}
            U = ((B,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e))
                 for B,Q,J,c,e in W if Q is not P)
            S.append((A,P+tuple(-abs(v) for v in V),L+tuple(U)))
    return tuple(S) or back

def T(d,r,A=()): return d,r,(),(((A,(),()),),) if A else ()

def step(t,n):
    d,r,B,K = t
    if B and B[-1]!=one[0]: return [(d,r,fs(B,i),K) for i in range(n+1)]
    out = [(d,r,B[:-1],K)] if B else []
    b = ((0,out[0]),)+one if B else ()
    if K and (S:=K[-1]):
        rows = () if any(x[0]==one for x in S) else S
        back = tuple(y for x in S if x[0]==one for y in calls(r+2,*x[1:]))
        G = [()]*(n+1) if rows else [back+tuple(x for x in S if x[0]!=one)]*n
        for A,V,W in rows:
            P,L = V+tuple(range(1,d+1)),W
            for i in range(len(G)):
                if A[-1]!=one[0]: G[i] += ((fs(A,i),V,W),)
                else:
                    Y = A[:-1],P,L
                    L = W+((*Y,r+2,tuple(range(len(P)))),)
                    G[i] += calls(r+2,P,L,1) or (Y,)
        if len({A[-1]==one[0] for A,V,W in rows})>1: G = G[1:]
        out.extend((d,r,b,K[:-1]+tuple(G[:i])) for i in range(len(G)+1))
    elif K:
        if not B: out.append((d,r,(),K[:-1]))
        for _ in range(n+bool(B)):
            out.append((d,r,b or ((0,out[-1]),),K[:-1]))
            b = ()
    elif d==r==1: out += (out or [()])*n
    else:
        for i in range(n+(r>1)):
            out.append(T(d,r-1,omega+b) if r>1 else T(d-1,i+1,omega+b))
            if r>1: b = ((0,out[-1]),)
    return out

def fs(X,n):
    if X is None: return one+((1,T(n,1)),) if n else ()
    if not X or not n: return X[:-1]
    P,(h,t) = X[:-1],X[-1]
    if t: return P+tuple((h+i,y) for i,y in enumerate(step(t,n)))
    if not h: return P
    p = max(i for i,x in enumerate(P) if x[0]==h-1)
    tag = ((h,P[p][1]),) if P[p][1] else ()
    return P+(((h-1,()),)+tag+P[p+1:])*n

def digit(h,t): return 1+digit(h,step(t,1)[0]) if t else h+1

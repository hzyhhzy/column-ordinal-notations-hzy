def C(h,d=0,r=0,g=0,V=(),W=()):
    return h,d,r,g,V,W

def fs(A,n):
    if A is None: return [C(0)]*n if n<2 else [C(0),C(1,n-2)]
    *B,(h,d,r,g,V,W) = A or [C(0)]
    if not n or not h: return B
    if not d:
        p = max(j for j,x in enumerate(B) if x[0]==h-1)
        return B + ([C(h-1)] + B[p+1:])*n
    if not g:
        if r>1: return B + [C(h,d,r-1,i) for i in range(n)]
        if r: B,n,h,d = B+[C(h)],n-1,h+1,d-1
        if not d: return B + [C(h+i) for i in range(n)]
        return B + [C(h,d,i) if i else C(h,d-1) for i in range(n)]
    R = r+2
    if g>1:
        V = V + tuple(range(1,d+1))
        for i in range(n):
            edge = ((len(B)-1,R,tuple(range(len(V)))),) if i else ()
            B.append(C(h,d,r,g-1,V,W+edge))
        return B

    calls = set()
    single = len({t for t,_,_ in W})==1
    for t,s,f in W:
        P = B[t][4]
        if B[t][3]==1 or single:
            if s or any(v>0 and V[f[j]]>0 for j,v in enumerate(P)): calls.add((t,0,()))
            continue
        if s: calls.add((t,s,f))
        k = d if s==R else 0
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                M = tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))
                calls.add((t,R,M))

    block = [C(h,d,r)]
    for t,s,M in sorted(calls):
        _,_,_,m,P,L = B[t]
        if s:
            u = {v:i for i,v in enumerate(M) if v>=0}
            U = {(b,e):c for b,c,e in L}
            for b,c,e in W:
                if b!=t:
                    key = b,tuple(u.get(i,len(P)+i) for i in e)
                    U[key] = max(U.get(key,0),min(s-1,c))
            L = tuple((b,c,e) for (b,e),c in U.items())
            P += tuple(-abs(v) for v in V)
        block.append(C(h+1,d,r,m,P,L))
    return B + block*n

def counts(A):
    return None if A is None else [h+1+(r+g if r else d) for h,d,r,g,_,_ in A]

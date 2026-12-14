from functools import cache

def rise(t,h): return tuple(g for g in t if g>=h)+(h,)

def parts(h,i):
    if not h: return ()
    if not h[-1]: return (h[:-1],)*i
    return (fs(h,i-(h[-1][-1][0]<len(h)-2)),)

def fs(A,n):
    if A is None:
        if not n: return ()
        h=fs(None,n-3) if n>3 else ((),)*(n-1)
        return ((),((0,(h,)),))
    B=A[:-1]
    if not A or not A[-1] or not n: return B
    U,(b,a)=A[-1][:-1],A[-1][-1]
    m=len(B)-b
    def move(C,i): return tuple((p+(p>=b)*i*m,r) for p,r in C)
    for i in range(n):
        V,t=move(U,i),U[-1][1] if U else ()
        for h in parts(a[-1],i+1):
            t=rise(t,h)
            V+=((b+i*m,t),)
        V+=tuple((p,r) for p,r in A[b] if r>t)
        B+=(V,)+tuple(move(C,i+1) for C in A[b+1:-1])
    return B

def counts(A):
    @cache
    def f(i,t):
        s=1
        for p,r in A[i]:
            if r>t:
                s+=f(p,t)
                h=r[-1]
                while h:
                    h=parts(h,1)[0]
                    s+=f(p,rise(t,h))
                t=r
        return s
    return tuple(f(i,()) for i in range(len(A)))

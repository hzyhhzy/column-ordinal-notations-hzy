from functools import cache
O=((),)

def rise(t,h): return tuple(g for g in t if g>=h)+(h,)
def parts(h,i):
    if h==O: return ()
    if h[-1]==((0,(O,)),): return (h[:-1],)*i
    return (fs(h,i)[:len(h)+(i-1)*(len(h)-1-h[-1][-1][0])],)

def fs(A,n):
    if A is None:
        h=O
        for _ in range(n): h=((),((0,(h,)),))
        return h if n else ()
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
                while h!=O:
                    h=parts(h,1)[0]
                    s+=f(p,rise(t,h))
                t=r
        return s
    return tuple(f(i,()) for i in range(len(A)))

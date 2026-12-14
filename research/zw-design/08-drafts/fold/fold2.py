def rise(t,k): return tuple(j for j in t if j>=k)+(k,)

def fs(A,n):
    if A is None: return ((),((0,(n-1,)),)) if n else ()
    B=A[:-1]
    if not A or not A[-1] or not n: return B
    U,(b,a)=A[-1][:-1],A[-1][-1]
    m,k=len(B)-b,a[-1]
    def move(C,i): return tuple((p+(p>=b)*i*m,r) for p,r in C)
    for i in range(n):
        V,t=move(U,i),U[-1][1] if U else ()
        if k:
            for j in range(i+1):
                t=rise(t,k-1)
                V+=((b+i*m,t),)
        V+=tuple((p,r) for p,r in A[b] if r>t)
        B+=(V,)+tuple(move(C,i+1) for C in A[b+1:-1])
    return B

def counts(A):
    memo={}
    def f(i,t):
        key=i,t
        if key in memo:return memo[key]
        s=1
        for p,r in A[i]:
            if r>t:
                s+=f(p,t)+sum(f(p,rise(t,j)) for j in range(r[-1]))
                t=r
        memo[key]=s
        return s
    return tuple(f(i,()) for i in range(len(A)))

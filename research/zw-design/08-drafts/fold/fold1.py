def fs(A,n):
    if A is None: return ((),((0,n-1),)) if n else ()
    B = A[:-1]
    if not A or not A[-1] or not n: return B
    U,(b,d) = A[-1][:-1],A[-1][-1]
    m = len(B)-b
    def move(C,i): return tuple((p+(p>=b)*i*m,k) for p,k in C)
    for i in range(n):
        V = ((b+i*m,d-1),)*(i+1) if d else ()
        B += (move(U,i)+V+A[b][len(U)+len(V):],)+tuple(move(C,i+1) for C in A[b+1:-1])
    return B

def counts(A):
    tab=[]
    for C in A:
        z=[1]
        for j in reversed(range(len(C))):
            p,d=C[j]
            cell = lambda r: tab[p][r] if r<len(tab[p]) else 1
            z.append(z[-1]+cell(j)+d*cell(j+1))
        tab.append(z[::-1])
    return tuple(t[0] for t in tab)

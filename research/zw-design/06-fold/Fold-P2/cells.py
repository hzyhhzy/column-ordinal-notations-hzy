"""A short reader for pure exterior counts. Returns None outside that part.
No imports. Input a is a list of positive integers, n is a nonnegative integer.
"""
def save(A,g):
    V = [(g,[y[1] if x[0]==y[0] else y for y in A[i:]]) for i,x in enumerate(A)]
    for x,v in zip(A,V): x[1]=v
    if g: A.append([g,None])

def resume(A):
    while True:
        i = next((j for j in range(len(A)-1,-1,-1) if A[j][1]),-1)
        if i<0: return 0
        a,(g,V) = A[i]
        A[i:] = [y if type(y) is list else [a,y] for y in V]
        if g: return g

def term(a,n,focus=resume):
    if not a: return []
    A,hi = [],a[0]
    for v in a[:-1]:
        if not 1<=v<=hi: return None
        if v==1: hi=1+focus(A)
        else:
            save(A,v-2)
            hi=v
    b,v = a[:-1],a[-1]
    if not 1<=v<=hi: return None
    if not n or v==1: return b
    if v>2: return b+[v-1]*n
    g=focus(A)
    if g: return b+[1]+[g+1]*n
    def z(i): return i*(3*i+13)//2
    return b+[d for i in range(n) for d in (z(i)+1,z(i+1))]

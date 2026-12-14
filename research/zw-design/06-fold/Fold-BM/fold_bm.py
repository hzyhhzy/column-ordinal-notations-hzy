from functools import cache

def tag(n): return (max(n-1, 0), ((),) if n == 1 else ())
def seed(t): return ((), ((0, (t,)),))
def rise(t, h): return tuple(g for g in t if g >= h) + (h,)

def parts(x, i):
    a, h = x
    if not h:
        if not a: return ()
        y = tag(a)
        for _ in range(i-1): y = a-1, seed(y)
        return (y,)
    if not h[-1]: return ((a, h[:-1]),) * i
    return ((a, fs(h, i - (h[-1][-1][0] < len(h)-2))),)

def fs(A, n):
    if A is None: return seed(tag(n-1)) if n else ()
    B = A[:-1]
    if not A or not A[-1] or not n: return B
    U, (b, t) = A[-1][:-1], A[-1][-1]
    m = len(B) - b
    def move(C, i): return tuple((p+(p>=b)*i*m, r) for p,r in C)
    for i in range(n):
        V, s = move(U, i), U[-1][1] if U else ()
        for h in parts(t[-1], i+1):
            s = rise(s, h)
            V += ((b+i*m, s),)
        V += tuple((p,r) for p,r in A[b] if r > s)
        B += (V,) + tuple(move(C, i+1) for C in A[b+1:-1])
    return B

def counts(A):
    @cache
    def f(i, t):
        s = 1
        for p,r in A[i]:
            if r > t:
                s += f(p, t)
                h = r[-1]
                while h != tag(0):
                    h = parts(h, 1)[0]
                    s += f(p, rise(t, h))
                t = r
        return s
    return tuple(f(i, ()) for i in range(len(A)))

"""A bounded proof-operation test. Many handlers share the same index 0.
Call a preallocated label after each handler. It takes the next handler
as input. The link that enabled the previous call should now be disabled.
"""
from time import perf_counter
from zws import fs, key


def check(length):
    start = perf_counter()
    steps = peak = 0
    a = None

    def W():
        return a[-1][1]

    def step(n):
        nonlocal a,steps,peak
        steps += 1
        if perf_counter()-start>35 or steps>6000 or n>60 or (a and len(a)>4000):
            raise TimeoutError
        if a and n and a[-1][0] == 2:
            D = W()
            if len(D)*sum(len(f) for _,_,f in D)>16000000: raise MemoryError
        b = fs(a,n)
        assert key(b)<key(a)
        a = b
        peak=max(peak,len(W()))

    def jump(j,expected):
        for _ in range(a[-1][0]-2): step(1)
        (g,V),i,f = W()[j]
        assert i==expected and i==f[i]==len(V[i][2]) and V[i][1]<g
        m=len(W())
        step(1)
        for _ in range(m-1-j): step(0)
        k=len(V)
        assert len(W())==k+m and a[-1][0]==g
        assert all(x is y for x,y in zip(V,W()))
        assert W()[k+j][2][i]!=i
        return k

    step(6)
    step(5)                     # public markers 0..3
    step(5)                     # first label points at 2, second at 3
    lower,upper=6,7
    jump(upper,3)
    L=len(W())
    step(L+length+1)            # grow an unbounded number of 0-targets
    pos=2*L+length-1
    for r in range(length-1,-1,-1):
        jump(pos,0)
        assert len(W()[lower][2])==lower
        if r:
            k=jump(lower,2)
            pos=k+2*L+r-1
            assert W()[pos][2][0]==0
    print("handlers =",length,"steps =",steps,"max table =",peak,
          "width =",len(a),"time = %.3f s" % (perf_counter()-start))


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    for l in [1,3,7,10]:
        check(l)

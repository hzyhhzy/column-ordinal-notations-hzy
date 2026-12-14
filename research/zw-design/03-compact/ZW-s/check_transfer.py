"""All command labels 0..3 are early marks, with no numeric capacities."""
from time import perf_counter
from zws import fs, key


def stress():
    a, t, count = None, perf_counter(), 0

    def step(n):
        nonlocal a, count
        count += 1
        if perf_counter()-t > 30 or count>2500 or n>80 or (a and len(a)>3500):
            raise TimeoutError
        if a and n and a[-1][0] == 2:
            D = W()
            if len(D)*sum(len(f) for _,_,f in D)>24000000: raise MemoryError
        b = fs(a,n)
        assert key(b)<key(a)
        a = b

    def W(): return a[-1][1]
    def return_to(j):
        for _ in range(a[-1][0]-2): step(1)
        D,i,f=W()[j]
        assert f and f[i]==i==len(D[1][i][2]) and D[1][i][1]<D[0]
        n,m=len(D[1]),len(W())
        step(1)
        for _ in range(m-1-j): step(0)
        assert len(W())==n+m
        assert all(x is y for x,y in zip(D[1],W()))
        return n

    def save(i):
        assert i<len(W())
        step(i+2)
        e=len(W())-1
        assert W()[e][1]==i
        return e

    step(16)
    step(5)
    # 0..3 public, K has type 2, H type 1.
    K=save(1)
    F=save(3) # accepts H, H(0), G with G less than F
    H=save(2)
    eH=save(H)
    B=save(0)
    A=save(1)
    G=save(2)
    z=return_to(F)
    Y=z+H
    assert W()[z+G][2][H]==Y and W()[z+eH][2][H]==Y
    eK=save(K)
    v=return_to(z+G)
    assert W()[v+eK][2][K]==K and W()[v+eK][2][Y]==H
    u=return_to(v+eK)
    assert W()[u+A][2][H]==Y
    f=return_to(u+A)
    assert W()[f+z+eH][2][H]==H
    g=return_to(f+z+eH)
    return_to(g+B)
    print(K,F,H,eH,B,A,G,Y,eK,'steps:',count,'width:',len(a),'time:',perf_counter()-t)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    stress()

"""Check the msb-to-first-1 formula against actual FS transitions.
Costs are predicted without transported position tables inside a phase.
"""
from time import perf_counter
from random import Random
from zws import fs, key

rng = Random(628643)
start = perf_counter()
stats = dict(tests=0, steps=0, nodes=0, subsequences=0, largest=0)
INF = 10**6


def guard():
    if perf_counter()-start>45 or stats['nodes']>200000 or stats['steps']>40000:
        raise TimeoutError("bounded run check")


def marks(W):
    return [q if len(f)==j else INF for j,(_,q,f) in enumerate(W)]


def phase(h, a, n):
    guard()
    stats['nodes']+=1
    if h==2: return 1
    L=len(a)
    t=1
    for j in range(n):
        t+=phase(h-1,a,n)
        i=j if j<L else 0
        if j+1<n and a and a[i]<h-1:
            t+=phase(h-1,a+[INF]*(len(a)+1),n)
        a=a+[i]
    return t


def skeleton(t):
    while True:
        h,W=t
        yield h,marks(W)
        if not W: break
        t,i,f=W[-1]
        g,V=t
        u=marks(V)
        if f and f[i]==i and u[i]<g:
            yield g,u+[INF]*len(W)


def actual(a,lo,hi,codes):
    # Codes identify a record by content, independent of column index.
    seen={}
    def name(t):
        if id(t) in seen: return seen[id(t)][1]
        h,W=t
        sig=h,tuple((name(b),i,tuple(f)) for b,i,f in W)
        k=codes.setdefault(sig,len(codes))
        seen[id(t)]=t,k
        return k
    seq=[]
    while a[-1][0]>1:
        guard()
        h,W=a[-1]
        if len(W)>65 or len(a)>5000 or len(seq)>400: return None
        seq.append(name(a[-1]))
        stats['steps']+=1
        b=fs(a,rng.randint(lo,hi))
        assert key(b)<key(a)
        a=b
        stats['largest']=max(stats['largest'],len(a))
    return seq


def included(a,b):
    pos=0
    for x in b:
        if pos<len(a) and a[pos]==x: pos+=1
    assert pos==len(a)
    stats['subsequences']+=1


def check(a):
    if not a or a[-1][0]==1 or len(a)>27: return
    refs=list(skeleton(a[-1]))
    assert len(refs)<=2*len(a)-1
    if max(h for h,_ in refs)>5: return
    codes={}
    small=None
    for n in range(1,4):
        c=sum(phase(h,s,n) for h,s in refs)
        low=sum(sum(n**j for j in range(h-1)) for h,_ in refs)
        high=sum(sum((2*n-1)**j for j in range(h-1)) for h,_ in refs)
        assert low<=c<=high
        if n>1: assert low-low0<=c-c0<=high-high0
        low0,c0,high0=low,c,high
        test=actual(a,n,n,codes)
        if test is None: return
        assert len(test)==c
        stats['tests']+=1
        if small is not None:
            included(small,test)
            mid=actual(a,n-1,n,codes)
            if mid is not None:
                included(small,mid)
                included(mid,test)
        small=test


if __name__ == '__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    for h in range(2,6):
        check(fs(None,h))
    for h in range(2,10):
        assert phase(h,[],1)==h-1
        assert phase(h,[],2)==(3**(h-1)+2*h-3)//4
    for _ in range(100):
        a=fs(None,rng.randrange(2,6))
        for _ in range(rng.randrange(5)):
            if not a or len(a)>16: break
            a=fs(a,rng.choice([1,1,2,3]))
        check(a)
    print(stats,"elapsed %.2f s" % (perf_counter()-start))

"""Bounded tests of exact polynomial counts vs. literal ZW-r transitions."""
from collections import Counter
from time import perf_counter
from random import Random
from first import first, skeleton
from zwr import fs, key

clock=perf_counter()
rng=Random(419068)
stats=Counter()


def cap():
    if (stats['calls']>55000 or stats['words']>25000 or
            perf_counter()-clock>45):
        raise TimeoutError('bounded counts verification')


def check(a):
    cap()
    if not a: return
    s=key(a)[1]
    stats['words']+=1
    expected=[]
    h,W=a[-1]
    if h>1: expected=[(h,len(W))]
    while W:
        (g,V),i,f=W[-1]
        if i>=0 and f[i]==i:
            expected.append((g,len(W)+len(V)))
        expected.append((g,len(V)))
        W=V
    assert skeleton(s)==expected
    indices={h:rng.randint(1,4) for h in range(2,11)}
    if rng.randrange(3): indices=rng.randint(1,4)
    t,end=first(s,indices)
    if t>180: return
    L=len(s)
    x=a[-1]
    for _ in range(t):
        cap()
        h,W=x
        assert h>1
        if len(W)>64: return
        n=indices if type(indices) is int else indices[h]
        kids=fs([x],n)
        L+=len(kids)-1
        x=kids[-1]
        stats['calls']+=1
    assert x[0]==1 and L==end
    stats['constant' if type(indices) is int else 'varying']+=1


if __name__=="__main__":
    if not __debug__: raise RuntimeError('Run without -O.')
    for _ in range(230):
        a=fs(None,rng.randint(2,6))
        for t in range(9):
            if not a or len(a)>30: break
            check(a)
            h,W=a[-1]
            a=fs(a,rng.choice([1,1,2,3]) if h>2 else 1)
            if h==2 and W and rng.randrange(2):
                a=a[:len(a)-len(W)+rng.randrange(len(W))+1]
    for n in (1,2,3,4,13,31,100,10**100):
        for h in range(2,25):
            t,L=first(list(range(1,h+1)),n)
            assert t==sum(max(1,2*n-2)**j for j in range(h-1))
            if h==3 and n>=2: assert L==(3*n**3-n*n-6*n+8)//2
        stats['large']+=1
    print(dict(stats),'elapsed %.3fs'%(perf_counter()-clock))

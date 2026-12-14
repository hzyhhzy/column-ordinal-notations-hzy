"""Recheck the finite rank recurrences below S4. Each tuple is a decreasing
list of exponents, e.g. (3,3,0) means omega^3 * 2 + 1. Multiplicity is
expanded only for finite coefficients in small bounded samples.
"""
from random import Random
from time import perf_counter
from collections import Counter
from zws import fs, key

stats=Counter()
rng=Random(46071)
beg=perf_counter()


def add(a,b):
    return tuple(c for c in a if not b or c>=b[0])+b


def live(t,i,f):
    g,V=t
    return bool(f and f[i]==i==len(V[i][2]) and V[i][1]<g)


def analyze(A):
    cache={}
    def estimate(c):
        if id(c) in cache: return cache[id(c)]
        h,W=c
        a=max((estimate(t)[0] for t,_,_ in W),default=())
        if h==3:
            i=0
            while i<len(W) and i==len(W[i][2]): i+=1
            assert all(t[0]==3 and j==len(f) and not l for j,(t,l,f) in enumerate(W[:i]))
            assert not any(live(*l) for l in W[i:])
            d=(max(i,1),)
        elif h==2:
            b=max((estimate(t)[1] for t,i,f in W if not i and live(t,i,f)),default=())
            m=max((i for t,i,f in W if live(t,i,f)),default=0)
            d=add(b,(0,)*(m+1))
        else:
            assert not W and h==1
            d=()
        cache[id(c)]=add(a,d),d
        return cache[id(c)]

    for j,c in enumerate(A):
        if c[0]<=3:
            for t,i,f in c[1]:
                if live(t,i,f): assert t[1][i][1]==0
            estimate(c)
    if not A: return
    h,W=A[-1]
    if h==2:
        stats['eq2']+=1
        returns=fs(A,1)[len(A)-1:]
        assert len(returns)==len(W)+1
        assert estimate(A[-1])[0]==add(max(estimate(y)[0] for y in returns),(0,))
        for line,y in zip(W,returns[1:]):
            if live(*line):
                t,i,f=line
                stats['active']+=1
                if i:stats['positive']+=1
                assert [e[1] if live(*e) else -1 for e in y[1][len(t[1]):]]==[
                    e[1] if live(*e) and e[1]<i else -1 for e in W]
    if h==3:
        stats['eq3']+=1
        last=()
        for y in fs(A,9)[len(A)-1:]:
            e=estimate(y)[0]
            assert last<e<estimate(A[-1])[0]
            last=e
    return estimate


if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    for H in [3,4]:
        a=fs(fs(None,H),18)
        r=analyze(a)
        for j,x in enumerate(a[H-1:]):
            assert r(x)[0]==((0,)*(1+j*(j+1)//2) if H==3 else
                (1,) if j==0 else (1,1) if j==1 else (j,))
    for case in range(800):
        a=fs(fs(None,4),rng.randrange(1,13))
        for i in range(8):
            if perf_counter()-beg>35: raise TimeoutError
            if not a or len(a)>65 or a[-1][0]==1: break
            analyze(a)
            if a[-1][0]==2:
                height,W=a[-1]
                a=fs(a,1)
                a=a[:len(a)-len(W)+rng.randrange(len(W)+1)]
            else:
                a=fs(a,rng.randrange(1,10))
    print(dict(stats), 'elapsed %.3f s' % (perf_counter()-beg))

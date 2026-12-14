"""Structural hypotheses used to remove the two extreme types, on sampled paths."""
from collections import Counter
from random import Random
from time import perf_counter
from zwr import fs

stats=Counter()
rng=Random(177355)
clock=perf_counter()


def cap():
    if perf_counter()-clock>32 or stats['slots']>2500000:
        raise TimeoutError('bounded layer verification')


def bottom(W):
    return max((i+1 for (g,V),i,f in W if i>=0 and i==f[i]
                and V[i][0][0]==2 and i==len(V[i][2])==len(W[i][2])),default=0)


def checks(col,D,N):
    cap()
    h,W=col
    assert h<=D
    for j,((g,V),i,f) in enumerate(W):
        stats['slots']+=1
        if len(f)==j:
            assert h<=g<=D and (g<D or j<N)
        if i<0: continue
        assert len(V[i][2])==i
        if V[i][0][0]==2:
            assert g==2 and i==len(V)-1
        if f[i]!=i: continue
        assert all(e is z for e,z in zip(V[:i+1],W[:i+1]))
    if h!=2 or not W: return
    children=fs([col],1)
    for ((g,V),i,f),child in zip(W,children[1:]):
        y,U=child
        if i<0 or f[i]!=i:
            assert y==g and V is U
            continue
        a=V[i][0][0]
        assert len(U)==len(V)+len(W)
        assert all(len(U[j][2])<j for j in range(len(V),len(U)))
        if a==2:
            assert y==2 and bottom(U)<=i<bottom(W)
            stats['bottom']+=1
        elif a==D: stats['top']+=1
        else: stats['middle']+=1
        for (t,q,old),(v,p,moved) in zip(W,U[len(V):]):
            assert v is t and p==q
            for x,z in zip(old,moved):
                if U[z][0][0]==D and z==len(U[z][2]):
                    stats['high_tests']+=1
                    assert z==x and x<i and x==len(W[x][2])
                if a==D and z<len(V) and U[z][0][0]==D: assert z<i


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    for t in range(1150):
        H=rng.randint(4,10)
        N=rng.randint(1,9)
        a=fs(fs(None,H),N)
        for i in range(22):
            if not a or len(a[-1][1])>48 or len(a)>100: break
            checks(a[-1],H-1,N)
            h,W=a[-1]
            n=1 if h<=2 else rng.choice([1,1,2,3,4,5,9])
            a=fs(a,n)
            if h==2 and W:
                # Expose one freshly returned entry by a finite block of [0]s.
                a=a[:len(a)-len(W)+rng.randrange(len(W))+1]
    assert all(stats[k] for k in ('bottom','middle','top','high_tests'))
    print(dict(stats),'elapsed %.3fs'%(perf_counter()-clock))

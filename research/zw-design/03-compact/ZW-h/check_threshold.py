"""Check the linear threshold and affine flag runs. All tests are bounded."""
from collections import Counter
from itertools import groupby
from random import Random
from time import perf_counter

from probe import Move, probe
from zwh import fs

rng=Random(621253)
stats=Counter()
clock=perf_counter()


def cap():
    if (perf_counter()-clock>35 or stats['flags']>1600000
            or stats['steps']>35000 or stats['columns']>240000):
        raise TimeoutError("bounded mixed-index checks")


def pack(bits):
    return tuple((a,sum(1 for _ in xs)) for a,xs in groupby(bits))


def trace(init,plan,n,explicit=False):
    Move.forward.cache_clear()
    Move.backward.cache_clear()
    a=probe(*init)
    if explicit:
        direct=None
        for i in init: direct=fs(direct,i)
    out=[]
    for s,(slope,c) in enumerate(plan):
        cap()
        stats['steps']+=1
        m=slope*n+c
        h,W=a.at(-1)
        if h==2 and W.size<=1200:
            bits=tuple(W.lookup(j)[2] is not None for j in range(W.size))
            stats['flags']+=W.size
            flags=pack(bits)
        else:
            flags=None
        if explicit and W.size<=85 and a.width<5000 and m<=130:
            if h==2:
                V=direct[-1][1]
                assert bits==tuple(i>=0 and f[i]==i==len(t[1][i][2]) for t,i,f in V)
                stats['direct_blocks']+=1
            direct=fs(direct,m)
        else:
            explicit=False
        a.step(m)
        assert a.width>=len(plan)-s
        tail=[]
        for z in range(len(plan)-s):
            g,V=a.at(-1-z)
            assert g>=2
            if explicit:
                t=direct[-1-z]
                assert (g,V.size)==(t[0],len(t[1]))
                assert len(direct)==a.width
            tail.append((g,V.size))
            stats['columns']+=1
        out.append((a.width,tail,flags))
    return out


def verify(vals,points,d):
    if d==0:
        assert all(x==vals[0] for x in vals)
        return
    if d==1:
        shift=vals[1]-vals[0]
        assert shift>=0
        assert all(x==vals[0]+(n-points[0])*shift for n,x in zip(points,vals))
        return
    x,y,z=vals[:3]
    dd=z-2*y+x
    assert dd>=0
    for n,r in zip(points,vals):
        k=n-points[0]
        assert r==x+k*(y-x)+k*(k-1)//2*dd
    stats['quadratic']+=dd>0


def case(init,plan,full):
    a=probe(*init)
    w=a.width
    if not w or w>45 or a.at(-1)[0]<=2: return
    b=len(plan)
    K=max(slope for slope,_ in plan)
    C=max(abs(c) for slope,c in plan)
    if K==1:
        n0=w+3*C+2*b+5
        stats['unit']+=1
    else:
        U,E=C+b,w+b*C
        D=(K+2)*(E+U+1)
        n0=4*(2*D+2*U+4)+1
        stats['many']+=1
    points=[n0,n0+1,n0+2,n0+9,10**100+stats['steps']]
    obs=[trace(init,plan,n,full and i==0) for i,n in enumerate(points)]
    for row in zip(*obs):
        verify([x[0] for x in row],points,2)
        for t in zip(*(x[1] for x in row)):
            verify([x[0] for x in t],points,0)
            verify([x[1] for x in t],points,1)
        groups=[x[2] for x in row[:-1]]
        if None not in groups:
            verify([len(g) for g in groups],points[:-1],0)
            for t in zip(*groups):
                verify([x[0] for x in t],points[:-1],0)
                verify([x[1] for x in t],points[:-1],1)
            stats['rle']+=1


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    for t in range(245):
        b=rng.randint(3,12)
        K=rng.choice([1,1,1,2,3,5])
        C=rng.randint(0,7)
        init=[rng.randint(3,9)]
        if t%2:
            init.extend(rng.randrange(1,4) for _ in range(rng.randint(1,8)))
        plan=[]
        for s in range(b):
            slope=rng.choice([0,0,0,1,K]) if s else rng.randint(1,K)
            c=rng.randint(-C if slope else 0,C)
            if s>0 and not slope and rng.randrange(2): c=0
            plan.append((slope,c))
        case(init,plan,t<100)
    for h in range(3,9):
        case([h],[(1,-2),(0,0),(1,2),(0,1),(0,0)]*2,True)
    print(dict(stats),"elapsed %.3f s"%(perf_counter()-clock))

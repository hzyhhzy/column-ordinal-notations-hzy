"""Inspect arbitrary affine paths by compressed random access. Finite checks only."""
from collections import Counter
from itertools import groupby
from random import Random
from time import perf_counter
from probe import Move, probe
from zwr import fs


rng=Random(8838162)
stats=Counter()
start=perf_counter()


def cap():
    if (perf_counter()-start>55 or stats['flags']>3000000
            or stats['steps']>60000 or stats['tail']>500000):
        raise TimeoutError('bounded stability tests')


def runs(bits):
    return tuple((v,sum(1 for _ in group)) for v,group in groupby(bits))


def trace(initial,plan,n,check):
    Move.forward.cache_clear()
    Move.backward.cache_clear()
    a=probe(*initial)
    if check:
        direct=None
        for i in initial: direct=fs(direct,i)
    out=[]
    for s,(u,c) in enumerate(plan):
        cap()
        stats['steps']+=1
        m=u*n+c
        flags=None
        if a.width:
            h,W=a.at(-1)
            if h==2 and m and W.size<=850:
                bits=tuple(W.lookup(k)[2] is not None for k in range(W.size))
                stats['flags']+=W.size
                flags=runs(bits)
                if check:
                    assert bits==tuple(i>=0 and f[i]==i for (g,V),i,f in direct[-1][1])
            if check and W.size<=68 and m<=110 and a.width<3500:
                direct=fs(direct,m)
                stats['direct']+=1
            else:
                check=False
        a.step(m)
        if check: assert a.width==len(direct)
        tail=[]
        for dt in range(min(len(plan)-s,a.width)):
            g,V=a.at(-1-dt)
            if check:
                t=direct[-1-dt]
                assert (g,V.size)==(t[0],len(t[1]))
            parts=[]
            pos=0
            for batch,k,p in V.parts:
                parts.append((batch.h,batch.base.size==pos,k))
                pos+=k
            tail.append((g,tuple(parts)))
            stats['tail']+=1
        out.append((a.width,tuple(tail),flags))
    return out


def affine(ys,points):
    rate=ys[1]-ys[0]
    assert rate>=0
    assert all(y==ys[0]+(n-points[0])*rate for y,n in zip(ys,points))


def constant(vals):
    assert len(set(vals))==1,vals


def test(init,plan):
    w=probe(*init).width
    if w>38: return
    b=len(plan)
    # Strictly above twice the intercept bound; slopes are unrestricted.
    D=w+sum(abs(c) for m,c in plan)+b
    n0=2*D+3
    points=[n0,n0+1,n0+2,n0+7,10**80+stats['steps']]
    records=[trace(init,plan,n,i==0) for i,n in enumerate(points)]
    for step in zip(*records):
        widths=[r[0] for r in step]
        x,y,z=widths[:3]
        d=z-2*y+x
        assert d>=0
        for n,size in zip(points,widths):
            u=n-n0
            assert size==x+u*(y-x)+u*(u-1)//2*d
        stats['quadratic']+=d>0
        tails=[e[1] for e in step]
        constant(map(len,tails))
        for row in zip(*tails):
            constant(r[0] for r in row)
            constant(len(r[1]) for r in row)
            for cells in zip(*(r[1] for r in row)):
                constant((a,b) for a,b,_ in cells)
                affine([v for _,_,v in cells],points)
        masks=[e[2] for e in step[:-1]]
        if None not in masks:
            constant(map(len,masks))
            for segment in zip(*masks):
                constant(bit for bit,count in segment)
                affine([count for bit,count in segment],points)
            stats['masks']+=1
    stats['paths']+=1


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    for init in ([4,3,4,1],[4,3,4,1,0],[3,5,2,1],[2],[1],[0],[5,2,2,2,1]):
        test(init,[(0,1),(0,0),(1,-3),(0,2),(3,1),(1,2),(0,0)]*2)
    for sample in range(640):
        b=rng.randint(2,14)
        C=rng.randrange(5)
        init=[rng.randrange(2,9)]+[rng.choice([0,1,1,1,2,2,3]) for i in range(rng.randint(0,8))]
        slopes=[0,0,0,0,1,1,1,2]
        if not sample%4: slopes+=[3,20,10**27+1]
        plan=[]
        for _ in range(b):
            slope=rng.choice(slopes)
            c=rng.randint(-C if slope else 0,C)
            if slope==0 and rng.randrange(3)==0: c=0
            plan.append((slope,c))
        test(init,plan)
    print(dict(stats),'elapsed %.3fs'%(perf_counter()-start))

"""Test ordinary MCS-omega against the synchronized rule, with layer switching."""
from collections import Counter
from random import Random
from time import monotonic

from layers import choose, diagonal, encode, layered_step, physical_step
from mcs_omega import expand, key, seed, show
from scale import gap_path, height, row

end = monotonic()+16
rng = Random(408107)
stats = Counter()


def check(t, rows, n, active, literal=False):
    if monotonic()>end:
        raise RuntimeError("time cap")
    a=encode(rows,t)
    d=len(rows)
    if active is not None and n:
        cell = rows[active][-1][-1]
        h,f=cell
        stats["ordinary"]+=0<h<=f[0][0]
        stats["sparse"]+=f[-1][0]-f[0][0]+1>len(f)
        stats["high"]+=height(cell)>1
        stats["near"]+=height(cell)==1
        stats["low"]+=height(cell)==0 and not h
        stats["interior"]+=0<active<d-1
    z=layered_step(rows,n,active)
    x,ticks=physical_step(a,d,n,active,verify_ticks=2000 if literal else 0)
    y=encode(z,t)
    if x!=y:
        j=next(i for i in range(min(len(x),len(y))) if x[i]!=y[i])
        raise AssertionError((t,d,n,active,j,show(a)[:300],x[j][:3],y[j][:3]))
    assert not a or key(y)<key(a)
    stats["literal_ticks"]+=ticks
    stats["steps"]+=1
    if active is not None:
        assert z[active]==expand(rows[active],n)
        keep=sorted({active,rng.randrange(d)})
        projected=layered_step(tuple(rows[i] for i in keep),n,keep.index(active))
        assert projected==tuple(z[i] for i in keep)
        stats["projects"]+=1
    elif rows[0]:
        assert all(w[-1]==() for w in rows)
    return z


for t in range(1,6):
    for d in range(1,6):
        for n in range(6):
            z=diagonal(t,d,n)
            assert encode(z,t)==expand(row(t,d),n)
            stats["seeds"]+=1
            if n:
                for s in range(d):
                    check(t,z,2,s,True)
for _ in range(350):
    d=rng.randrange(2,6)
    t=rng.randrange(1,6)
    z=diagonal(t,d,rng.randrange(1,6))
    last=None
    for j in range(14):
        if not z[0] or len(z[0])*d>80: break
        if sum(len(f) for a in z for w in a for _,f in w)*d>1800: break
        candidates=[s for s,a in enumerate(z) if a[-1]]
        s=rng.choice(candidates) if candidates and rng.randrange(2) else choose(z)
        n=rng.choice([0,1,1,1,2,2,3])
        if n and last is not None and s is not None and last!=s:
            stats["switches"]+=1
        z=check(t,z,n,s)
        last=s if n else None
# Every step on one chosen layer projects to the prescribed gap construction.
for t in (2,3,4):
    for m in (2,3):
        for s in range(3):
            z=diagonal(t,3,m)
            for n in gap_path(t-1,m)+[1]:
                z=check(t,z,n,s)
print(dict(stats))

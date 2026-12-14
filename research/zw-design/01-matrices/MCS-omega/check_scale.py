"""Finite corroboration of the scale laws. Single process, bounded sizes and time."""
import time
from collections import Counter
from random import Random

from scale import expand, front, height, lift, offsets, order, row, stretch, walk

end = time.monotonic() + 18
stats = Counter()
rng = Random(20261212)


def validate(a, t, m, k, n):
    d = offsets(a, t)
    lengths = [d[i-1] for i in range(1, len(d)) if d[i] == 0] + [d[-1]]
    assert all(m-k <= L <= m for L in lengths)
    assert d[-1] == m-k
    if k and m:
        assert max(lengths) <= m-1
    for w in a:
        for h, f in w:
            if 0 < h <= f[0][0]:
                assert d[h-1] >= m-k
    if k < m:
        cell = a[-1][-1]
        h,f=cell
        stats["ctrl"] += 1
        stats["multi"] += len(f)>1
        stats["sparse"] += f[-1][0]-f[0][0]+1 > len(f)
        stats["ordinary"] += 0<h<=f[0][0]
        stats["direct"] += height(cell) >= 2
        stats["relay"] += height(cell)==1
        stats["delete"] += n==0


def test(t, m, r, slot, indices):
    a = row(t,m)
    b = row(t,m+r)
    up = row(t+r,m)
    for k,n in enumerate(indices):
        if len(b)>100 or sum(len(f) for w in b for _,f in w)>900: break
        if time.monotonic() >= end: raise RuntimeError("time budget")
        validate(a, t, m, k, n)
        assert k < m
        if len(b)*(1+n)>530:break
        a = expand(a, n)
        b = expand(b, n)
        x,D,c,h = front(t,m,indices[:k+1])
        assert x==len(a)-1
        if D is None:
            assert a == ((),)
        else:
            g = tuple((z,z+D) for z in range(c,x-D+1))
            assert a[-1][-1] == (h,g), (t,m,indices[:k+1],(x,D,c,h),a[-1][-1])
        stats["front"]+=1
        if k+1 <= m-slot:
            assert b == stretch(a,t,r,slot), (t,m,r,slot,indices[:k+1])
            stats["horizontal"]+=1
        if k+1<t:
            up = expand(up,n)
            assert up==lift(a,r)
            stats["vertical"]+=1
        if k+1==m:
            validate(a,t,m,k+1,0)


for t in range(1,8):
    for m in range(1,10):
        for r in range(1,4):
            for slot in range(1,m+1):
                for v in ([0]*m,[1]*m,[2]*m,[rng.choice([0,0,1,1,2,3]) for i in range(m)]):
                    test(t,m,r,slot,v)
for i in range(500):
    m=rng.randint(4,16)
    test(rng.randint(1,10),m,rng.randint(1,4),1,[rng.choice([0,1,1,2,3]) for _ in range(m)])
print(dict(stats))

"""Bounded checks of the streaming parser against the records and 19-line numeric reader."""
from collections import Counter
from random import Random
from time import perf_counter
from stream import fs, decode, image
from zwr import fs as full, key
from bare import fs as raw

rng = Random(914717)
start = perf_counter()
stats = Counter()


def check(a):
    if perf_counter()-start>40: raise TimeoutError('stream test time limit')
    s = key(a)[1]
    W,log = decode(s)
    assert len(W)==(len(a[-1][1]) if a else 0)
    assert sum(m for m,_ in log)<=len(a)
    for r,((t,i,f),slot) in enumerate(zip(a[-1][1] if a else [],W)):
        stats['lines']+=1
        w = slot.wire
        assert (w.pointer,w.height,w.base.size)==(i,t[0],len(t[1]))
        assert a[w.origin] is t
        assert list(f)==image(slot,r,log)
        if slot.path: stats['paths']+=1
        if slot.since<len(log): stats['logged']+=1
        assert all(y<r for y in f)
    stats['words'] += 1
    stats['width'] = max(len(s),stats['width'])


def small():
    assert raw([1],10**100)==fs([1],10**100)==[]
    for x in [True, -3, 1.0, 0, 4, None, '2']:
        for a in [[1,x],[1,1,x],[1,2,2,x]]:
            for parse in (decode, lambda z: raw(z,1)):
                try: parse(a)
                except ValueError: continue
                raise AssertionError(a)
    for _ in range(960):
        a = full(None,rng.randrange(1,12))
        for _ in range(19):
            check(a)
            if not a or len(a)>67: break
            h,W = a[-1]
            n = rng.choice([0,1,1,1,1,2] if h==2 else [0,1,1,2,2,3,4,6,7])
            b = full(a,n)
            assert fs(key(a)[1],n) == raw(key(a)[1],n) == key(b)[1]
            if h==2 and n and W and rng.randrange(2):
                b = b[:len(b)-len(W)+rng.randrange(len(W))+1]
            a=b


def large():
    for n in (30,300,3000,30000):
        t = perf_counter()
        a = fs([1,2,3],n)
        b,c = fs(a,1), fs(a,2)
        d = fs(b,1)
        assert a==raw([1,2,3],n) and b==raw(a,1) and c==raw(a,2) and d==raw(b,1)
        assert len(b)==2*n+1 and b==[1]+[2]*n+[1]+[2]*(n-1)
        assert len(c)==3*n+1 and c==b+[1]+[2]*(n-1)
        assert len(d)==4*n-2 and d==b[:-1]+[1]+[2]*(2*n-3)
        print('S3[%d][1][1], %d digits, %.3fs' % (n,len(d),perf_counter()-t))
        if perf_counter()-start>40: raise TimeoutError('stream test time limit')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    small()
    print(dict(stats))
    large()

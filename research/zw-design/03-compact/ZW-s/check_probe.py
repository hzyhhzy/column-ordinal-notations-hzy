"""Cross-check the optional lazy implementation and mixed-index formula.
No materialized run uses a large index. Run this file without -O.
"""
from random import Random
from time import perf_counter
from collections import Counter

from zws import fs
from probe import Move, Word, image, preimage

rng = Random(875037)
stats = Counter()
start = perf_counter()


def clear():
    Move.forward.cache_clear()
    Move.backward.cache_clear()
    if perf_counter() - start > 35:
        raise TimeoutError('probe check time limit')


def picks(n, count):
    if n <= count: return range(n)
    return sorted({0,n-1,*(rng.randrange(n) for _ in range(count-2))})


def cross_check(b, word):
    assert len(b) == word.width
    stats['words'] += 1
    for p in picks(len(b), 4):
        h, W = b[p]
        height, Q = word.at(p)
        assert (height,Q.size) == (h,len(W))
        assert word.at(p-len(b))[0] == h
        for x in picks(len(W), 5):
            stats['lines'] += 1
            (g,V),i,f = W[x]
            r,B,k,path = Q.wire(x)
            assert (r,B.size,k) == (g,len(V),i)
            assert Q.mark(x) == (len(f)==x,i)
            assert (Q.lookup(x)[2] is not None) == bool(f and f[i]==i==len(V[i][2]) and V[i][1]<g)
            if path: stats['transported'] += 1
            for y in picks(len(f),4):
                assert image(path,y)==f[y] and preimage(path,len(f),f[y])==y
            for z in picks(len(W),3):
                assert preimage(path,len(f),z)==(f.index(z) if z in f else None)
    if b:
        assert word.at(-1)[0] == b[-1][0]


def test_explicit():
    for _ in range(350):
        height = rng.randrange(1,9)
        a = fs(None,height)
        word = Word(height)
        for depth in range(14):
            if not a or len(a)>50: break
            n = rng.choice((0,1,1,2,3,4) if a[-1][0]>2 else (0,1,1,1,2))
            a = fs(a,n)
            word.step(n)
            cross_check(a,word)
        clear()


def trace(h,path,n):
    w = Word(h)
    out = []
    for a,c in path:
        if w.width:
            g,Q = w.at(-1)
            last = g, Q.lookup(Q.size-1)[2] is not None if g==2 and Q.size else None
        else:
            last = 0,None
        w.step(a*n+c)
        out.append((last,w.width))
    clear()
    return out


def test_mixed():
    for j in range(190):
        h,b = rng.randrange(3,10), rng.randrange(5,15)
        path = []
        for i in range(b):
            a = rng.choice([0,0,0,1,1,2,3])
            c = rng.choice([0,0,1,1,2,3,4]) if a==0 else rng.randrange(-4,5)
            path.append((a,c))
        if j==0:
            h = 6
            path = [(1,0)]*6
        b = len(path)
        n0 = (1<<(b+5))*(h+1)*(4+b*b+3)
        big = 10**100+j
        samples = [n0,n0+1,n0+2,n0+3,big]
        traces = [trace(h,path,v) for v in samples]
        for step,rows in enumerate(zip(*traces)):
            assert len(set(a for a,_ in rows))==1, (path,rows)
            x,y,z,*rest = [n for _,n in rows]
            dd = z-2*y+x
            assert dd>=0
            for arg,actual in zip(samples[3:],rest):
                t = arg-n0
                expected = x+t*(y-x)+t*(t-1)//2*dd
                assert actual==expected,(path,step,actual,expected)
            stats['quadratic'] += dd>0
            stats['mixed_steps'] += 1
        if j==0:
            assert traces[-1][-1][1]==12*big**2-7*big
    stats['mixed_paths'] = j+1


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    test_explicit()
    test_mixed()
    print(dict(stats))
    print('Checked in %.3fs' % (perf_counter()-start))

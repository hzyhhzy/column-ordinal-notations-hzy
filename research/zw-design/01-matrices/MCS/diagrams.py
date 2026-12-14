"""Realize any increasing strictly right-moving partial map on m points.
The constructive proof for all m is in diagrams.zh-CN.md. Tests are bounded.
"""
from fractions import Fraction
from itertools import combinations
import time
from mcs import seed, fs


def coordinates(m, pairs):
    """Conjugate the specified pairs to a translation on a sparse grid."""
    if not pairs:
        return tuple(range(m))
    d = m + 1

    def inverse(y):
        x0, y0 = pairs[0]
        if y <= y0:
            return y - y0 + x0
        for x1, y1 in pairs[1:]:
            if y <= y1:
                return x0 + (y - y0) * Fraction(x1 - x0, y1 - y0)
            x0, y0 = x1, y1
        return y - y0 + x0

    root = list(range(m))
    for x,y in pairs:
        root[y] = root[x]
    keys = []
    for z in range(m):
        r = Fraction(z)
        for k in range(m):
            if inverse(r) < 0:
                keys.append((k,(r,root[z])))
                break
            r = inverse(r)
    residues = sorted({r for k,r in keys})
    return tuple(k*d + residues.index(r) for k,r in keys)


def chart(m):
    """Start just after the finite first-letter truncations, without enumerating them."""
    c, d = 2*m, m+1
    j = c+d
    a = fs(seed(1),j)
    assert all(a[t][0]==(t-1, ((t-1,t),)) for t in range(1,j+1))
    a = a[:-1] + (((c, ((c,j),)),),)
    for t in range(1,c+1):
        a = fs(a,1)
        p = c+t*(d-1)
        assert len(a)-1 == p+d
        assert a[-1][-1] == (c-t,tuple((z,z+d) for z in range(c,p+1)))
    return a


def test():
    end = time.monotonic() + 8
    total = 0
    for m in range(1,9):
        c, d = 2*m, m+1
        a = chart(m)
        j = len(a)-1
        p = j-d
        child = fs(a,3)
        tables = [dict(child[j-1+b*d][-1][1]) for b in range(4)]
        for b,table in enumerate(tables):
            assert table == {x+b*d:x+(b+1)*d for x in range(c,p)}
        for n in range(m):
            for xs in combinations(range(m),n):
                for ys in combinations(range(m),n):
                    assert time.monotonic() < end
                    pairs = list(zip(xs,ys))
                    if any(x>=y for x,y in pairs):
                        continue
                    addr = [c+x for x in coordinates(m,pairs)]
                    assert sorted(set(addr))==addr and addr[-1]<p
                    for b,t in enumerate(tables):
                        lookup = {value+b*d:y for y,value in enumerate(addr)}
                        induced = [(x,lookup[t[v+b*d]]) for x,v in enumerate(addr)
                                   if t[v+b*d] in lookup]
                        assert induced==pairs
                    total += 1
    print("all strictly right-moving increasing partial maps on 1..8 points:",total)


if __name__=="__main__":
    test()

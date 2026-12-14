"""Exhaust the small nonzero domains used in regularity.md. Python 3.9+."""
from collections import Counter
from fold_bm import parts, rise, tag, counts
from verify import words

def cut(s, h, i):
    for g in parts(h,i):
        s = rise(s,g)
    return s

def tight(A,external=True):
    """Each stored boundary loses an ancestor. A top source can only stand alone."""
    j = len(A)-1
    C = A[j]
    assert len(C) <= j
    previous = j+1
    for p,r in C:
        u, depth = j, 0
        while True:
            for v,q in A[u]:
                if q >= r:
                    u, depth = v, depth+1
                    break
            else:
                break
        assert 1 <= depth < previous
        previous = depth
        assert len(r) <= j
        if external and len(C)>1:
            for a,G in r:
                # Compare with x_(a,j) without building that tower unnecessarily.
                b = j
                while b>1 and len(G)==2 and not G[0] and len(G[1])==1:
                    v,t = G[1][0]
                    if v or len(t)!=1 or t[0][0]!=a: break
                    G=t[0][1]
                    b-=1
                assert b!=1 or G!=(((),) if not a else ())

def changes(A,external=True):
    C = A[-1]
    if not C:
        return
    b, r = C[-1]
    h = r[-1]
    if not b or h == tag(0):
        return
    s = C[-2][1] if len(C)>1 else ()
    t = cut(s,h,1)
    active = [y for p,y in A[b] if t < y < r]
    if not active:
        return
    i = 1
    while t < active[-1]:
        i += 1
        u = cut(s,h,i)
        assert t < u < r
        lost = sum(t<y<=u for y in active)
        if lost:
            assert not external or i <= b
            yield i, lost
        t = u

def audit(w,s):
    visits = 0
    histogram = Counter()
    late, abrupt = (0,None), (0,None)
    for A in words(w,s):
        tight(A)
        visits += 1
        for i,k in changes(A):
            histogram[i,k] += 1
            if i > late[0]:
                late = i, counts(A)
            if k > abrupt[0]:
                abrupt = k, counts(A)
    print(f'width <= {w}, second <= {s}: {visits} nonzero terms')
    print('  (index, lost) -> occurrences', dict(sorted(histogram.items())))
    print('  latest',late,'most at once',abrupt, flush=True)
    return visits,late[0],abrupt[0]

if __name__ == '__main__':
    for w,s,total,last,most in [(5,3,5484,3,1),(6,3,630421,4,2),
             (5,4,68358,3,2),(5,5,354121,3,2),(4,8,24998,2,1)]:
        result = audit(w,s)
        assert result == (total,last,most)

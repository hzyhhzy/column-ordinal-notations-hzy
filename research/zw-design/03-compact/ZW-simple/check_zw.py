"""Bounded reproducible checks. No proof search or long descent."""
from collections import Counter
from itertools import count
from random import Random
from time import perf_counter

from zw import fs, key
from digits import read, fs as expand

rng = Random(823718)
stats = Counter()
fresh = count()
clock0 = perf_counter()


def cap():
    if perf_counter() - clock0 > 110:
        raise TimeoutError("Verification time cap hit.")


def snapshot(a):
    """Replace links by the first earlier index of their actual target."""
    out, at = [], {}
    for p, col in enumerate(a):
        h, W = col
        assert 1 <= h <= p+1 and len(W) <= p
        lines = []
        for j, (t, r, f) in enumerate(W):
            assert len(f) == len(t[1]) <= j and len(set(f)) == len(f)
            assert -len(f) <= r <= t[0]
            assert len(f) or not r
            for k, z in enumerate(f):
                assert 0 <= z < len(W) and t[1][k][0] is W[z][0]
                assert min(0,t[1][k][1]) == min(0,W[z][1])
                if len(t[1][k][2]) == k and len(W[z][2]) == z:
                    assert k == z
                    for l,(_, q, _) in enumerate(t[1][:k]):
                        if min(0,q) >= min(0, t[1][k][1]):
                            assert f[l] == l
            lines.append((at[id(t)], r, tuple(f)))
        at.setdefault(id(col), p)
        out.append((h, tuple(lines)))
    return tuple(out)


def ref(a, n):
    """Explicit marked slots and separate line lists. The argument is not mutated."""
    if a is None:
        return [(h, (), ()) for h in range(1, n+1)]
    b = a[:-1]
    if not a or not n or a[-1][0] == 1:
        return b
    h, S, W = a[-1]
    if h >= 3:
        initial = len(W)
        for j in range(n):
            record = (h-1,S,W)
            b.append(record)
            if j < initial:
                name, r = j+1, -(j+1)
            else:
                name, r = 0, min(h-1,j)
            W = W + ((record,r,tuple(range(len(S)))),)
            S = S + ((next(fresh), name, True),)
        return b
    output = [(1,(),())]
    for (g, T, V), r, f in W:
        match = {}
        if r >= 0:
            strength = r
            match = dict(enumerate(f))
            stats['call' if r else 'idle'] += 1
        else:
            p = abs(r)-1
            u, k, pos = T[p]
            v, l, live = S[f[p]]
            assert u == v and k == l
            strength = 0
            if pos and live and 0 < k <= g:
                stats['open'] += 1
                stats['highest'] = max(stats['highest'],k)
                assert p == f[p] and T[:p] == S[:p]
                strength = g
                for j in range(p):
                    match[j] = j
                for j, (_, lev, _) in enumerate(T):
                    if lev < k:
                        if j in match:
                            assert match[j] == f[j]
                        match[j] = f[j]
                        if j > p and j != f[j]:
                            stats['moved_low'] += 1
            else:
                stats['closed'] += 1
        if strength == 0:
            output.append((g,T,V))
            continue
        assert len(set(match.values())) == len(match)
        inverse = {x:j for j,x in match.items()}
        transfer = [inverse.get(j,len(T)+j) for j in range(len(S))]
        assert len(set(transfer)) == len(S)
        for j,x in match.items():
            assert T[j][:2] == S[x][:2]
        slots = T + tuple((u,k,False) for u,k,_ in S)
        lines = list(V)
        for c, q, m in W:
            capq = q if q < strength else strength-1
            lines.append((c,capq,tuple(transfer[z] for z in m)))
        output.append((g,slots,tuple(lines)))
    return b + output*n


def ref_snapshot(a):
    out, at = [], {}
    for p, c in enumerate(a):
        h, S, W = c
        assert len(S) == len(W)
        for j, ((_,k,mark), (t,q,m)) in enumerate(zip(S,W)):
            assert (k,mark) == (max(0,-q), j == len(m))
        out.append((h, tuple((at[id(t)],q,m) for t,q,m in W)))
        at.setdefault(id(c),p)
    return tuple(out)

def step(a, old, n, repack=True):
    cap()
    b, spec = fs(a,n), ref(old,n)
    label = key(b)[1]
    assert len(b) <= 180
    if a is not None and a:
        w = len(a)
        assert key(b) < key(a)
        length = 0 if a[-1][0] == 1 else len(a[-1][1])+1 if a[-1][0] == 2 else 1
        assert len(b) == w-1+n*length
        assert label[:w-1] == key(a)[1][:-1]
        if n and length:
            assert label[w-1] == a[-1][0]-1
    assert expand(key(a)[1] if a is not None else None,n) == label
    assert label == key(fs(a,n+1))[1][:len(b)]
    data = snapshot(b)
    assert data == ref_snapshot(spec)
    if repack:
        assert data == snapshot(read(label)), label
        stats['decoded'] += 1
    stats['tested'] += 1
    stats['width'] = max(stats['width'],len(b))
    return b, spec


def cases():
    for path in [(), (0,), (1,0), (2,2,0), (6,2,2,3,1,1,1,1),
                 (8,3,3,5,1,1,1,1,1,1), (7,3,3,1,8,1,1,2,1)]:
        a = old = None
        for n in path:
            a,old = step(a,old,n)
    assert expand([1,2],3) == [1,1,1,1]
    assert expand([1,2,3],3) == [1,2,2,2,2]
    for d in [[2],[1,0],[1,-2],[1,3],[1,1,2],[1,2,2,3],[1,True],[1,1.5]]:
        try: read(d)
        except ValueError: continue
        raise AssertionError(d)


def bounded_paths():
    for trial in range(1800):
        a,old = step(None,None,rng.randrange(3,12))
        for i in range(18):
            if not a or len(a) > 54: break
            h, W = a[-1]
            if h == 1:
                n = 0
            elif h > 2:
                n = rng.choice((0,1,1,2,2,3,4,5,6,8))
            else:
                n = rng.choice((0,1,1,1,2))
            a,old = step(a,old,n, i%5 == 0 or len(a) < 13)
            if n and h == 2 and W and rng.random() < 0.54:
                # Take the prefix ending at one selected return.
                j = len(a) - len(W) + rng.randrange(len(W))
                a,old = a[:j+1],old[:j+1]


def regularity():
    for trial in range(380):
        a = fs(None, rng.randrange(2,9))
        for _ in range(rng.randrange(6)):
            if len(a) > 14 or not a: break
            a = fs(a,rng.randrange(1,5) if a[-1][0] > 2 else 1)
        if not a or len(a)>20: continue
        path = [rng.randrange(5) for _ in range(rng.randrange(1,7))]
        N = max(len(a),max(path)) + len(path) + 2
        widths = []
        for n in range(N,N+5):
            cap()
            b = fs(a,n)
            for m in path:
                if len(b) > 800 or b and len(b[-1][1])>65: break
                b = fs(b,m)
            else:
                widths.append(len(b))
        if len(widths)==5:
            assert len(set(v-u for u,v in zip(widths,widths[1:]))) == 1
            stats['affine_paths'] += 1


if __name__ == "__main__":
    if not __debug__: raise RuntimeError("Run without -O.")
    cases()
    bounded_paths()
    regularity()
    print(dict(stats))
    print("Results verified in %.3fs" % (perf_counter()-clock0))

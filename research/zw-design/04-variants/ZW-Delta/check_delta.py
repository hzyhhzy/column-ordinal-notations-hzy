"""Exhaustive finite checks. Python 3.10+, single process, no third-party packages.
python -B -S check_delta.py 13
python -B -S check_delta.py 13 path/to/regular  # use original zwr.py as oracle
"""
import sys, time, random, json, hashlib
from collections import Counter
clean = '--one' in sys.argv if __name__=='__main__' else False
zero = clean or ('--zero' in sys.argv if __name__=='__main__' else False)
if clean:
    sys.argv.remove('--one')
    from zw_delta1 import fs,key
elif zero:
    sys.argv.remove('--zero')
    from zw_delta0 import fs,key
else:
    from zw_delta import fs,key

def ordinary(a, n):
    # ZW-r without any physical column indices. Sources are entire immutable
    # subtrees. This implementation uses functional rather than indexed rows.
    *b, (h, w) = a
    if h == 1 or not n: return b
    if h > 2:
        old = [i for i, (_, _, f) in enumerate(w) if len(f) == i]
        same_cut=zero and h>3 and not w
        for j in range(n):
            i = -1 if not j else old[j-1] if j <= len(old) else len(w)-1
            if j and same_cut:i=0
            b.append((h-1, w))
            w = w+[(b[-1], i, range(len(w)))]
        return b
    out = [(1, [])]
    for (g, v), i, f in w:
        if i >= 0 and f[i] == i:
            move = [len(v)+k for k in range(len(w))]
            for l in range(i): move[l] = l
            for l, t in enumerate(f):
                if v[l][0][0] < v[i][0][0]: move[t] = l
            v = v+[(t, k, [move[x] for x in m]) for t, k, m in w]
        out.append((g, v))
    return b+out*n

def via(*path):
    a = None
    for n in path: a = fs(a, n)
    return a

def project(a):
    out = []
    for h, w, p in a:
        out.append((max(2, h-1) if h>1 else 1, [(out[t], k, list(f)) for t, k, f in w]))
    return out

def same(x, y, seen):
    if (id(x), id(y)) in seen: return
    seen.add((id(x), id(y)))
    assert x[0] == y[0] and len(x[1]) == len(y[1])
    for (s, i, f), (t, j, g) in zip(x[1], y[1]):
        assert i == j and tuple(f) == tuple(g)
        same(s, t, seen)

def read(digits):
    # At a fixed prefix: take its first possible next column, then lower it
    # one unit at a time, keeping the same prefix. No backtracking.
    top = len(digits)
    seq = fs(None, top)
    for k, c in enumerate(digits):
        while True:
            if k >= len(seq): raise ValueError("invalid prefix")
            v = key(seq[:k+1])[1][-1]
            if c == v: break
            if not 1 <= c < v: raise ValueError("invalid digit")
            seq = fs(seq[:k+1], top-k)
    return seq[:top]

def check(a, n, full=True):
    h, w, p = a[-1]
    c = key(a)[1]
    b = fs(a, n)
    x = len(a)-1
    size = 0 if h == 1 else 1 if h > 2 else 1+len(w)
    assert len(b) == x+n*size and b[:x] == fs(a, 0) == a[:-1]
    assert b[:x+(n-1)*size] == fs(a, n-1)
    assert key(b) < key(a)
    if size:
        assert key(b)[1][x] == c[-1]-1
    if full:
        assert read(c) == a
        assert read(key(b)[1]) == b
    assert -1 <= p < x and (p < 0 or a[p][0] >= 2)
    assert len(w) <= x
    if h>3 and w:
        num=sum(len(f)==j for j,(_,_,f) in enumerate(w))
        assert 1<=num<=len(w)<=len(a)-h-1 and num+3<=len(a)-2
        a1=fs(a,num+3)
        assert a1[-2][1][-1][1]<len(w)
        assert a1[-1][1][-1][1]==len(w)+num
        stats['latest_fallback']=max(stats['latest_fallback'],num+3)
    for r, (t, i, f) in enumerate(w):
        assert 0 <= t < x and a[t][0] >= 3
        assert len(f) == len(a[t][1]) <= r and len(set(f)) == len(f)
        assert -1 <= i < len(f) and (i<0 or len(a[t][1][i][2]) == i)
        for j, k in enumerate(f):
            assert 0 <= k < r and w[k][0] == a[t][1][j][0]
    z = project(a)[-1]
    out = project(b)[x:]
    ref = oracle([z], n) if h != 3 else [z]*n
    if clean and h==3 and n and not any(i>=0 and f[i]==i for t,i,f in w):
        ref=[z]+[(2,[])]*(n-1)
    seen = set()
    if h != 2:
        assert len(ref) == len(out)
        for u, v in zip(out, ref): same(u, v, seen)
        if h==3:
            assert key(b)[1][x:] == list(range(c[-1]-1, c[-1]-1+n))
        if h>3:
            assert key(b)[1][x:] == [c[-1]-1]*n
    else:
        assert len(ref) == len(out)
        digits = key(b)[1]
        for j in range(n):
            off = j*size
            assert b[x+off] == (a[p] if p >= 0 else (1, (), -1))
            for l, (t, i, f) in enumerate(w, 1):
                k = off+l
                live = i >= 0 and f[i] == i
                same(out[k], ref[k], seen)
                if live:
                    assert b[x+k][2] == (x+k-size if j else p)
                    assert digits[x+k] == digits[x+l]+j*(a[t][0]-1)
                else: assert b[x+k] == a[t]
    stats['words'] += 1
    stats['growth' if h>3 else 'base' if h==3 else 'return' if h==2 else 'successor'] += 1
    stats['active_rows'] += sum(i>=0 and f[i]==i for t,i,f in w) if h==2 else 0
    stats['anchored'] += p>=0

def exhaustive(cap, full):
    a = fs(None, cap)
    total = 0
    digest = hashlib.sha256()
    while a:
        check(a, 3, full)
        total += 1
        digest.update((json.dumps(key(a)[1],separators=(',',':'))+'\n').encode())
        nxt = fs(a, cap-len(a)+1)[:cap]
        assert key(nxt) < key(a)
        a = nxt
        if not total % 1000: assert time.monotonic() < deadline
    print('exhaustive', cap, total, digest.hexdigest(), dict(stats), flush=True)

def sample(rounds):
    rng = random.Random(431042)
    for _ in range(rounds):
        a = fs(None, rng.randrange(3, 11))
        for _ in range(rng.randint(3, 18)):
            if len(a)>80 or not a: break
            check(a, rng.choice((2, 3, 4)), False)
            n = rng.choice([0,1,1,2,3,4,6,8])
            a = fs(a,n)
            if a and n and rng.random()<0.3: a = a[:rng.randint(max(1,len(a)-8),len(a))]
        assert time.monotonic() < deadline
    print('after sampled paths', dict(stats), flush=True)

def examples():
    a = via(4,3,1)
    assert key(a)[1] == [1,2,3,3,3,2]
    for n in range(100):
        assert key(fs(a,n))[1] == [1,2,3,3,3]+[t for j in range(n) for t in (1,3,3+2*j)]
    for n in range(3,21):
        for k in range(1,21):
            b = via(4,n,k)
            assert key(b)[1] == [1,2]+[3]*n+list(range(2,k+2))
            assert key(fs(b,3))[1][len(b)-1:] == [t for j in range(3) for t in [k,3]+[k+2+2*j]*(n-2)]
    print('examples ok')

if __name__ == '__main__':
    oracle = ordinary
    if len(sys.argv)>2:
        assert not zero, 'the unmodified oracle is for ZW-Delta only'
        sys.path.insert(0,sys.argv[2])
        from zwr import fs as oracle
    deadline = time.monotonic()+120
    cap = int(sys.argv[1]) if len(sys.argv)>1 else 12
    stats = Counter()
    examples()
    exhaustive(cap, cap<=12)
    sample(1600)

"""Independent, deterministic, bounded checks for WBM. No long descent."""
from itertools import product
from random import Random
from time import monotonic
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "notations" / "WBM"))
import wbm as W

LIMIT = 120
MAX = 25
STATS = Counter()


def spine(A, i):
    r = []
    for j in range(i, 0, -1):
        if j == i:
            r.insert(0, j)
            i = A[i].b
    assert i == 0
    return r


def rel(A, i):
    x = A[i]
    if x.b < x.a:
        return set(x.m)
    return {(k, j, j) for k in range(1, x.d+1) for j in spine(A, i)[:-1]}


def forward(A):
    """Transport finite simultaneous tokens FORWARDS, no reverse search."""
    raw, arrived, known = [set()], [set()], [set()]
    for i, c in enumerate(A[1:], 1):
        V = spine(A, i)
        edges = raw[c.b] | {(c.a, tuple(sorted(rel(A, i))))}
        raw.append(edges)
        bag = arrived[c.b].copy()
        images = {(0, 0): [0]}
        for k, s, t in rel(A, i):
            images.setdefault((k, s), []).append(t)
        for o, p, k, u, f, g in known[c.a]:
            for e in images.get((k, f), []):
                for v in images.get((k-1, g), []):
                    bag.add((o, p, k, u, e, v))
        arrived.append(bag)
        now = bag.copy()
        for p in V:
            if A[p].b == A[p].a:
                for k in range(1, c.d+1):
                    for u in [0] if k == 1 else V:
                        now.add((i, p, k, u, p, u))
        known.append(now)
    result = {(i, frozenset(m), 0) for i, m in raw[-1]}
    if len(A)>1:
        for o, p, k, u, f, v in arrived[-1]:
            if p == f:
                if u and u != v:
                    STATS['different_arguments'] += 1
                if u > p:
                    STATS['later_arguments'] += 1
                m = rel(A, p)
                if k>1:
                    m.add((k-1, u, v))
                result.add((o, frozenset(m), p))
    return result


def paths(A):
    """Literal path enumeration for tiny inputs only."""
    x = len(A)-1
    result = set()
    count = 0
    def rec(i, suffix):
        nonlocal count
        count += 1
        assert count <= 5000
        for p in spine(A, i):
            t, m = A[p].a, rel(A, p)
            if i == x:
                result.add((t, frozenset(m), 0))
            trav = {(k, l, r) for k, l, f in m for level, g, r in suffix
                    if k==level and f==g}
            for k, e, f in trav:
                if e != f or A[e].a != A[e].b:
                    continue
                old = frozenset(rel(A, e))
                if k == 1:
                    result.add((t, old, e))
                else:
                    for h, u, v in trav:
                        if h == k-1:
                            result.add((t, old | {(h, u, v)}, e))
            if trav:
                rec(t, trav)
    rec(x, {(k, p, p) for p in spine(A, x) for k in range(1, A[x].d+1)})
    return result


def turns(A):
    x = len(A)-1
    if x <= 0 or A[x].q < 2 or A[x].d < 2:
        return []
    all_ = forward(A)
    assert all_ == set(W.links(A))
    STATS['forward'] += 1
    if len(A) < 10:
        assert paths(A) == all_
        STATS['paths'] += 1
    sources = {A[i].a for i in spine(A, x)}
    pairs = []
    for t, m, p in all_:
        if A[t].q < A[x].q:
            continue
        if p and any(r==t and (m<R or (m==R and b<p)) for r,R,b in all_):
            continue
        if t not in sources:
            STATS['derived_only'] += 1
        if p:
            carry = {p}
        else:
            needed = {(k,j) for j in spine(A,x) for k in range(1,A[x].d+1)}
            needed.difference_update((k,j) for k,i,j in m)
            carry = {v for k,v in needed} or {x}
        pairs.extend((t, tuple(sorted(m)), z) for z in carry)
    return [(t, tuple((k, v, u) for k, u, v in m), z) for t,m,z in sorted(pairs)]


def reference(A, n, rev):
    """Make copies by a dictionary of old-to-new addresses."""
    if n == 0 or not A or A[-1].d==0:
        return A[:-1]
    x = len(A)-1
    last = A[x]
    d, p, cut = last.d, last.p[-1], len(last.p)-1
    parents = [c.p if c.d==d else () for c in A]
    built = list(A[:-1])
    before = dict(enumerate(range(x)))
    base = 0
    for block in range(n):
        current = {i: i for i in range(p)}
        for i in range(p, x):
            current[i] = y = len(built)
            if i==p:
                row = tuple(before[z] for z in last.p[:-1])+parents[p][cut:]
            else:
                row = tuple(current[z] for z in parents[i])
            if row:
                q = min(len(row), max(0,last.q-1))
                if y==x:
                    c = W.Column(d, row, q, last.b, last.a, last.m)
                else:
                    c = W.Column(d, row, q, base, base)
                base = y
            elif d==1:
                c = W.EMPTY
            else:
                old = before[i] if block else 0
                c = W.Column(d-1, tuple(old for _ in range(block+1)), block+1, old, old)
            built.append(c)
        for t, M, z in rev:
            R = set(M) | {(h, z, len(built)) for h in range(1,d+1)}
            built.append(W.Column(d, A[t].p, A[t].q, t, x, tuple(sorted(R))))
        before = current
    return tuple(built)


def typed(A):
    if not A:
        return
    assert A[0] == W.EMPTY
    for i, c in enumerate(A):
        assert (c.d==0)==(not c.p)
        if not c.d:
            assert c==W.EMPTY
            continue
        assert 0 <= c.q <= len(c.p)
        assert 0 <= c.b <= c.a < i
        assert not c.b or A[c.b].d == c.d
        assert not c.a or A[c.a].d == c.d
        assert not c.m or c.a != c.b
        assert tuple(sorted(set(c.m))) == c.m
        V = set(spine(A, i))
        U = set(spine(A, c.a))
        for k, s, t in c.m:
            assert 1<=k<=c.d and s in U and t in V
        for r, p in enumerate(c.p):
            assert 0 <= p < i
            if r:
                y=i
                while y>p and A[y].d==c.d and len(A[y].p)>=r:
                    y=A[y].p[r-1]
                assert y==p, (i,r,p,y,A)


def minus(A):
    """One local reduction using the definition, without the right siblings."""
    x = A[-1]
    if x.d==0:
        return A[:-1]
    b = A[x.p[-1]]
    tail = b.p[len(x.p)-1:] if b.d==x.d else ()
    row = x.p[:-1]+tail
    if row:
        new = W.Column(x.d, row, max(0,x.q-1), x.b, x.a, x.m)
    elif x.d>1:
        new = W.Column(x.d-1, (0,), 1, 0, 0)
    else:
        new = W.EMPTY
    return A[:-1]+(new,)


def test(A, saved):
    typed(A)
    digits = W.counts(A)
    assert saved.setdefault(digits,A)==A
    assert W.from_counts(digits)==A, (digits,A,W.from_counts(digits))
    STATS['words'] += 1
    if A:
        q = min(digits[-1], 20)
        a = A
        for j in range(q):
            assert W.reduce_at_tip(A, digits[-1]-j)==a[-1]
            a = minus(a)
        assert q<digits[-1] or a==A[:-1]
    rev = turns(A)
    if A:
        assert rev==list(W.returns(A))
    L = len(A)-1-A[-1].p[-1]+len(rev) if A and A[-1].d else 0
    STATS['max_block']=max(L,STATS['max_block'])
    if rev:
        STATS['active'] += 1
    if L>3200:
        raise RuntimeError("test width")
    prev = ()
    for n in (0,1,2,5):
        a=W.expand(A,n)
        assert a==reference(A,n,rev)
        assert a[:len(prev)]==prev
        assert len(a)==max(0,len(A)-1)+n*L
        if A:
            assert W.counts(a)<digits
            if n and L:
                assert a[:len(A)]==minus(A)
                assert W.counts(a)[len(A)-1]==digits[-1]-1
        if n==2 and len(a)<160:
            typed(a)
        STATS['expansions']+=1
        prev=a
    if L:
        c=W.counts(prev)[len(A)-1:]
        for j in range(L):
            v=c[j::L]
            assert len(set(v))==1 or all(x<y for x,y in zip(v,v[1:])),(A,v)
            diff=v
            while diff:
                assert min(diff)>-1,(A,v,diff)
                diff=[y-x for x,y in zip(diff,diff[1:])]
            STATS['patterns'] += 1


def bms_parents(cols):
    """Ordinary numeric BM4 parents by successive lower-row searches."""
    parents = []
    for i,c in enumerate(cols):
        parents.append([])
        for j,value in enumerate(c):
            t = i
            while True:
                if j and len(parents[t])<j:
                    t=-1
                    break
                t = parents[t][j-1] if j else t-1
                if t<0 or (cols[t][j] if len(cols[t])>j else 0)<value:
                    break
            if t<0:
                break
            parents[i].append(t)
    return tuple(map(tuple, parents))


def numeric(M,n):
    if not n or not M or not M[-1]:
        return M[:-1]
    P=bms_parents(M)
    row=len(M[-1])-1
    root=P[-1][row]
    answer=list(M[:-1])
    for j in range(1,n+1):
        for i in range(root,len(M)-1):
            c=list(M[i])
            for r in range(row):
                t=i
                while t>root and len(P[t])>r:
                    t=P[t][r]
                if t==root:
                    base=M[root][r] if r<len(M[root]) else 0
                    amt=M[-1][r]-base
                    while len(c)<=r:
                        c.append(0)
                    c[r]+=j*amt
            answer.append(tuple(c))
    return tuple(answer)


def flat():
    """Cross-check the ENTIRE actions, not just the first new column."""
    todo = []
    for n in range(1,9):
        A=W.expand(W.seed(3),n)
        M=tuple(tuple(range(i,0,-1)) for i in range(n+1))
        assert W.counts(A)==tuple(2**i for i in range(n+1))
        todo.append((M,A))
    seen=set()
    for _ in range(8):
        future=[]
        for M,A in todo:
            if M in seen:
                continue
            seen.add(M)
            assert bms_parents(M)==tuple(c.p for c in A)
            for n in (0,1,2,3):
                m=numeric(M,n)
                a=W.expand(A,n)
                assert tuple(c.p for c in a)==bms_parents(m),(M,n,a,m)
                if len(a)<=20 and len(seen)<1600:
                    future.append((m,a))
                STATS["BM4"]+=1
        todo=future
        if len(seen)>=1600:
            break


def corpus():
    for n in range(8):
        yield W.seed(n)
    # High-order examples with indirect returns and repeated identities.
    for w in ((1,3,5,7,5),(1,3,5,7,5,5),(1,3,5,7,5,5,5),(1,3,5,8),
              (1,3,5,9,15),(1,2,2,2),(1,2,1,2,1,2)):
        yield W.from_counts(w)
    rng=Random(234517)
    for _ in range(290):
        n=rng.randint(3,7)
        a=W.expand(W.seed(n),rng.randrange(2,8))
        for _ in range(11):
            if not a:
                break
            yield a
            j=rng.choice((0,1,1,1,2,2,3,4,5))
            if j:
                cap=rng.choice((1,1,1,2,4,6,9))
                a=W.expand(a,j,stop=min(MAX,len(a)-1+cap))
            else:
                a=a[:-1]


def main():
    start=monotonic()
    saved={}
    for a in corpus():
        if W.counts(a) not in saved:
            test(a,saved)
        else:
            assert saved[W.counts(a)]==a
        assert monotonic()-start<LIMIT
    flat()
    for s in product(range(1,7), repeat=4):
        try:
            a=W.from_counts((1,)+s)
        except ValueError:
            STATS["rejected"] += 1
        else:
            assert W.counts(a)==(1,)+s
            STATS["accepted"] += 1
    for key in ('BM4','later_arguments','different_arguments','derived_only','active','paths'):
        assert STATS[key]>0
    print(dict(STATS))

if __name__=="__main__":
    main()

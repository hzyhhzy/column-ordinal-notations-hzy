"""python -B tests/wbm-c/fixtures.py | node --single-threaded tests/wbm-c/check.cjs

All checks are finite. Only the last summand can be expanded.
"""
from hashlib import sha256
from itertools import product
from json import dumps
from random import Random
import sys
from time import monotonic
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "notations" / "WBM-C"))
import wbm_c as W

def compact(obj):
    return dumps(obj, separators=(',', ':'))

def digest(obj):
    return sha256(compact(obj).encode()).hexdigest()

def corpus():
    for i in range(9):
        yield W.seed(i)
    for seq in [(1,3,4,6,4),(1,3,4,8,15),(1,3,1,3,1,2,4),(1,2,2,2),
                (1,3,4,8,2),(1,2,1,2,1,2),(1,4,1,3,4,6,4,1,3,1,2,4)]:
        yield W.from_counts(seq)
    for k in range(2,8):
        for j in range(1,7):
            root = W.expand(W.seed(k+1),j)
            yield root
            yield root*3
            yield root*2+W.seed(k)
    rng=Random(73115073)
    for _ in range(315):
        k=rng.randrange(2,8)
        a=W.expand(W.seed(k),rng.randrange(1,8))
        for j in range(11):
            if not a or len(a)>36:
                break
            yield a
            if j==3 and len(a)<17:
                yield a+a if len(list(W.summands(a)))==1 else W.add(a,a)
            n=rng.choice((0,1,1,2,2,2,3,4,6))
            a=W.expand(a,n,stop=len(a)+rng.choice((0,0,1,2,3,6,9,11)))
    for suffix in product(range(1,7), repeat=4):
        try:
            a=W.from_counts((1,)+suffix)
        except ValueError:
            continue
        assert W.counts(a)==(1,)+suffix
        yield a

def fixture(A):
    last=A[W.last_start(A):] if A else ()
    pre=A[:len(A)-len(last)]
    dirs=list(W.returns(last)) if last else []
    Wd=W.counts(A)
    assert W.from_counts(Wd)==A
    runs=list(W.summands(A))
    values=[W.counts(s) for s in runs]
    assert values==sorted(values, reverse=True)
    total=()
    for block in runs:
        assert all(c.d and c.d==block[1].d for c in block[1:])
        assert W.from_counts(W.counts(block))==block
        for i,c in enumerate(block[1:],1):
            assert all(0<=u<i for u in c.p)
            assert 0<=c.b<=c.a<i
            top={(s,t) for k,s,t in c.m if k==c.d}
            assert all((l,s,t) in c.m for s,t in top for l in range(1,c.d+1))
        total=W.add(total,block)
    assert total==A
    answer=[]
    prev=()
    for n in (0,1,2,5):
        B=W.expand(A,n)
        assert len(B)<4096
        assert prev==B[:len(prev)] and A[:-1]==B[:len(A[:-1])]
        if not n:
            assert B==A[:-1]
        if A:
            assert W.counts(B)<Wd
            assert pre+W.expand(last,n)==B
            if n and A[-1].d:
                assert W.counts(B)[len(A)-1]==Wd[-1]-1
        if len(B)<=36 and n==1:
            assert W.from_counts(W.counts(B))==B
        answer.append((n,digest(B)))
        prev=B
    return compact((A,','.join(map(str,Wd)) or '0',answer,dirs))

if __name__=="__main__":
    seen={}
    until=monotonic()+150
    multi=0
    for A in corpus():
        assert monotonic()<until
        w=W.counts(A)
        if w in seen:
            assert seen[w]==A
            continue
        print(fixture(A))
        seen[w]=A
        if len(list(W.summands(A)))>1:
            multi+=1
    print(f"Checked {len(seen)} words including {multi} sums", file=sys.stderr)

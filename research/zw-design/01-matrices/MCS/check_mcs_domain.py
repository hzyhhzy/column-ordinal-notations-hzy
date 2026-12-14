"""Single-worker cross-check against mcs.py. Run with python -B."""
from collections import Counter
from random import Random
from time import monotonic
import mcs as raw
from mcs_domain import Plan, support, fs

started = monotonic()
stats = Counter()
rng = Random(72922)


def guard():
    if monotonic()-started > 14:
        raise TimeoutError("14 second budget")


def check(a):
    guard()
    stats["states"] += 1
    for w in a:
        for h,g in w:
            p = g[-1][0]
            sources = set(dict(g))
            assert all(v >= p or v in sources for _,v in g)
            stats["letters"] += 1
    if not a or not a[-1]:
        assert fs(a,2)==raw.fs(a,2)
        return
    t = Plan(a)
    if len(t.live)<len(a):
        stats["with_holes"]+=1
    if t.stem!=t.first_stem:
        stats["stem_loss"]+=1
    if t.body!=a[t.p+1:-1]:
        stats["body_loss"]+=1
    if any(g[-1][0]<t.c and not support((h,g))<=t.live for h,g in a[t.p]):
        stats["donor_loss"]+=1
    # Compare every block in a bounded materialized output.
    n=min(8,120//t.d)
    y=raw.fs(a,n)
    assert y==fs(a,n)
    stats["blocks"]+=n
    prev=None
    for b in range(1,n+1):
        col=t.block(b)[0]
        if b>2:
            assert len(col.tail)<=prev
        prev=len(col.tail)
        assert tuple(w.materialize() for w in t.block(b))==y[t.j+(b-1)*t.d:t.j+b*t.d]
    # Independent phase check for all live input addresses.
    phase=t.image(t.steps)
    B=t.stable_from
    for b in [B,B+1,10**100]:
        im=t.image(b)
        assert all(im[z]==(z if z<t.c else phase[z]+(b-t.steps)*t.d)
                   for z in t.live)
        assert list(im[z] for z in sorted(im))==sorted(set(im.values()))
    late=t.block(10**100)
    assert len(late[0].tail)==len(t.block(B)[0].tail)==len(t.block(B+1)[0].tail)
    stats["late"]+=1
    if t.h and (stats["states"]%7==1 or len(t.live)<len(a)):
        for b in (1,2,4):
            step=t.image(b-1)
            expected=t.image(b)
            for col in t.block(b):
                graph=col.added[0][1]
                c,p,j=graph[0][0],*graph[-1]
                g=dict(graph)
                for z,w in step.items():
                    assert (w if w<c else w+j-p if w>=p else g[w])==expected[z]
                assert {y for y in step.values() if c<=y<p}==set(g)-{p}
                if b>=2:
                    for letter in col.inherited+col.added+col.tail:
                        assert all(z<c or z>=p or z in g for z in support(letter))
                stats["new_controls"]+=1


for d in range(2,8):
    for n in range(2,8):
        a=raw.seed(d)
        path=[2,1]+([1]+[0]*(d-1))*(d-2)+[n]+[0]*(d-1)+[1]+[0]*(d-2)
        for k in path:
            a=raw.fs(a,k)
        check(a)

for trial in range(460):
    a=raw.seed(1+trial%5)
    for depth in range(22):
        if len(a)>42 or sum(map(len,a))>115 or not a:
            break
        # Truncation here uses the same-width suffix elimination lemma.
        if depth and a[-1] and rng.random()<0.23:
            a=a[:-1]+(a[-1][:rng.randint(1,len(a[-1]))],)
        check(a)
        n=rng.choice([0,0,1,1,1,2,2,3] if depth else [1,2,3,4])
        a=raw.fs(a,n)
print(dict(stats))
print("seconds",round(monotonic()-started,2))

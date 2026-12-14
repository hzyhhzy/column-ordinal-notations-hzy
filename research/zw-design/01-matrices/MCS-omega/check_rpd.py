"""One process. Bound time, local steps, sizes and number of paths."""
from time import monotonic
from collections import Counter
from random import Random

from rpd_embedding import RPD, start, check, step, embed, skyline
from mcs_omega import expand, key

clock=monotonic()
rng=Random(22584605)
stats=Counter()
samples=set()


def budget():
    if monotonic()-clock>23:
        raise TimeoutError("23 second check budget")


def small(g,a,d):
    return (len(a)<=116 and sum(len(f) for w in a for _,f in w)<=950
            and sum(len(w) for w in g.columns)<=400)


def test(g,a,d):
    budget()
    check(g,a,d)
    stats["states"]+=1
    if len(g.columns)<=9 and d<=5:
        samples.add(g)
    for col in g.columns:
        hs=set(col)
        assert all((k,p,p) in hs for K,p,q in col for k in range(K))
    if g.columns[-1]:
        K,p,q=max(g.columns[-1],key=lambda e:(e[0],e[2],e[1]))
        stats["equal"]+=q==p
        stats["ordinary"]+=q<p
        stats["multi"]+=len(tuple(skyline(g.columns[-1],K)))>1
        stats["middle"]+=0<K<d-1
        stats["donor"]+=any(k==K and r>=q for k,c,r in g.columns[p])
    trace=[]
    replay=22 if len(a)<=30 and stats["literal"]<1250 else 0
    prev=()
    options=[]
    for n in (0,1,2,3):
        h=g.fs(n)
        b=step(g,a,d,n)
        stats["steps"]+=1
        check(h,b,d)
        assert key(b)<key(a) and b[:len(prev)]==prev
        prev=b
        options.append((h,b))
        if n==2 and replay:
            try:
                z=step(g,a,d,n,replay,trace)
            except TimeoutError:
                stats["literal_capped"]+=1
            else:
                w=a
                for v in trace:
                    w=expand(w,v)
                assert w==z==b
                stats["literal"]+=1
                stats["ticks"]+=len(trace)
    return options


for d in range(1,7):
    for _ in range(55):
        g,a=RPD.seed(d-1),start(d)
        for depth in range(17):
            if not g.columns or not small(g,a,d):
                break
            g,a=test(g,a,d)[rng.choice([0,1,1,2,2,3])]

last=None
for g in sorted(samples):
    budget()
    image=embed(g,limit=60)
    if last is not None: assert key(last)<key(image)
    last=image
    stats["sorted"]+=1
assert key(last)<key(expand(None,5))
print(dict(stats),round(monotonic()-clock,3))

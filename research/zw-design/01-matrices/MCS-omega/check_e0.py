"""Bounded comparison with original JS, without modifying either implementation."""
import json
import sys
from collections import Counter
from random import Random
from time import monotonic
from mcs_omega import expand,key
from e0_layers import W,T,ekey,fs,z,start,step,check,excess,embed

rng=Random(182208)
clock=monotonic()
stats=Counter()
cases={}
samples=set()


def budget():
    if monotonic()-clock>21: raise TimeoutError("21 second budget")


def test(g,a,d,path):
    budget()
    check(g,a,d)
    stats["states"]+=1
    if len(g)<=11 and d<=5: samples.add(g)
    if g[-1]:
        p,r=g[-1][-1]
        s=excess(len(g)-1,p,r)
        stats["omega" if r==W else "high" if s else "normal"]+=1
        stats["multi"]+=len(g[-1])>1
        stats["donor_high"]+=bool(g[p] and excess(p,*g[p][-1]) and r!=W and g[p][-1][1]>=r)
        stats["omit"]+=len(g[-1])>1 and g[-1][-2][1]==r-1
    options=[]
    prev=()
    for n in range(4):
        h=fs(g,n)
        b=step(g,a,d,n)
        stats["steps"]+=1
        try: check(h,b,d)
        except AssertionError:
            print("trace",path,n,g,h,file=sys.stderr)
            raise
        assert key(b)<key(a) and b[:len(prev)]==prev
        prev=b
        options.append((h,b))
        if len(g)<=24:
            cases.setdefault(g,(path,n))
        if n==2 and len(a)<=35 and stats["literal"]<1100:
            trace=[]
            try: c=step(g,a,d,n,28,trace)
            except TimeoutError: stats["capped"]+=1
            else:
                v=a
                for t in trace: v=expand(v,t)
                assert v==b==c
                stats["literal"]+=1
                stats["ticks"]+=len(trace)
    return options


for d in range(1,8):
    assert fs(T,d-1)==z(d)
    for _ in range(60):
        g,a,path=z(d),start(d),(d-1,)
        for depth in range(21):
            if not g or len(a)>140 or sum(len(f) for w in a for _,f in w)>1100: break
            opts=test(g,a,d,path)
            n=rng.choice([0,1,1,1,2,2,3])
            g,a=opts[n]
            path=path+(n,)

last=None
for g in sorted(samples,key=ekey):
    budget()
    image=embed(g,limit=100)
    if last is not None: assert key(last)<key(image)
    stats["sorted"]+=1
    last=image
assert key(last)<key(embed(T))
print(dict(stats),"source cases",len(cases),"seconds",round(monotonic()-clock,3),file=sys.stderr)
if "--js" in sys.argv:
    print(json.dumps([(path,g,[fs(g,n) for n in range(4)]) for g,(path,_) in cases.items()],
                     separators=(",",":")))

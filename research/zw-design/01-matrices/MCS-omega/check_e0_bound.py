from collections import Counter
import json
import sys
from random import Random
from time import monotonic
from e0_bound import U,fs,start,check,step,cost,embed,ekey,W
from mcs_omega import expand,key

rng=Random(35172999)
clock=monotonic()
stats=Counter()
cases={}


def guard():
    if monotonic()-clock>22:raise TimeoutError('22s budget')


def replay(a,trace):
    for n in trace:a=expand(a,n)
    return a


for d in range(2,7):
    m=d+1
    trace=[]
    init,marks=start(d,cap=100,trace=trace)
    assert replay(None,trace)==init
    samples=set()
    for trial in range(80):
        a,f,g,path=init,marks,U,()
        route=[(),(1,0,1,0),(1,0,1,1,1,1,1,0),(1,0,1,1,1,2,0,1)][trial%4]
        for depth in range(22):
            guard()
            if not g or len(a)>120 or sum(len(t) for w in a for _,t in w)>1000:break
            check(g,a,m,f)
            stats["cases"]+=1
            if len(g)<=12: samples.add(g)
            if len(g)<=23:cases.setdefault(g,path)
            opts=[]
            prev=()
            for n in range(d+2 if g[-1] and g[g[-1][-1][0]] and g[g[-1][-1][0]][-1][1]==W else 4):
                nxt=fs(g,n)
                if cost(nxt)>d:
                    stats["over_budget"]+=1
                    continue
                b,h=step(g,a,m,f,n)
                try:check(nxt,b,m,h)
                except AssertionError:
                    print(d,path,n,g,nxt,f,h,file=sys.stderr)
                    raise
                assert b[:len(prev)]==prev and key(b)<key(a)
                stats["transitions"]+=1
                prev=b
                if n and g[-1]:
                    p,r=g[-1][-1]
                    stats["omega_donor"]+=bool(g[p] and g[p][-1][1]==W)
                    stats["new_long_omega"]+=any(w and w[-1][1]==W and j-w[-1][0]>2 for j,w in enumerate(nxt))
                    stats["finite_high"]+=r>p+1
                if n==2 and len(a)<32 and stats["literal"]<700:
                    trace=[]
                    try:z,l=step(g,a,m,f,n,cap=24,trace=trace)
                    except TimeoutError:stats["capped"]+=1
                    else:
                        assert z==b==replay(a,trace) and h==l
                        stats["literal"]+=1
                opts.append((b,h,nxt,path+(n,)))
            a,f,g,path=opts[min(len(opts)-1,route[depth])] if depth<len(route) else rng.choice(opts+opts[1:3])
    last=None
    for g in sorted(samples,key=ekey):
        guard()
        v=embed(g,d)
        assert last is None or key(last)<key(v)
        last=v
        stats['comparisons']+=1
print(dict(stats),len(cases),round(monotonic()-clock,2),file=sys.stderr)
if "--js" in sys.argv:
    print(json.dumps([(path,g,[fs(g,n) for n in range(4)]) for g,path in cases.items()],
                     separators=(",",":")))

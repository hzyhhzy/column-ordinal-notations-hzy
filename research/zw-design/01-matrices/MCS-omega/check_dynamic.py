"""Single-process bounded audit for e0_dynamic.py. Test encoding of all edge cases."""
from collections import Counter
import json
import sys
from random import Random
from time import monotonic
from e0_dynamic import U,W,fs,start,check,step,ekey,embed,RPD

rng=Random(681554)
clock=monotonic()
stats=Counter()
cases={}
sample=set()


def guard():
    if monotonic()-clock>23:raise TimeoutError("23s cap")


def run(path,free):
    g=U
    a,f=start()
    hist=()
    for dep in range(len(path)+free):
        guard()
        if not g or len(g)>29 or len(a.columns)>38:break
        check(g,a,f)
        if len(g)<=8:sample.add(g)
        if len(g)<24 and max(hist,default=0)<=12:cases.setdefault(g,hist)
        stats["states"]+=1
        if g[-1]:
            p,r=g[-1][-1]
            stats["omega"]+=r==W
            stats["donor_omega"]+=bool(g[p] and g[p][-1][1]==W)
            stats["finite"]+=r>p+2
        choice=path[dep] if dep<len(path) else rng.choice([0,1,1,1,2,3])
        prev=RPD()
        options=[]
        for n in sorted({0,1,2,choice}):
            u=fs(g,n)
            b,h=step(g,a,f,n)
            try:check(u,b,h)
            except AssertionError:
                print(hist,n,g,u,f,h,file=sys.stderr)
                raise
            assert b<a and b.columns[:len(prev.columns)]==prev.columns
            stats["steps"]+=1
            if len(g)>1 and n and f[0]<h[0]:stats["shift0"]+=1
            if len(g)>1 and n and f[0]==h[0] and any(v<w for v,w in zip(f[:-1],h)):
                stats["shiftother"]+=1
            if n==2 and len(a.columns)<=7 and stats["literal"]<175:
                trace=[]
                try:step(g,a,f,n,replay=50,trace=trace)
                except TimeoutError: stats["capped"]+=1
                else:
                    y=a
                    for index in trace:y=y.fs(index)
                    assert y==b
                    stats["literal"]+=1
                    stats["ticks"]+=len(trace)
            if n==choice:adopt=(u,b,h)
            prev=b
        g,a,f=adopt
        hist+=choice,


for n in range(1,13):
    run((1,0,1,0,n,1,0),1)
    run((1,0,1,1,1,1,1,0,n,1),1)
    run((2,0,1,0,1,0,1,0,1,0,0,0,n,1,0),1)
for i in range(112):
    run(rng.choice([(),(1,0),(1,0,1,0),(1,0,1,1,1,1,1,0)]),14)
prev=None
for g in sorted(sample,key=ekey):
    guard()
    x=embed(g,50)
    assert prev is None or prev<x
    prev=x
    stats["sort"]+=1
print(dict(stats),len(cases),round(monotonic()-clock,3),file=sys.stderr)
if "--js" in sys.argv:
    print(json.dumps([(path,g,[fs(g,n) for n in range(4)]) for g,path in cases.items()],
                     separators=(",",":")))

from collections import Counter
import json
import sys
from random import Random
from time import monotonic
from e0_chain import V,W,fs,start,check,step,ekey,embed,RPD,requirement,image
from mcs_omega import key,seed

rng=Random(9967)
clock=monotonic()
stats=Counter()
cases={}
sample=set()


def guard():
    if monotonic()-clock>24:raise TimeoutError("24s cap")


def run(root,path,free):
    g,w,a,f=start(root)
    hist=(root,)
    top=root+2
    for dep in range(len(path)+free):
        guard()
        if not g or len(g)>21 or len(a.columns)>26:break
        check(g,w,a,f,top)
        if len(g)<=7 and root<=4:sample.add(g)
        if len(g)<22 and max(hist,default=0)<=12 and len(hist)<55:cases.setdefault(g,hist)
        stats["states"]+=1
        if g[-1]:
            p,r=g[-1][-1]
            k,q=requirement(f,w[-1],p,r,top)
            stats["omega"]+=r==W
            stats["borrow"]+=bool(g[p] and g[p][-1][1]==W)
            stats["anchored"]+=0<k<top and k>1
            stats["across"]+=any(w[j] and p in w[j][0][1:] and g[j][-1][1]>p+1 for j in range(p+1,len(g)-1))
        choice=path[dep] if dep<len(path) else rng.choice([0,1,1,1,2,3])
        prev=RPD()
        for n in sorted({0,1,2,choice}):
            u,z,b,h=step(g,w,a,f,top,n)
            try:check(u,z,b,h,top)
            except AssertionError:
                print(hist,n,g,u,f,h,file=sys.stderr)
                raise
            assert b<a and b.columns[:len(prev.columns)]==prev.columns
            stats["steps"]+=1
            if n and f and h and f[0]<h[0]:stats["shift0"]+=1
            if n and f and h and f[0]==h[0] and any(v<y for v,y in zip(f[:-1],h)):
                stats["shiftother"]+=1
            if n==2 and len(a.columns)<=7 and stats["literal"]<130:
                trace=[]
                try:step(g,w,a,f,top,n,replay=36,trace=trace)
                except TimeoutError:stats["capped"]+=1
                else:
                    y=a
                    for index in trace:y=y.fs(index)
                    assert y==b
                    stats["literal"]+=1
                    stats["ticks"]+=len(trace)
            if n==choice:adopt=(u,z,b,h)
            prev=b
        g,w,a,f=adopt
        hist+=choice,


cross=(1,0,0)*3+(1,1,0)+(1,)*4+(0,)*3+(1,1,0,0,0,1,0,0,0)*2
assert len(cross)==37
run(2,cross+(2,1,0,0),2)
for i in range(3,11):
    run(1,(1,0,1,0,i,1,0),1)
    run(1,(2,0,1,0,1,0,1,0,1,0,0,0,i,1,0),1)
for i in range(80):
    run(rng.randrange(7),(),13)
prev=None
for g in sorted(sample,key=ekey):
    guard()
    x=embed(g,55)
    assert prev is None or prev<x
    prev=x
    stats["sort"]+=1
short=set()
for n in range(4):
    for i in range(3):
        g=fs(fs(V,n),i)
        short.update(g[:j] for j in range(len(g)+1))
prev=None
for g in sorted(short,key=ekey):
    guard()
    y=image(g,30,110)
    assert prev is None or key(prev)<key(y)
    prev=y
    stats["composite"]+=1
assert key(prev)<key(image(V,30,110))==key(seed(5))
print(dict(stats),len(cases),round(monotonic()-clock,3),file=sys.stderr)
if "--js" in sys.argv:
    print(json.dumps([(path,g,[fs(g,n) for n in range(4)]) for g,path in cases.items()],
                     separators=(",",":")))

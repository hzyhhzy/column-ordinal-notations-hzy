"""Two RPD layers suffice for each bounded omega-distance order.
The full (1,3,5) cone uses offset d depending on the first branch.
"""
from e0_bound import U,fs,cost,ekey
from e0_layers import T,z,excess,W
from rpd_embedding import RPD


def start(g,d):
    assert d>=2 and (g==U or g==z(len(g)-1))
    return RPD.seed(1).fs(d+len(g)-1)


def label(j,p,r,d,active=False):
    s=excess(j,p,r)
    if r==W and not active: s=d
    if not s:return 0,d+r-2
    if s==1:return 0,d+p
    return 1,s-2


def covers(a,j,k,p,q):
    live={j}
    for i in range(j,p,-1):
        if i not in live:continue
        for t,b,r in a.columns[i]:
            if t==k and r==q:
                if b==p:return True
                if b>p:live.add(b)
    return False


def check(g,a,d):
    assert len(a.columns)==d+len(g)
    for j,w in enumerate(g):
        for p,r in w:
            k,q=label(j,p,r,d)
            assert covers(a,d+j,k,d+p,q),(g,j,p,r,k,q)
            if r==W:
                k,q=label(j,p,r,d,True)
                assert covers(a,d+j,k,d+p,q)


def step(g,a,d,n,trace=None,cap=200):
    if not n or not g[-1]:
        if trace is not None: trace.append(0)
        return a.fs(0)
    x=len(g)-1
    p,r=g[-1][-1]
    k,q=label(x,p,r,d,True)
    for _ in range(cap):
        assert covers(a,d+x,k,d+p,q)
        K,P,Q=max(a.columns[-1],key=lambda e:(e[0],e[2],e[1]))
        if (K,P,Q)==(k,d+p,q):
            if trace is not None: trace.append(n)
            return a.fs(n)
        assert (K,Q,P)>(k,q,d+p)
        if trace is not None: trace.extend([1]+[0]*(d+x-P-1))
        z=a.fs(1)
        a=RPD(z.columns[:d+x+1])
    raise TimeoutError("local step cap")


def embed(g,cap=65):
    if g==T:return RPD.seed(1)
    for m in range(1,len(g)+2):
        cur=z(m)
        if ekey(cur)>=ekey(g):break
    else:raise ValueError("not below T")
    d=m+1
    a=start(cur,d)
    for _ in range(cap):
        if g==cur:return a
        for n in range(len(g)+1):
            nxt=fs(cur,n)
            if ekey(nxt)>=ekey(g):break
        else:raise ValueError("nonstandard term")
        a=step(cur,a,d,n)
        cur=nxt
    raise TimeoutError("path cap")


if __name__=="__main__":
    from time import monotonic
    from collections import Counter
    from random import Random
    rng=Random(613430)
    start_time=monotonic()
    samples=set()
    stats=Counter()
    for d in range(2,5):
        for trial in range(10):
            g=U if trial%2 else z(d-1)
            a=start(g,d)
            for depth in range(9):
                if not g or len(g)>7:break
                if monotonic()-start_time>23:raise TimeoutError("23s budget")
                check(g,a,d)
                if trial%2==0 and len(g)<=6:samples.add(g)
                stats["states"]+=1
                options=[]
                for n in range(3):
                    u=fs(g,n)
                    if cost(u)>d:continue
                    trace=[]
                    b=step(g,a,d,n,trace)
                    check(u,b,d)
                    assert b<a
                    stats["steps"]+=1
                    if n==2:
                        c=a
                        for i in trace:c=c.fs(i)
                        assert c==b
                        stats["literal"]+=1
                        stats["ticks"]+=len(trace)
                    options.append((u,b))
                g,a=rng.choice(options+options[1:3])
    prev=None
    for g in sorted(samples,key=ekey):
        if monotonic()-start_time>23:raise TimeoutError("budget")
        a=embed(g)
        assert prev is None or prev<a
        prev=a
    print(stats,len(samples),round(monotonic()-start_time,2))

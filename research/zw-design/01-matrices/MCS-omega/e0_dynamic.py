"""Ordinary e0MN <= (1,3,7) in RPD (1,4)[3], then inside MCS-omega.
A single use of an omega row can move earlier representatives rightwards.
Only finite position calculations. See e0-dynamic.zh-CN.md.
"""
from e0_bound import U,fs,ekey,source_conditions
from e0_layers import W,excess
from e0_rpd import RPD,covers


def start():
    return RPD.seed(2).fs(3),(1,2,3)


def requirement(f,j,p,r):
    if r==W:return 2,0
    s=excess(j,p,r)
    if s>=2:return 1,s-2
    if s==1:return 0,f[p]
    return 0,(0 if r==1 else f[r-2])


def check(g,a,f):
    if g!=U:source_conditions(g)
    assert len(g)==len(f)
    assert all(i<j for i,j in zip((0,)+f,f))
    assert len(a.columns)==(1+f[-1] if f else 0)
    for j,w in enumerate(g):
        for p,r in w:
            k,q=requirement(f,j,p,r)
            assert covers(a,f[j],k,f[p],q),(g,f,j,p,r,k,q)


def prepare(a,k,P,q):
    """Skip repeated same-width [1][0]... using the bad-edge closure.
    Height ties below P are immaterial in the very next copying step.
    """
    cols=a.columns
    x=len(cols)-1
    reached={x}
    keep=set()
    seen=False
    for j in range(x,0,-1):
        if j not in reached:continue
        for K,b,Q in cols[j]:
            if (K,Q,b)>(k,q,P):
                reached.add(b)
            elif (K,Q)<(k,q):
                keep.add((K,b,Q))
            elif b==P:
                seen=True
    assert seen
    keep.add((k,P,q))
    return RPD(cols[:-1]+(tuple(keep),))


def step(g,a,f,n,replay=0,trace=None):
    if not n or not g[-1]:
        width=1+f[-2] if len(f)>1 else 0
        if trace is not None:trace.extend([0]*(len(a.columns)-width))
        return RPD(a.columns[:width]),f[:-1]
    x=len(g)-1
    p,r=g[-1][-1]
    X,P=f[x],f[p]
    delta=X-P
    k,q=requirement(f,x,p,r)
    assert covers(a,X,k,P,q)
    pad=max(0,(x-p-3-P+delta-1)//delta) if r==W else 0
    prefix=f[:p]+tuple(t+pad*delta for t in f[p:x])
    new=prefix+tuple(t+b*delta for b in range(1,n+1) for t in prefix[p:x])
    y=prepare(a,k,P,q).fs(n+pad)
    out=RPD(y.columns[:1+new[-1]])
    if trace is not None or replay:
        cur=a
        for _ in range(replay):
            K,b,Q=max(cur.columns[-1],key=lambda e:(e[0],e[2],e[1]))
            if (K,b,Q)==(k,P,q):break
            assert (K,Q,b)>(k,q,P)
            if trace is not None:trace.extend([1]+[0]*(X-b-1))
            cur=RPD(cur.fs(1).columns[:X+1])
        else:raise TimeoutError("local replay cap")
        assert cur.fs(n+pad)==y
        if trace is not None:trace.extend([n+pad]+[0]*(len(y.columns)-len(out.columns)))
    return out,new


def embed(g,cap=None):
    a,f=start()
    cur=U
    steps=0
    while cur!=g:
        steps+=1
        if cap is not None and steps>cap:raise TimeoutError("greedy path cap")
        for n in range(len(g)+1):
            nxt=fs(cur,n)
            if ekey(nxt)>=ekey(g):break
        else:raise ValueError("outside the standard cone")
        a,f=step(cur,a,f,n)
        cur=nxt
    return a

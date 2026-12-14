"""Full initial segment through ordinary e0MN (1,3,8) into RPD, then MCS-omega.
Track the few legally accessible interior parents of high rows.
"""
from e0_layers import W,fs,ekey,excess
from e0_dynamic import RPD,covers,prepare

V=((),((0,W),),((1,2),))


def start(n):
    g=fs(V,n)
    assert g==((),((0,W),))+tuple(((i,1),(0,W)) for i in range(1,n+1))
    witnesses=(None,)+tuple((tuple(range(i)),i) for i in range(1,n+2))
    return g,witnesses,RPD.seed(n+2).fs(n+2),tuple(range(1,n+3))


def source_step(g,w,n):
    if not n or not g[-1]:return g[:-1],w[:-1]
    nxt=fs(g,n)
    x=len(g)-1
    p,r=g[-1][-1]
    span=x-p
    new=list(w[:-1])
    for b in range(1,n+1):
        seam=p+b*span
        def shift(t,k):
            return t+k*span if t>=p else t
        def moved(mark,k):
            if mark is None:return None
            chain,stop=mark
            return tuple(shift(t,k) for t in chain),shift(stop,k)
        col=nxt[seam]
        if not col or not excess(seam,*col[-1]):
            mark=None
        elif col[-1][1]==W:
            assert r==1 and w[p]
            mark=(w[p][0],seam)
        elif col[-1][0]==seam-span:
            mark=moved(w[x],b-1)
        else:
            mark=w[p]
        new.append(mark)
        new.extend(moved(t,b) for t in w[p+1:x])
    return nxt,tuple(new)


def requirement(f,mark,p,r,top):
    if r==W:return top,0
    if r<=p+1:return 0,(0 if r==1 else f[r-2])
    chain=mark[0]
    i=max(j for j,v in enumerate(chain) if v<r-1)
    return i+1,r-2-chain[i]


def check_source(g,w,top):
    assert len(g)==len(w)
    for i,col in enumerate(g):
        hi,pr=0,i
        for p,r in col:
            assert 0<=p<pr and (r==W or hi<r<=i)
            if g[p] and g[p][-1][1]==W:assert r==1
            if excess(i,p,r):assert (p,r)==col[-1]
            hi,pr=r,p
        if not col or not excess(i,*col[-1]):
            assert w[i] is None
            continue
        p,r=col[-1]
        chain,b=w[i]
        assert chain[0]==p and 1<=len(chain)<top and chain[-1]<b<=i
        assert all(u<v for u,v in zip(chain,chain[1:]))
        assert all(not p<q<b or q in chain for c in g[b:] for q,t in c),(i,g,w)
        for h,j in enumerate(chain[1:],1):
            assert w[j]==(chain[:h],j) and g[j][-1]==(p,W)
        if r==W:
            assert b==i and col==(((chain[-1],1),) if len(chain)>1 else ())+((p,W),)
        else:assert b>=r-1


def check(g,w,a,f,top):
    check_source(g,w,top)
    assert len(g)==len(f) and all(i<j for i,j in zip((0,)+f,f))
    assert len(a.columns)==(1+f[-1] if f else 0)
    for j,col in enumerate(g):
        for p,r in col:
            k,q=requirement(f,w[j],p,r,top)
            assert covers(a,f[j],k,f[p],q),(g,w,f,j,p,r,k,q)


def step(g,w,a,f,top,n,replay=0,trace=None):
    nxt,marks=source_step(g,w,n)
    if not n or not g[-1]:
        width=1+f[-2] if len(f)>1 else 0
        if trace is not None:trace.extend([0]*(len(a.columns)-width))
        return nxt,marks,RPD(a.columns[:width]),f[:-1]
    x=len(g)-1
    p,r=g[-1][-1]
    X,P=f[x],f[p]
    delta=X-P
    k,q=requirement(f,w[x],p,r,top)
    assert covers(a,X,k,P,q)
    pad=0
    if k>1 and q==0 and nxt[x] and nxt[x][-1][0]==p:
        u,v=requirement(f,marks[x],p,nxt[x][-1][1],top)
        if u and v>P:pad=1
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
    return nxt,marks,out,new


def embed(g,cap=None):
    if g==V:return RPD(None)
    for n in range(len(g)+1):
        if ekey(fs(V,n))>=ekey(g):break
    else:raise ValueError("above the indicated cone")
    cur,w,a,f=start(n)
    steps=0
    while cur!=g:
        steps+=1
        if cap is not None and steps>cap:raise TimeoutError("greedy path cap")
        for t in range(len(g)+1):
            if ekey(fs(cur,t))>=ekey(g):break
        else:raise ValueError("not standard")
        cur,w,a,f=step(cur,w,a,f,n+2,t)
    return a


def image(g,source_cap=None,rpd_cap=None):
    """Canonical composite; the second greedy path can be extremely long."""
    from rpd_embedding import embed as into_mcs
    return into_mcs(embed(g,source_cap),limit=rpd_cap)

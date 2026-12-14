"""Strict order embedding below ordinary e0MN (1,3,5).
Only the input cone is specialized. The physical target is mcs_omega.py.
Source addresses are zero-based. -1 encodes omega, not the smallest row.
"""
from mcs_omega import expand, key, seed

W = -1
T = ((), ((0,W),), ((1,1),))


def z(d):
    return ((),) + (((0,W),),)*d


def ekey(g):
    return tuple(tuple((p,r == W,r) for p,r in w) for w in g)


def fs(g,n):
    """The usual long FS on rows at most omega. Cross-checked in check_e0.cjs."""
    if not g or not g[-1] or not n:
        return g[:-1]
    for _ in range(n):
        x=len(g)-1
        p,r=g[-1][-1]
        span=x-p
        first=g[-1][:-1]
        v=x if r==W else r-1
        if v and (not first or first[-1][1]!=v):
            first+=((p,v),)
        first+=tuple((q,t) for q,t in g[p] if t==W or (r!=W and t>=r))
        copy=tuple(tuple((q+span if q>=p else q, t+span if t>p+1 else t)
                         for q,t in w) for w in g[p+1:])
        g=g[:-1]+(first,)+copy
    return g[:-1]


def excess(j,p,r):
    return j-p if r==W else max(0,r-p-1)


def start(d):
    assert d>=1
    return expand(expand(seed(5),d),d)


def marker(d,j,k):
    return (d*j+2,((d*j,d*j+k),))


def table(d,j,k,p):
    return tuple((d*p+l,d*j+l) for l in range(k+1))


def read(a,d,j,col):
    """Exclusive end of the shortest useful prefix in slot zero."""
    w=a[d*j]
    i,highest=0,0
    last=j
    for p,r in col:
        s=excess(j,p,r)
        while True:
            assert i<len(w),(d,j,col,w)
            H,f=w[i]
            i+=1
            q=f[0][0]//d
            assert q<=last and q<j and f==table(d,j,0,q)
            if H==d*q+1:
                assert q==p and s>0 and (q,r)==col[-1] and q<last
                for k in range(1,s):
                    assert a[d*j+k][:2]==(marker(d,j,k),(d*p+1,table(d,j,k,p)))
                return i
            assert 0<=H<=d*q and H%d==0
            t=H//d+1
            if last==q:
                assert prev>=t
            last,prev=q,t
            if t>highest:
                assert (q,t)==(p,r) and not s, (j,col,w,d)
                highest=t
                break
    return i


def check(g,a,d):
    assert len(a)==len(g)*d
    for j,w in enumerate(g):
        prev=j
        height=0
        for p,r in w:
            assert 0<=p<prev and (r==W or height<r<=j)
            assert not g[p] or g[p][-1][1]!=W
            s=excess(j,p,r)
            if s:
                assert s<=d and (p,r)==w[-1]
                assert all(v==((p,W),) for v in g[p+1:p+s+1])
                if r==W: assert w==((p,W),)
            prev,height=p,r
        for k in range(1,d):
            assert a[d*j+k][0]==marker(d,j,k)
        read(a,d,j,w)


def step(g,a,d,n,replay=0,trace=None):
    if not n or not g[-1]:
        if trace is not None: trace.extend([0]*d)
        return a[:-d]
    x=len(g)-1
    p,r=g[-1][-1]
    s=excess(x,p,r)
    K=max(0,s-1)
    pos=2 if K else read(a,d,x,g[-1])
    i=x*d+K
    old=a[:i+1]
    H=d*p+1 if s else 0 if r==1 else d*(r-2)+1
    h,f=old[-1][pos-1]
    assert h>=H and f==table(d,x,K,p)
    target=old[:-1]+(old[-1][:pos-1]+((H,f),),)
    if trace is not None: trace.extend([0]*(d-1-K))
    if replay or trace is not None:
        for _ in range(replay):
            if old==target: break
            assert old[-1] and key(old)>=key(target)
            z=expand(old,1)
            if trace is not None: trace.extend([1]+[0]*(len(z)-len(old)))
            old=z[:i+1]
        if old!=target:
            raise TimeoutError("literal local reduction cap")
    out=expand(target,n)
    if trace is not None: trace.extend([n]+[0]*K)
    return out[:len(out)-K]


def embed(g,limit=None):
    if g==T: return seed(5)
    for d in range(1,len(g)+2):
        if ekey(z(d))>=ekey(g): break
    else:
        raise ValueError("outside the specified initial segment")
    source=z(d)
    out=start(d)
    steps=0
    while source!=g:
        steps+=1
        if limit is not None and steps>limit: raise TimeoutError("path cap")
        for n in range(len(g)+1):
            child=fs(source,n)
            if ekey(child)>=ekey(g): break
        else:
            raise ValueError("not a standard descendant")
        out=step(source,out,d,n)
        source=child
    return out

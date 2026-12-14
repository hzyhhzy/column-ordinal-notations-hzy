"""RPD -> MCS-omega below S_5.  No change to either fundamental sequence.

The target of a positive step uses a local reduction lemma, see rpd.zh-CN.md.
With replay=... the same reduction can be checked by bounded literal descent.
Python reference from adjacent ordinal-notations/notations/RPD/rpd.py.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "notations/RPD"))
from rpd import RPD
from mcs_omega import expand, key, seed


def start(d):
    if d < 1:
        raise ValueError("positive layer count required")
    return expand(expand(seed(5),d),1)


def skyline(col, k):
    """Pairs (parent, largest root), in order of decreasing parent."""
    qmax = -1
    for layer, p, q in col:
        if k == layer and q > qmax:
            qmax = q
            yield p, q


def read(a, d, j, k, wanted):
    """Return exclusive end of the shortest prefix displaying this skyline."""
    w = a[d*j+k]
    pos = int(k>0)
    if k:
        assert w and w[0] == (d*j+2, ((d*j,d*j+k),))
    pmax, prev_q = j, j
    r = -1
    for desired in wanted:
        while True:
            assert pos < len(w), (d,j,k,w,desired)
            h,f = w[pos]
            pos += 1
            p = f[0][0]//d
            assert p <= pmax and p < j
            assert f == tuple((d*p+l,d*j+l) for l in range(k+1))
            if h==d*p+1:
                q=p
            else:
                assert 0<=h<=d*p and h%d==0
                q=h//d-1
            if p == pmax:
                assert q<=prev_q
            pmax,prev_q=p,q
            if q>r:
                assert desired==(p,q), (desired,p,q,w)
                r=q
                break
    return pos


def check(g, a, d):
    assert len(a)==len(g.columns)*d
    for j,col in enumerate(g.columns):
        for k,p,q in col:
            assert 0<=k<d
        for k in range(d):
            read(a,d,j,k,skyline(col,k))


def step(g, a, d, n, replay=0, trace=None):
    """Simulate one source step on a representing standard matrix."""
    if n==0 or not g.columns[-1]:
        if trace is not None: trace.extend([0]*d)
        return a[:-d]
    x=len(g.columns)-1
    K,c,r=max(g.columns[x],key=lambda e:(e[0],e[2],e[1]))
    pos=read(a,d,x,K,skyline(g.columns[x],K))
    i=x*d+K
    old=a[:i+1]
    f=old[-1][pos-1][1]
    assert f[0][0]==d*c
    target=old[:-1]+(old[-1][:pos-1]+((d*r+1,f),),)
    if trace is not None: trace.extend([0]*(d-1-K))
    if replay or trace is not None:
        for _ in range(replay):
            if old==target:
                break
            assert old[-1] and key(old)>=key(target)
            z=expand(old,1)
            if trace is not None: trace.extend([1]+[0]*(len(z)-len(old)))
            old=z[:i+1]
        if old!=target:
            raise TimeoutError("literal local reduction cap")
    z=expand(target,n)
    if trace is not None: trace.extend([n]+[0]*K)
    return z[:len(z)-K]


def embed(g, replay=0, trace=None, limit=None):
    """Canonical image of a standard RPD graph. Optional bounds are for tests."""
    if g.columns is None:
        return seed(5)
    d=1
    while RPD.seed(d-1)<g:
        d+=1
        if limit is not None and d>limit: raise TimeoutError("seed cap")
    source=RPD.seed(d-1)
    out=start(d)
    if trace is not None: trace.extend([5,d,1])
    steps=0
    while source!=g:
        if limit is not None and steps>=limit: raise TimeoutError("path cap")
        steps+=1
        for n in range(len(g.columns)+2):
            child=source.fs(n)
            if child>=g:
                break
        else:
            raise ValueError("outside the standard source domain")
        out=step(source,out,d,n,replay,trace)
        source=child
    return out


if __name__=="__main__":
    from mcs_omega import show
    g=RPD.seed(1)
    indices=[]
    a=embed(g,replay=150,trace=indices,limit=20)
    for n in (2,1,2):
        print(g,show(a),indices)
        a=step(g,a,2,n,replay=150,trace=indices)
        g=g.fs(n)
    print(g,show(a),indices)

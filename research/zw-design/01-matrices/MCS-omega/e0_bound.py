"""Embed the bounded omega-distance suborders below e0MN (1,3,7).
Slots d and width m=d+1. Representatives f are in group coordinates.
"""
from bisect import bisect_left
from mcs_omega import expand,key,seed
from e0_layers import W,fs,excess,marker,table,ekey

U=((),((0,W),),((1,1),(0,W)))


def cost(g):
    return max((excess(j,p,r) for j,w in enumerate(g) for p,r in w),default=0)


def source_conditions(g):
    for j,w in enumerate(g):
        high=0
        last=j
        for p,r in w:
            assert p<last and (r==W or high<r<=j)
            if g[p] and g[p][-1][1]==W: assert r==1
            if r==W: assert w==((p,W),)
            if excess(j,p,r):
                assert (p,r)==w[-1]
                start=j if r==W else r-1
                assert any(all(not p<q<b for u in g[b:] for q,t in u)
                           for b in range(start,j+1)),(g,p,r,j)
            last,high=p,r


def read(g,a,m,f,j):
    w=a[m*f[j]]
    i,t,prev=0,0,j
    for p,r in g[j]:
        s=excess(j,p,r)
        while True:
            assert i<len(w),(g[j],w,j,f)
            h,tab=w[i]
            i+=1
            q=bisect_left(f,tab[0][0]//m)
            assert q<=prev and q<j and tab==table(m,f[j],0,f[q])
            if h==m*f[q]+1:
                assert q==p and q<prev and 0<s<m and (p,r)==g[j][-1]
                for k in range(1,m-1 if r==W else s):
                    assert a[m*f[j]+k][:2]==(marker(m,f[j],k),(m*f[p]+1,table(m,f[j],k,f[p])))
                return i
            assert h%m==0 and 0<=h<=m*f[q]
            u=bisect_left(f,h//m)+1
            if prev==q: assert u<=old
            prev,old=q,u
            if u>t:
                assert (q,u)==(p,r) and s==0,(j,w,g[j],q,u,r,f)
                t=u
                break
    return i


def check(g,a,m,f):
    if g!=U: source_conditions(g)
    assert len(f)==len(g) and len(a)==m*(1+f[-1] if f else 0)
    assert all(x<y for x,y in zip(f,f[1:]))
    if f: assert f[0]==0
    for j,i in enumerate(f):
        for k in range(1,m): assert a[m*i+k][0]==marker(m,i,k)
        read(g,a,m,f,j)


def prep(a,i,pos,H,cap=0,trace=None):
    old=a[:i+1]
    h,tab=old[-1][pos-1]
    assert h>=H
    goal=old[:-1]+(old[-1][:pos-1]+((H,tab),),)
    if trace is not None:
        trace.extend([0]*(len(a)-1-i))
        for _ in range(cap):
            if old==goal:return old
            assert old[-1] and key(old)>=key(goal)
            z=expand(old,1)
            trace.extend([1]+[0]*(len(z)-len(old)))
            old=z[:i+1]
        raise TimeoutError("local cap")
    return goal


def start(d,cap=0,trace=None):
    assert d>=2
    m=d+1
    if trace is not None:trace.extend([5,m,2,1]+[0]*d)
    a=expand(expand(expand(seed(5),m),2),1)[:-d]
    assert len(a)==4*m
    a=prep(a,3*m,1,1,cap,trace)
    if trace is not None:trace.append(1)
    a=expand(a,1)
    return a,(0,2,3)


def step(g,a,m,f,n,cap=0,trace=None):
    if not n or not g[-1]:
        length=(1+f[-2])*m if len(f)>1 else 0
        if trace is not None:trace.extend([0]*(len(a)-length))
        return a[:length],f[:-1]
    x=len(f)-1
    p,r=g[-1][-1]
    s=excess(x,p,r)
    k=max(0,s-1)
    pos=2 if k else read(g,a,m,f,x)
    H=m*f[p]+1 if s else 0 if r==1 else m*f[r-2]+1
    old=prep(a,m*f[x]+k,pos,H,cap,trace)
    assert old[-1][-1][1]==table(m,f[x],k,f[p])
    span=f[x]-f[p]
    new=f[:-1]+tuple(f[i]+b*span for b in range(1,n+1) for i in range(p,x))
    if trace is not None:
        trace.extend([n]+[0]*(m*(f[x]-1-f[x-1])+k))
    a=expand(old,n)
    return a[:m*(1+new[-1])],new


def embed(g,d,cap=100):
    if cost(g)>d:raise ValueError("ineligible")
    a,f=start(d)
    cur=U
    for _ in range(cap):
        if cur==g:return a
        for n in range(len(g)+1):
            nxt=fs(cur,n)
            if ekey(nxt)>=ekey(g):break
        else:raise ValueError("outside initial segment")
        if cost(nxt)>d:raise ValueError("inadmissible greedy transition")
        a,f=step(cur,a,d+1,f,n)
        cur=nxt
    raise TimeoutError("greedy path cap")

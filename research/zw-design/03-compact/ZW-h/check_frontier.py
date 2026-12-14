"""Bounded tests of the positive-index bounds in frontier.zh-CN.md.
The check follows actual columns, recording the siblings that would be
skipped before each child can become the head. No large descent is needed.
"""
from collections import Counter
from math import comb
from random import Random
from time import perf_counter
from zwh import fs

rng = Random(202612145)
stats = Counter()
start = perf_counter()


def guard():
    if perf_counter()-start>30 or stats['steps']>65000 or stats['nodes']>160000:
        raise TimeoutError("bounded frontier tests")


def word(*ns):
    a=None
    for n in ns:
        a=fs(a,n)
    return a


def size(t):
    return 1+len(t[1])


def level(t):
    h,W=t
    return W[0][0][0] if W else h


def check_base(t):
    d=level(t)
    h,W=t
    assert d==max([h]+[u[0] for u,i,f in W])
    if W:
        assert W[0][0]==(d,[])
        assert all(level(u)==d for u,i,f in W)
    stats['columns']+=1


def flat_rank(t):
    h,W=t
    if h==1: return 0
    assert level(t)==h==2
    A,m=0,-1
    for (g,V),i,f in W:
        assert g==2 and i==len(V)-1
        A=max(A,1+comb(len(V)+1,2))
        if i>=0 and f[i]==i:
            assert len(V[i][2])==i
            m=max(m,i)
    return A+m+2


def flat_cost(t,n,cap):
    guard()
    if cap<1 or n**flat_rank(t)>cap: return cap+1
    stats['nodes']+=1
    if t[0]==1: return 1
    children=fs([t],1)
    assert flat_rank(t)==1+max(flat_rank(y) for y in children)
    c=1
    for y in children:
        c+=n*flat_cost(y,n,(cap-c)//n)
        if c>cap: return cap+1
    return c


def predict(t,n):
    # Count head visits by native slots, not by running the descent.
    def mark(V): return [len(f)==j for j,(u,i,f) in enumerate(V)]
    def tree(h,a):
        stats['nodes']+=1
        guard()
        if h==2: return 1
        c=1
        for j in range(n):
            c+=tree(h-1,a)
            if 0<j<n-1 and a[j-1]:
                c+=tree(h-1,a+[False]*(len(a)+1))
            a=a+[True]
        return c
    total=0
    while t[0]>1:
        h,W=t
        total+=tree(h,mark(W))
        if not W: break
        t,i,f=W[-1]
        g,V=t
        if i>=0 and f[i]==i==len(V[i][2]):
            total+=tree(g,mark(V)+[False]*len(W))
    return total


def forecast(a,n,cap):
    total=0
    for t in reversed(a):
        if level(t)>2:
            return total+predict(t,n)-predict((3,[]),n),True
        total+=flat_cost(t,n,cap-total)
        if total>cap: return total,None
    return total,False


def path(a,n,M,cap=180):
    if not a: return
    w=len(a)
    H=max(3,max(t[0] for t in a))
    for t in a: check_base(t)
    forecast_at,front=(forecast(a,n,cap) if n==M else (cap+1,None))
    first=True
    limit=max(2**(H-2)*(2*w+2*M),1+comb(w+1,2),1+comb(M,2))
    stack=[(t,0,size(t)) for t in a]
    for step in range(cap+1):
        guard()
        if first and (not stack or stack[-1][0]==(3,[])):
            if n==M:
                assert step==forecast_at and bool(stack)==front
                stats['first_3' if stack else 'cleared']+=1
            first=False
        if not stack or step==cap: break
        t,skipped,flat_start=stack.pop()
        assert skipped<=step
        if skipped and size(t)>step: stats['skipped_big']+=1
        if size(t)>70 or len(stack)>4500:
            stats['cutoff']+=1
            return
        if level(t)<=2:
            assert size(t)<=1+comb(flat_start,2)
        q=step+1
        D=max(w,2*q,q+M)
        assert size(t)<=2**(H-2)*(q+(H+1)*D+2*M)
        m=rng.randint(n,M)
        children=fs([t],m)
        if children:
            expected=level(t)-int(not t[1])
            assert level(children[-1])==expected
            assert all(level(y)==expected or y[0]==1 for y in children)
        if n>=2 and q<=n**(1+comb(n,2)):
            assert len(children)<=M*limit
        if not children: stats['ones']+=1
        stats['steps']+=1
        charge=skipped
        new=[]
        for u in reversed(children):
            check_base(u)
            initial=size(u) if level(t)>2 else flat_start
            new.append((u,charge,initial))
            charge+=size(u)
        stack.extend(reversed(new))
        assert len(stack)<=w+q*M*2**(H-2)*(q+(H+1)*D+2*M)
        stats['width']=max(stats['width'],len(stack))
    if n==M and forecast_at<=cap: assert not first


def active_grade(line):
    (g,V),i,f=line
    if i<0 or f[i]!=i or i!=len(V[i][2]): return 0
    return V[i][0][0]


def account(t):
    # Simulate only the active choices between restorations. Skip the
    # other subtrees and charge their sizes; there is no unbounded run.
    W=t[1]
    bound=len(W)+1
    pending=[]
    paid=total=0
    for _ in range(32):
        guard()
        if len(W)>55: break
        grades=[active_grade(x) for x in W]
        r=next((j for j in reversed(range(len(W))) if grades[j]),None)
        if r is None: break
        g=grades[r]
        V=W[r][0][1]
        assert all(j!=r for j,_,_ in pending)
        assert all(a>g for j,a,_ in pending if j<r)
        charged=sum(p for j,a,p in pending if j>r)
        assert charged<=sum(size(t) for t,i,f in W[r+1:])
        paid+=charged
        stats['paid']+=charged
        pending=[(j,a,p) for j,a,p in pending if j<r]+[(r,g,len(V))]
        stats['depth']=max(stats['depth'],len(pending))
        total+=len(V)
        assert total==paid+sum(p for _,_,p in pending)
        assert len(V)<bound
        old=W
        W=fs([(2,W)],1)[r+1][1]
        assert len(W)==len(old)+len(V)
        pending=[(j+len(V),a,p) for j,a,p in pending]
        assert all(not active_grade(W[j]) for j,_,_ in pending)
        stats['moves']+=1


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O.")
    for h in range(2,7):
        for n in (1,2,3):
            path(word(h),n,n)
            path(word(h),n,n+1,90)
    for j in (1,2,3):
        a=word(4,2,1,1,j)
        assert level(a[-1])==2
        for n in (1,2,3): path(a,n,n,500)
    for _ in range(140):
        a=word(rng.randrange(3,7))
        for _ in range(rng.randrange(1,7)):
            if not a or len(a)>25: break
            a=fs(a,rng.randrange(1,5))
        if not a or len(a)>34: continue
        n=rng.randint(1,3)
        path(a,n,n+rng.randrange(2),80)
    for _ in range(500):
        a=word(rng.randrange(5,10))
        for __ in range(rng.randrange(2,14)):
            if not a or len(a)>85: break
            if a[-1][0]>2: a=fs(a,rng.randint(2,8))
            else:
                a=fs(a,1)
                if a and a[-1][1]:
                    a=a[:len(a)-rng.randrange(min(4,len(a)))]
        if a: account(a[-1])
    print(dict(stats),"elapsed %.3f s"%(perf_counter()-start))

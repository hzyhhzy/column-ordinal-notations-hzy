"""Exact size checks by the literal FS rule and an independent head recurrence."""
from collections import Counter
from math import comb
from random import Random
from time import perf_counter
from zwh import fs

rng=Random(3933873)
stats=Counter()
clock=perf_counter()


def cap():
    if perf_counter()-clock>30 or stats['trees']>450000 or stats['heads']>43000:
        raise TimeoutError('bounded length tests')


def marks(W):
    return [j==len(f) for j,(_,i,f) in enumerate(W)]


def chain(t):
    while t[0]>1:
        h,W=t
        yield h,marks(W),0
        if not W: break
        t,i,f=W[-1]
        g,V=t
        if i>=0 and f[i]==i==len(V[i][2]):
            yield g,marks(V)+[False]*len(W),1


def totals(t,n):
    def tree(h,flags):
        cap()
        stats['trees']+=1
        if h==2: return 1,1+len(flags)
        p=v=1
        for j in range(n):
            a,b=tree(h-1,flags)
            p+=a
            v+=b
            if 0<j<n-1 and flags[j-1]:
                a,b=tree(h-1,flags+[0]*(len(flags)+1))
                p+=a
                v+=b
            flags=flags+[1]
        return p,v
    p=v=0
    for h,flags,extra in chain(t):
        k,l=tree(h,flags)
        p+=k
        v+=l
    return p,v*n-p


def multiplier(t):
    h,W=t
    if not W: return 1
    D=W[0][0][0]
    count=len(set(len(f) for u,i,f in W if u[0]==D))
    u=t
    seq=[]
    while u[1]:
        u,i,f=u[1][-1]
        seq.append(len(f))
        if u[0]==D:
            bit=int(i>=0 and f[i]==i==len(u[1][i][2]))
            break
    assert seq==sorted(set(len(f) for z,r,f in W),reverse=True)[:len(seq)]
    return int(h==D)+count+max(0,count-2)+bit


def observe(a,n):
    x=a[-1]
    w=len(a)
    p,b=totals(x,n)
    assert multiplier(x)==sum(h==max([x[0]]+[u[0] for u,i,f in x[1]])
                              for h,F,k in chain(x))
    if p>350: return
    y=x
    for _ in range(p):
        cap()
        if len(y[1])>70: return
        assert y[0]>1
        children=fs([y],n)
        w+=len(children)-1
        y=children[-1]
        stats['heads']+=1
    assert y[0]==1 and w==len(a)+b
    stats['first_one']+=1


def repeat(a):
    h,W=a[-1]
    L=len(W)
    for m in (1,2,3,4,5):
        c=max(0,m-2)
        p=sum((marks(W)+[True]*c)[:c])
        g=h-1
        n=max(L+2,m)
        points=[]
        for q in range(n,n+3):
            x=fs(a,q)
            T,b=totals(x[-1],m)
            points.append((T,len(x)+b))
        assert points[1][0]-points[0][0]==2*sum((m+p)**j for j in range(g-1))
        assert points[2][1]-2*points[1][1]+points[0][1]==3*m*(m+2*p)**(g-2)
        stats['diff']+=1


def diagonal(a,n):
    w=len(a)
    q=a
    r=mu=0
    while q and (q[-1][0]==1 or q[-1][0]==2 and q[-1][1]):
        cap()
        mu+=0 if q[-1][0]==1 else 1+len(q[-1][1])
        q=fs(q,1)
        r+=1
        if len(q)>180: raise OverflowError()
    if not q: answer=0
    elif q[-1][0]==2:
        answer=w+n*mu if n>r else w-r+n*mu
    else:
        h,W=q[-1]
        d=h-2
        k=n-r-d
        if k<0 or k>2*(n-2-len(W)): return
        l,e=divmod(k,2)
        L=len(W)+d*(n-1)
        answer=w-n+n*(mu+d+l*(3*L+1)-3*comb(l,2)+e*(L-l+1))
    if n<r: return
    for _ in range(n):
        cap()
        if len(a)>5000 or a and len(a[-1][1])>80: return
        a=fs(a,n)
    assert len(a)==answer
    stats['diagonal']+=1


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O.")
    for n in range(1,14):
        a=None
        for _ in range(n): a=fs(a,n)
        assert len(a)==1+n*(n-1)**2
        if n>=3:
            assert len(fs(a,n))==n*(n-1)*(3*n-5)
        stats['top']+=1
    for _ in range(165):
        a=fs(None,rng.randint(3,5))
        for j in range(rng.randint(0,6)):
            if not a or len(a)>15: break
            a=fs(a,rng.randint(1,3))
        if not a or len(a)>25: continue
        if a[-1][0]>=2:
            observe(a,rng.randint(1,4))
            if a[-1][0]>2: repeat(a)
        diagonal(a,rng.randint(5,12))
    print(dict(stats),"elapsed %.3f s"%(perf_counter()-clock))

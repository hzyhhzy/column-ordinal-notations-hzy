"""ZW-Delta0 vs Delta1, replay the spacing of multiples and common branches."""
import zw_delta0 as old,zw_delta1 as new
from multiples import compact,parse_compact,polynomial,seed
from check_omega import read
from itertools import combinations_with_replacement
import time,random
from collections import Counter

def roots(r):
    w=seed(r+2)+list(range(r+2,1,-1))
    tail=list(range(r+2,2,-1))
    for R in [old,new]:
        a=R.fs(None,r+3)
        for _ in range(r):a=R.fs(a,2)
        x=R.fs(a,1)
        u=R.fs(a,2)
        assert R.key(x)[1]==w and R.key(u)[1]==w+[3]
        assert all(i==-1 for _,i,f in x[-1][1])
        assert len(x[-1][1])==r
        q=tail if R==old else []
        for n in range(1,8):
            t=R.fs(u,n)
            assert R.key(t)[1]==w+([2]+q)*n
            for _ in q:t=R.fs(t,0)
            assert R.key(t)[1]==w+([2]+q)*(n-1)+[2]
        if r>=2:
            v=polynomial(r+3,[r-1])
            assert len(v)==len(w)
            b=read(v+[r+1],R)
            m=R.key(R.fs(b,2))[1]
            assert m==v+([r,r+3]*2 if R==old else [r]*2)
        if r<=3:print(R.__name__,r,'P',w,'first two blocks',R.key(R.fs(u,2))[1])

def polys():
    n=0
    for k in range(1,8):
        for t in combinations_with_replacement(range(9),k):
            h=3+n%9
            e=list(reversed(t))
            s=compact(h,e)
            assert parse_compact(h,s)==e
            nz=k-e.count(0)
            excess=0 if nz<=1 else nz-2-int(e[-1]==0)
            assert len(polynomial(h,e))-len(s)==excess,(h,e,s)
            b=read(s,new)
            assert new.key(b)[1]==s
            if e==[0]:
                n+=1
                continue
            value=[0,0]
            levels={}
            for i,(g,W,p) in enumerate(b[h+1:],h+1):
                if g==1:continue
                if g==h:
                    assert not W and p==-1
                    j=0
                else:
                    assert g==2
                    if W:
                        assert p==-1 and len(W)==1 and W[0][1]==-1 and b[W[0][0]]==(h,(),-1)
                        j=1
                    else:
                        assert p>=0
                        j=1+levels[p]
                while value and value[-1]<j:value.pop()
                value.append(j);levels[i]=j
            assert value==e and b[-1][0]!=1
            n+=1
    print('relative polynomials',n)

def simulate():
    stats=Counter()
    rng=random.Random(351074)
    for _ in range(2500):
        h=rng.randint(4,13)
        u,v=old.fs(None,h),new.fs(None,h)
        for j in range(24):
            if not v or len(v)>120:break
            assert old.key(u)==new.key(v)
            for k,(a,b) in enumerate(zip(u,v)):
                if a==b:continue
                assert a[0]==b[0]==2 and a[2]==b[2]>=0
                assert not b[1] and a[1]
                assert u[a[2]][:2]==a[:2]
                assert not any(c>=0 and f[c]==c for _,c,f in a[1])
            stats['aligned words']+=1
            if u[-1]!=v[-1]:
                # Selecting any other child would leave a dominating copy.
                s=u[-1][2]
                t=old.fs(u,2)
                assert t[len(u)-1]==u[s]
                u=t[:len(u)]
                v=new.fs(v,1)
                stats['compressed return']+=1
            else:
                n=rng.choice([1,1,2,2,3,4,6,10])
                if v[-1][0]==2 and len(v[-1][1])+1>16:n=1
                u=old.fs(u,n);v=new.fs(v,n)
                assert len(u)==len(v)
                if u and rng.random()<0.19:
                    k=rng.randint(max(1,len(u)-8),len(u))
                    u=u[:k];v=v[:k]
    print(dict(stats))

if __name__=='__main__':
    t0=time.monotonic()
    for r in range(1,24):roots(r)
    polys()
    simulate()
    print('OK',round(time.monotonic()-t0,3),'s')

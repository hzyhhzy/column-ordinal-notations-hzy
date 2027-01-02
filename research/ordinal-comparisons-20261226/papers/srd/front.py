"""Frontiers of external positive edges. See fronts.md."""
import sys
from collections import Counter
from random import Random
from birth import init,high_case,root
from grade import ancestors
from fan import trace
from check_y import linked
import packets as p

rng=Random(482733)
stats=Counter()


def data(G):
    rows=[]
    for y,(P,H) in enumerate(G):
        row=[1+int(H is not None)]
        for q in range(len(P)-1,-1,-1):
            row.append(row[-1]+rows[P[q]][q])
        rows.append(row[::-1])
    return rows


def forward(G,K,F):
    for x in F:
        P,H=G[x];k=K[x]
        assert H is None and k<=len(P)
        for q,y in enumerate(P[1:],1):
            if q<k:
                assert K[y]>q or (K[y]==q and F[y] is None)
                stats["low"]+=1
            if q>=k or (len(P)>k and q==k-1):
                assert K[y]==k and F[x]==F[y] and F[x] is not None
                assert root(G,x,k)==root(G,y,k)
                stats["same"]+=1
    for y,(P,H) in enumerate(G):
        for q,x in enumerate(P[1:],1):
            for j in ancestors(G,y,q-1):
                if j<=x:break
                assert linked(G,x,j,q),(y,q,x,j)
                stats['crossed']+=1


def one(G,R,l,y):
    w=[];ys=[]
    for q in range(1,len(G[y][0])):
        z=next((x for x in ancestors(G,y,q) if x<l),None)
        if z is None:break
        assert linked(G,z,y,1)
        w.append(R[z][1]);ys.append(z)
    if w:
        assert 0<len(w)<=w[0] and all(a>=b for a,b in zip(w,w[1:]))
    return tuple(w),ys


def profile(G,R,l,r):
    return max(one(G,R,l,y)[0] for y in range(l,r))


def move(T,n):
    S,K=T;G,F,L,B=S
    t=len(G)-1;P,H=G[t]
    c,out,v,q=p.info(S,n)
    U=p.move(S,n);W=U.G
    J=trace(G,K,n)
    stats["moves"]+=1
    forward(W,J,U.F)
    if not B:return U,J
    R,D=data(G),data(W)
    i=n if v is not False else 0
    for a in out:
        if not i:continue
        before=profile(G,R,a.l,a.r)
        after=max(profile(W,D,h.l,h.r) for h in U.B[:i])
        if len(P)==2 or (n==1 and P[1]<a.l):
            assert after<before,(G,K,B,U.B,a,before,after)
            stats["drop"]+=1
            if len(P)>2:stats["other_row"]+=1
        else:
            stats["seam"]+=1
            if after>=before:stats["nondecrease"]+=1
    for h in B:
        l,r=h[:2]
        old=profile(G,R,l,r)
        if r<=t or l<t or (c>=0 and (l<=c or v is not False)):
            a=U.B[i];i+=1
            assert a.l==l
            new=profile(W,D,a.l,a.r)
            assert new<=old,(T,n,h,a,old,new)
            stats["same_address"]+=1
        if c<0 or l<c or (l==c and r>t):continue
        for j in range(1,n+1):
            end=len(W) if r>t and v is not False else min(t,r)+j*(t-c)
            if l+j*(t-c)>=end:continue
            a=U.B[i];i+=1
            assert a.l==l+j*(t-c) and a.r==end
            new=profile(W,D,a.l,a.r)
            if H is None and len(P)<=2:
                assert new<=old,(T,n,h,a,old,new)
                stats["low_move"]+=1
            elif new>old:
                stats["high_gain" if H is not None else "ordinary_gain"]+=1
    assert i==len(U.B)
    return U,J


def trim(T,w):
    S,K=T
    return p.clip(S,w),K[:w]


def survey(N):
    case=high_case()
    for i in range(N):
        T=case if i%7==0 else init(rng.randint(1,6))
        for j in range(42):
            m=len(T[1])
            if m<=4:break
            if rng.random()<.07 or m>61:T=trim(T,rng.randint(max(4,m//2),m))
            else:
                n=rng.choice([0,1,1,1,1,2])
                T=move(T,n)
                if len(T[1])>m:
                    v=rng.random()
                    if v<.9 or len(T[1])>68:T=trim(T,m if v<.61 else rng.randint(m,min(m+8,len(T[1]))))
    print(dict(stats))


if __name__=="__main__":
    if not __debug__:raise RuntimeError("run without -O")
    survey(int(sys.argv[1]) if len(sys.argv)>1 else 100)

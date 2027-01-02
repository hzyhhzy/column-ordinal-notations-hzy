"""Finite checks for anchors.md. No ordinal ranks are computed."""
from collections import Counter
from itertools import combinations
from random import Random
import sys
from check import prepare,strict,moves,seed

rng=Random(681713)
stats=Counter()


def initial(b,s):
    t=seed(b+s+1)
    for j in range(len(t)):
        for i in range(j):
            t[i][j]=0 if i<b else b+int(i>b)
    return t


def embed(A,M,f):
    assert len(f)==len(A) and all(x<y for x,y in zip(f,f[1:]))
    for x,y in combinations(range(len(A)),2):
        v=A[x][y]
        assert v==0 or M[f[x]][f[y]]>f[v-1],(x,y,v,f,M[f[x]][f[y]])
    stats['maps']+=1


def short(b,n):
    # beta_{b-2} <= J(T_{b+1,2}); b is the *smaller* active index.
    u=b+1
    M=initial(u,2)
    M,_=prepare(M,u,u+1,u-1)
    # endpoints u+2, u+3 both to the right of the moved pivot u+1.
    for i in range(max(0,n-2)):
        M,_=prepare(M,u+2+i,u+3+i,u+1)
    f=list(range(b))+[u]+list(range(u+2,u+2+n))
    embed(initial(b,n),M,f)
    stats['short']+=1


def upto(M,b,zone):
    # All physical positions before the first z, connected to every main point.
    z,main=zone
    return [a for a in range(b,z) if all(M[a][x] for x in main)]


def common(M,b,Z):
    paths=[upto(M,b,z) for z in Z]
    s=sorted(set.intersection(*(set(w) for w in paths)))
    for t in paths:assert s==t[:len(s)]
    for i in range(len(Z)-1):
        ss=sorted(set(paths[i])&set(paths[i+1]))
        assert ss==paths[i][:len(ss)]==paths[i+1][:len(ss)]
    if len(Z)>1:
        assert len(s)==min(len(set(l)&set(r)) for l,r in zip(paths,paths[1:]))
    return s


def comp(M,b,s):
    # Virtual handles 1..b-1 are isolated. The first genuine handle is b or later.
    f=list(range(1,b))+s
    A=seed(len(f))
    for x,y in combinations(range(len(f)),2):
        A[x][y]=sum(v<M[f[x]][f[y]] for v in f[:x])
    strict(A)
    embed(A,M,f)
    return A,f


def lift(M,b,Z,choose=None):
    s=common(M,b,Z)
    A,f=comp(M,b,s)
    opts=list(moves(A))
    if not opts:return M,Z
    c,t,p=choose if choose else rng.choice(opts)
    assert c>=b-1 and f[p]>=1
    W,F=prepare(M,f[c],f[t],f[p])
    V,_=prepare(A,c,t,p)
    R=[(F(z),[F(x) for x in m]) for z,m in Z]
    v=common(W,b,R)
    A1,g=comp(W,b,v)
    # Conceptual left part, inserted interval, and transported old part.
    h=f[:t]+[F(x) for x in f[c:]]
    embed(V,W,h)
    assert all(x in g for x in h)
    embed(V,A1,[g.index(x) for x in h])
    stats['raised']+=1
    stats['base']+=p==0
    stats['dynamic']+=p>=b-1
    stats['nonconsecutive']+=f[t]-f[c]>t-c
    return W,R


def plant(b,n):
    M=initial(b,n+7)
    # Retain E0 from every inserted anchor.
    W,F=prepare(M,b,b+n,1)
    Z=[(F(b),[F(b+i) for i in range(1,6)])]
    S=common(W,b,Z)
    assert S==list(range(b,b+n))
    A,_=comp(W,b,S)
    assert A==initial(b-1,n-1)
    stats['initial']+=1
    return W,Z


def branch(M,b,Z):
    # A fresh child is the old short version. Transport prior zones as a unit.
    P=common(M,b,Z)
    if not P:return M,Z
    a=rng.choice(P)
    i=P.index(a)
    z,U=Z[-1]
    assert a<z and len(U)>1
    W,F=prepare(M,a,U[-1],0)
    R=[(F(y),[F(x) for x in T]) for y,T in Z]
    R.append((z,U[:-1]))
    for (z0,m0),(z1,m1) in zip(Z,R):
        p0=upto(M,b,(z0,m0))
        p1=upto(W,b,(z1,m1))
        assert all(F(x) in p1 for x in p0)
    Q=common(W,b,R)
    assert P[:i]==Q[:i] and a not in Q
    stats['nested']+=1
    stats['depth']=max(stats['depth'],len(R))
    return W,R


def run(N):
    for b in range(2,8):
        for n in range(1,15):short(b,n)
    for j in range(N):
        b=rng.randint(3,8)
        M,Z=plant(b,rng.randint(3,10))
        # Give the virtual table a gap, without changing any of its old edges.
        if j%2==0:
            x=b+1
            M,F=prepare(M,x,x+1,0)
            Z=[(F(z),[F(y) for y in m]) for z,m in Z]
        for k in range(9):
            if len(M)>100:break
            if k in (1,3,6) and len(Z[-1][1])>=2:
                M,Z=branch(M,b,Z)
            else:
                M,Z=lift(M,b,Z)
            if len(M)<52:strict(M)
    print(dict(stats))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    run(int(sys.argv[1]) if len(sys.argv)>1 else 70)

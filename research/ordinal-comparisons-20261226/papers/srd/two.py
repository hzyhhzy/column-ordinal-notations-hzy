"""Check the ordinal-free depth assignment for theta_8 and every later cut."""
from collections import Counter
from random import Random
import sys
import packets as p
from check_y import START,step,counts
from cold import stack
from grade import owners

rng=Random(13821419)
stats=Counter()
rawinfo=p.info
T8=START[:-1]+[(START[-1][0],None)]
assert counts(T8)==[1,3,4,2,5,8,10,4,9,14,17,8]


def start(m):
    G=step(T8,m-1)
    S=p.State(G,{i:None for i in range(3,len(G),4)},
              [0]*3+sum(([i]*4 for i in range(m+1)),[]),[])
    assert len(G)==7+4*m
    return S


def depth(S,n):
    G,F,L,B=S
    M=rawinfo(S,n)
    assert M is not None
    c,through,v,k=M
    if v is False:return M
    assert len(G[-1][0])==2 and F[c] is None
    assert (len(G[c][0])==1)==(L[c]==0)
    assert all(L[c]<u.k for u in through)
    if through:
        stats["via"]+=1
        stats["through"]=max(stats["through"],len(through))
    stats["created"]+=n
    return c,through,v,L[c]


def audit(S,m):
    G,F,L,B=S
    assert all(0<=l<=m for l in L)
    stats["states"]+=1
    for g,D in F.items():
        if D is not None:
            if D!=-1:
                assert F[D] is None and L[D]+1==L[g]
            continue
        P,H=G[g]
        assert len(P)==1+int(L[g]>0) and H is None
        if L[g]:assert F[P[1]] is None and L[P[1]]+1==L[g]
    for y,(P,H) in enumerate(G):
        if not P:continue
        for v in stack(G,y):
            if F[G[v][1]] is None:continue
            for i,x in enumerate(P[1:],1):
                if x<v:
                    assert i==1 and F[x] is None
                    stats["outer"]+=1
        for l,r,v,k in B:
            if not l<=y<r:continue
            assert 0<=k<=m
            assert all(x>=l or not G[x][0] for x in owners(G,y))
            for i,x in enumerate(P[1:],1):
                if x<l:
                    assert i==1 and F[x] is None and L[x]<k
                    stats["exit"]+=1
    return S


def descend(m,n):
    S=start(m)
    for j in range(m):
        # Open e and leave the new root. Its first parent still points back.
        S=p.clip(p.move(S,n),len(S.G))
        audit(S,m)
        assert S.G[-1][0][-1]==3+4*(m-j-1)
        S=p.clip(p.move(S,n),len(S.G)+3)
        audit(S,m)
    return S


def check(batch):
    p.wide=p.inside=True
    p.allow_external=True
    p.info=depth
    try:
        for m in range(1,14):
            for n in [1,2,4]:
                S=descend(m,n)
                assert max((b.k for b in S.B),default=0)<=m
        for i in range(batch):
            m=rng.randrange(1,9)
            S=start(m)
            for _ in range(45):
                audit(S,m)
                L=len(S.G)
                if L<=3:break
                n=rng.choice([0,1,1,1,2,3]) if L<65 else 0
                S=p.move(S,n)
                if len(S.G)>L and rng.random()<.87:
                    h=L if rng.random()<.55 else min(len(S.G),L+rng.randrange(1,13))
                    S=p.clip(S,h)
                if len(S.G)>62 or (len(S.G)>4 and rng.random()<.11):
                    S=p.clip(S,rng.randrange(4,len(S.G)))
    finally:
        p.info=rawinfo
    print(dict(stats))
    print(dict(p.stats))


if __name__=="__main__":
    check(int(sys.argv[1]) if len(sys.argv)>1 else 800)

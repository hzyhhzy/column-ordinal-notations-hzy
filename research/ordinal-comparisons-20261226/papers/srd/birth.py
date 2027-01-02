"""Origin-height bound and the layers left by cross-V copies (birth.md)."""
import sys
from collections import Counter
from random import Random
import packets as p
import packet_owners as po
from fan import trace
from check_y import linked
from grade import owners
from cold import stack

rng=Random(114843)
stats=Counter()


def init(n):
    S=p.begin(n)
    return S,[0 if i<3 else 1+(i-3)//4 for i in range(len(S.G))]


def root(G,x,k):
    while len(G[x][0])>k:
        x=G[x][0][k]
    assert len(G[x][0])==k
    return x


def audit(T):
    S,K=T
    G,F,L,B=S
    assert len(G)==len(K)
    stats['states']+=1
    views=po.view(G,B)
    for x,D in F.items():
        k=K[x]
        P,H=G[x]
        assert k>=1 and H is None and len(P)>=k
        if D is None:
            assert len(P)==k
        else:
            r=root(G,x,k)
            assert D<r<=x and K[r]==k and F[r]==D
            if D>=0:assert linked(G,D,r,1)
            stats['roots']+=1
            stats['gained']=max(stats['gained'],len(P)-k)
            if r<x:stats['raised']+=1
    for y,(P,H) in enumerate(G):
        X=[x for x in owners(G,y) if G[x][0] and F[x] is not None]
        if X:
            keys={(K[x],F[x],root(G,x,K[x])) for x in X}
            if y in F:
                assert F[y] is not None
                keys.add((K[y],F[y],root(G,y,K[y])))
            assert len(keys)==1,(X,K,F,G)
            k,D,r=next(iter(keys))
            assert root(G,y,k)==r>D
            stats['hot']+=1
            stats['owners']=max(stats['owners'],len(X))
        for v in stack(G,y):
            g=G[v][1]
            if F[g] is None or views[y]!=views[v]:continue
            k=K[g]
            a=y if H is None else H
            assert a>v and a in F and F[a]==F[g] and K[a]==k==K[y]
            assert root(G,y,k)>v
            assert all(x>v for x in X)
            assert all(q<k and x<=F[g] for q,x in enumerate(P) if q and x<=v)
            stats['local']+=1
    return T


def move(T,n):
    S,K=T
    G,F,L,B=S
    t=len(G)-1
    P,H=G[t]
    if n and H is None and len(P)>1:
        c=P[-1];piv=len(P)-1
        V=[v for v in stack(G,t) if v>c and F[G[v][1]] is not None]
        if any(v>=po.view(G,B)[t] for v in V):
            for v in V:
                if v>=po.view(G,B)[t]:
                    k=K[G[v][1]]
                    assert piv+1==k
                    assert F[t]==F[G[v][1]] and K[t]==k
                    assert not any(G[x][0] for x in owners(G,t))
                    stats['primary']+=1
                    stats['p'+str(piv)]+=1
        elif V:stats['other']+=1
    U=p.move(S,n)
    if U is None:
        # The partition itself has no ordinal caps.
        raise AssertionError('raise the test cap')
    return audit((U,trace(G,K,n)))


def trim(T,m):
    return audit((p.clip(T[0],m),T[1][:m]))


def high_case():
    T=init(1)
    for _ in range(5):T=trim(move(T,1),15)
    T=trim(move(T,2),18)
    for _ in range(6):T=trim(move(T,1),18)
    for l in (21,21,22):T=trim(move(T,1),l)
    for _ in range(82):T=trim(move(T,1),22)
    T=trim(move(T,1),23)
    return move(T,3)


def tall(n,m):
    S,K=init(n)
    t=len(K)-1
    T=trim(move((S,K),1),t+2)
    # Use a cut at V after exposing its bottom edge.
    for _ in range(1200):
        if T[0].G[-1]==((t-1,),None):break
        T=trim(move(T,1),t+2)
    else:raise AssertionError
    T=trim(move(T,1),t+2)
    W=move(T,m)
    assert W[0].G[-2][1] is not None
    return W


def run(rounds):
    C=high_case()
    for n in (0,1):tall(n,13)
    for i in range(rounds):
        T=C if i%8==0 else init(rng.randrange(6))
        for _ in range(35):
            w=len(T[1])
            if w<=3:break
            n=rng.choice([0,1,1,1,1,2]) if w<53 else 0
            T=move(T,n)
            h=len(T[1])
            if h>w and (rng.random()<.76 or h>60):
                k=w if rng.random()<.46 else rng.randint(w,min(w+8,h))
                T=trim(T,k)
            if len(T[1])>7 and rng.random()<.09:
                T=trim(T,rng.randrange(6,len(T[1])))
    print(dict(stats))


if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    run(int(sys.argv[1]) if len(sys.argv)>1 else 80)

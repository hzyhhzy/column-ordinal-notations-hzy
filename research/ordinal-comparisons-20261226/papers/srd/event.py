"""Exact local projection at an arbitrary-history family-2 first tip."""
from __future__ import annotations
from collections import Counter
from random import Random
from check_y import step, START
from fan import blocked, trace, tip, family
from cold import second

rng=Random(194208)
stats=Counter()


def project(G,L,u):
    assert L[u]==2 and tip(G,u)
    z=[]
    roots=set()
    live=False
    for i in range(u+1,len(G)):
        P,H=G[i]
        if not P or P[0]<u:
            break
        if P[0]==u:
            if H is None:
                break
            roots.add(i)
            live=True
        elif P[0] in roots:
            live=len(P)==1
        if live:
            z.append(i)
    locations={i:k for k,i in enumerate(z)}
    Z=[]; F=[]
    for i in z:
        P,H=G[i]
        if i in roots:
            Z.append(((),None))
        else:
            Z.append((tuple(locations[x] for x in P),
                      None if H is None else locations[H]))
        F.append(L[i])
    return Z,F,z


def depth(G,L):
    counts = [0]*len(G)
    for i,(P,H) in enumerate(G):
        if P:
            p=P[0]
            counts[i]=counts[p]+(len(P)==1 and L[p]==2 and second(G,p))
    return max(counts,default=0)


def advance(G,L,k):
    d=depth(G,L)
    H=step(G,k)
    W=trace(G,L,k)
    stats['steps']+=1
    stats['depth']=max(stats['depth'],d)
    if k and blocked(G,L):
        stats['X']+=1
        return H,W
    assert depth(H,W)<=d
    t=len(G)-1
    P,h=G[t]
    c=h if h is not None else P[-1] if P else t
    for i in range(t):
        if L[i]!=2 or not tip(G,i):
            continue
        a,b,z=project(G,L,i)
        if a and depth(a,b):
            assert depth(a,b)<d
        if z and z[-1]==t:
            assert not (k and blocked(a,b))
            expected=step(a,k)
            expectedL=trace(a,b,k)
            stats['local_step']+=1
        else:
            expected=a
            expectedL=b
        for j in range(1+(k if i>=c else 0)):
            oldborn=i+j*(t-c)
            p,q,_=project(H,W,oldborn)
            assert p==expected and q==expectedL
            stats['matches']+=1
    return H,W


def run():
    for n in range(4):
        for trial in range(32):
            G=step(START,n)
            L=family(G)
            # Bias toward the ordinary (V,R) entry by same-width D.
            if trial%2==0:
                for _ in range(2 if n else 1):
                    old=len(G)
                    G,L=advance(G,L,1)
                    G,L=G[:old],L[:old]
            for _ in range(70):
                if not G:
                    break
                k=0 if len(G)>70 or rng.random()<0.31 else rng.randint(1,3)
                G,L=advance(G,L,k)
    # Build one, two and more nested copies by repeated entry and a
    # return to a copied family-2 dormant arm inside the first block.
    n=4
    G=step(START,n)
    L=family(G)
    for h in range(n+1):
        for _ in range(200):
            if blocked(G,L):
                break
            old=len(G)
            G,L=advance(G,L,1)
            G,L=G[:old],L[:old]
        assert blocked(G,L)
        G,L=advance(G,L,1)
        assert depth(G,L)==h+1
        # Delete the last copied root and its two tips, exposing an
        # earlier dormant arm if any.
        for _ in range(3):
            G,L=advance(G,L,0)
    assert stats['X'] and stats['local_step']


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
    print(dict(stats))

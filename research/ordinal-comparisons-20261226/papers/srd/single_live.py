"""Check the distinction between a last discharge and one leaving a live sibling."""
from __future__ import annotations

from collections import Counter
from random import Random

from check_y import START, step
from fan import blocked, family, trace, tip
from cold import second

stats=Counter()
rng=Random(184723)


def costly(G,L):
    if not blocked(G,L):
        return False
    v=G[-1][0][0]
    return any(len(P)>=2 and P[0]==v for P,H in G[v+1:-1])


def inspect(G,L):
    stats['visits']+=1
    us={}
    for i in range(len(G)):
        if L[i]==2 and tip(G,i):
            us.setdefault(G[i][1],[]).append(i)
    for g in us:
        for u in us[g]:
            children=[j for j in range(u+1,len(G)) if G[j][0] and G[j][0][0]==u]
            vs=[j for j in children if second(G,j)]
            if any(P and P[0] in vs and len(P)>=2 for P,H in G[u+1:]):
                assert us[g]==[u] and children==vs and len(vs)==1
                stats['live']+=1
            elif len(vs)>=2:
                stats['closed_multiple']+=1


def advance(G,L,n):
    if n and costly(G,L):
        raise ValueError("live sibling")
    stats['accepted']+=int(n>0 and blocked(G,L))
    Q=step(G,n)
    W=trace(G,L,n)
    inspect(Q,W)
    return Q,W


def reduce_to(G,L,p):
    for _ in range(100):
        if G[-1]==(p,None):
            return G,L
        length=len(G)
        G,L=advance(G,L,1)
        G,L=G[:length],L[:length]
        inspect(G,L)
    raise AssertionError("The specified exposure did not occur")


def demo():
    G=step(START,0)
    L=family(G)
    G,L=advance(G,L,1)
    G,L=advance(G,L,0)
    G,L=advance(G,L,1)
    G,L=reduce_to(G,L,(10,3))
    G,L=advance(G,L,1)
    G,L=G[:12],L[:12]
    assert G[-1]==((10,),None)
    G,L=advance(G,L,1)
    assert G[10]==G[-1]==((9,3),None)
    assert costly(G,L)
    stats['specific_refusal']+=1


def run():
    demo()
    for n in range(4):
        for _ in range(30):
            G=step(START,n)
            L=family(G)
            if n<2:
                v=len(G)-2
                G,L=reduce_to(G,L,(v,3))
                assert blocked(G,L) and not costly(G,L)
                G,L=advance(G,L,1)
                while len(G)>v+2:
                    G,L=advance(G,L,0)
                G,L=advance(G,L,3)
            for _ in range(48):
                if not G:
                    break
                k=0 if len(G)>55 or costly(G,L) or rng.random()<0.37 else rng.randint(1,2)
                G,L=advance(G,L,k)
    assert stats["closed_multiple"] and stats["accepted"]


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    run()
    print(dict(stats))

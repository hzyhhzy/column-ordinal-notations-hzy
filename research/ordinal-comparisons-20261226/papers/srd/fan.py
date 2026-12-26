"""Check restricted descent, cold fan transport and the height-one boundary."""
from __future__ import annotations
from collections import Counter
from random import Random

from check_y import step, linked, counts
from cold import start, second, advance

rng = Random(1957923)
stats = Counter()


def family(G):
    return [0,0,0] + [1]*4 + [2]*(len(G)-7)


def tip(G,u):
    P,g = G[u]
    return g is not None and P[0] == g


def blocked(G,L):
    P,H = G[-1]
    return (H is None and len(P)==2 and second(G,P[0]) and
            L[P[0]]==2 and len(G[P[1]][0])==1)


def trace(G,L,n):
    t=len(G)-1
    P,H=G[t]
    w=L[:-1]
    if n and P:
        c=H if H is not None else P[-1]
        w+=L[c:t]*n
    return w


def segment(G,u):
    out = []
    for x in range(u+1,len(G)):
        P,H = G[x]
        if not P or P[0] < u:
            break
        if P[0] == u:
            if H is None:
                break
            assert second(G,x)
            out.append(((),None))
        else:
            def shift(i):
                assert i>u
                return i-u-1
            out.append((tuple(shift(i) for i in P),
                        H if H is None else shift(H)))
    return out


def inspect(G,L,strict=True):
    assert len(G)==len(L)
    stats['states'] += 1
    ranks={}
    heads={}
    for i,(P,H) in enumerate(G):
        if len(P)==1 and H is None and L[i]==1:
            for j in range(i+1,len(G)):
                if not linked(G,i,j,0):
                    break
                assert all(c>=i for c in G[j][0][1:])
                stats['positive_boundary'] += 1
        if not tip(G,i):
            continue
        heads[i]=H
        if L[i]==1:
            # A dormant e has P1=g; before it is opened use a placeholder.
            if i+2<len(G) and G[i+2]==((i+1,H), None):
                ranks[i]=None
            else:
                body=segment(G,i)
                ranks[i]=tuple(counts(body))
        elif L[i]==2:
            v_count=sum(1 for j in range(i+1,len(G)) if
                        G[j][1]==H and G[j][0][0]==i)
            if strict:
                assert v_count<=1
            ranks[i]=v_count
        else:
            ranks[i]=0
    if strict:
        for g in set(heads.values()):
            seq=[ranks[i] for i in sorted(heads) if heads[i]==g]
            if None not in seq:
                assert all(a>=b for a,b in zip(seq,seq[1:]))
    return ranks


def run():
    # Include unrestricted histories in the height-one boundary checks.
    for n in range(4):
        G0,F0=start(n)
        for rep in range(24):
            G,F,L=G0,F0,family(G0)
            strict=rep%2==0
            for _ in range(40):
                if len(G)<3:
                    break
                before=inspect(G,L,strict)
                i=len(G)-1
                P,H=G[i]
                k=0 if len(G)>55 or rng.random()<0.39 else rng.randint(1,3)
                if k and blocked(G,L):
                    stats['blocked_admissible' if not strict else 'blocked_ignored']+=1
                    if strict:
                        k=0
                W=trace(G,L,k)
                A,E=advance(G,F,k)
                after=inspect(A,W,strict)
                if strict and k and second(G,i):
                    u=P[0]
                    if before[u] is not None:
                        assert after[u]<before[u]
                        stats['fan_drop']+=1
                if strict and k and P and H is None and len(P)==1:
                    stats['ordinary_bottom'] += 1
                G,F,L=A,E,W
    # Explicitly open a nested height-one fan and contract its innermost V.
    for n in range(1,8):
        G,F=start(0)
        G,F,L=G[:7],{3:None},[0,0,0,1,1,1,1]
        W=trace(G,L,n)
        G,F=advance(G,F,n)
        before=inspect(G,W)
        u=4
        assert second(G,len(G)-1)
        Z=trace(G,W,2)
        G,F=advance(G,F,2)
        after=inspect(G,Z)
        assert after[u]<before[u]
        stats['nested_drop']+=1
        # Re-open the original shape, delete the last two tips and then
        # copy V at its direct height-one child. This may duplicate V.
        G,F=start(0)
        G,F,L=G[:7],{3:None},[0,0,0,1,1,1,1]
        for m in (n,0,0):
            W=trace(G,L,m)
            G,F=advance(G,F,m)
            L=W
        assert second(G,G[-1][0][0]) and len(G[-1][0])==1
        before=inspect(G,L)
        W=trace(G,L,3)
        G,F=advance(G,F,3)
        after=inspect(G,W)
        assert after[u]<before[u]
        stats['ordinary_bottom']+=1


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    run()
    print(dict(stats))

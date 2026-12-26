"""Check the positive boundary of a second tip on descendants of A[n]."""
from __future__ import annotations
from collections import Counter
from random import Random
from check_y import START, step, linked

stats = Counter()
rng = Random(13425817)
DORMANT = None


def start(n):
    G = step(START, n)
    return G, {i: DORMANT for i in range(3, len(G), 4)}


def second(G, y):
    P, H = G[y]
    return H is not None and P[0] != H


def stack(G, x):
    out = []
    while G[x][0]:
        x = G[x][0][0]
        if second(G, x):
            out.append(x)
    return out[::-1]


def test(G, F):
    stats['states'] += 1
    stats['max_width'] = max(stats['max_width'], len(G))
    for g,a in F.items():
        if a is DORMANT:
            h = len(G[g][0])
            assert G[g+1:g+4] == [((g,) * (h+1), g),
                                ((g+1,) + (g,) * h, g), ((g+2, g), None)]
        elif a >= 0:
            assert a < g and linked(G, a, g, 1)
    for t, (P,h) in enumerate(G):
        if second(G,t):
            u = P[0]
            assert all(G[i][1] == h for i in range(u+1,t) if G[i][0][0] == u)
        L = stack(G,t)
        stats['max_depth'] = max(stats['max_depth'], len(L))
        for v in L:
            g = G[v][1]
            if F[g] is DORMANT:
                assert t == v+1
            else:
                stats['cold_descendants'] += 1
                assert not linked(G,g,t,1)
                assert all(x>v or x<=F[g] for x in P[1:])
                if P[0] == v and len(P)>1:
                    assert linked(G,P[1],g,1)
        if t in F and F[t] is not DORMANT:
            j = t
            while G[j][0]:
                j=G[j][0][0]
                g=G[j][1]
                if g in F and G[j][0][0] == g and linked(G,g,t,len(G[g][0])):
                    assert F[g] == F[t]
                    stats['nested'] += 1


def advance(G,F,n):
    F = dict(F)
    t = len(G)-1
    opening = t-3 in F and F[t-3] is DORMANT
    if opening:
        g = t-3
        F[g] = G[g][0][1] if len(G[g][0]) > 1 else -1
        stats['opened'] += 1
    P,H = G[t]
    K = step(G,n)
    W = {g:a for g,a in F.items() if g<t}
    if n and P:
        c = H if H is not None else P[-1]
        for j in range(n):
            def f(i):
                return i if i is None or i < c else i + (j+1)*(t-c)
            for g,a in F.items():
                if c <= g < t:
                    W[f(g)] = f(a)
            if H is None and len(P)>1:
                for v in stack(G,t):
                    if c < v and not opening:
                        assert c <= F[G[v][1]]
                        stats['positive_returns'] += 1
    test(K,W)
    return K,W


def run():
    for n in range(5):
        G,F = start(n)
        test(G,F)
        for _ in range(18):
            H,T = G,F
            for _ in range(47):
                if len(H) < 4:
                    break
                k = 0 if len(H)>63 or rng.random()<0.32 else rng.randrange(1,4)
                H,T=advance(H,T,k)
        # Activate the last branch, expose its second tip via the child.
        H,T=advance(G,F,1)
        for i in range(2):
            H,T=advance(H,T,0)
        t=len(H)-1
        for _ in range(200):
            if second(H,t):
                break
            H,T=advance(H,T,1)
            while len(H)>t+1:
                H,T=advance(H,T,0)
        assert second(H,t)
        H,T=advance(H,T,7)
        for _ in range(30):
            if len(H)<5:
                break
            H,T=advance(H,T,0 if len(H)>60 else rng.randrange(3))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    run()
    print(dict(stats))

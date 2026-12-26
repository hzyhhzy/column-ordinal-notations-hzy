"""Track the lost rows of a complete ordinary graph during true Y steps."""
from __future__ import annotations
from collections import Counter
from random import Random
from check_y import START, step, linked
from cold import second

stats = Counter()
rng = Random(124842)


def begin(n):
    G=step(START,n)
    L=[x==0 or x>=3 and (x-3)%4==0 for x in range(len(G))]
    return G,L,[[0]*len(G) for _ in G]


def reverse_rows(D,c,t,n):
    """Literal composition of n complete copies, retaining a temporary endpoint."""
    a = D[c][t]
    d = t-c
    for _ in range(n):
        assert D[c][t]==a
        def val(x,y):
            if y<t: return D[x][y]
            if x<c: return D[x][y-d]
            if x>=t: return D[x-d][y-d]
            return max(D[x][t], a+1, D[c][y-d])
        D=[[val(x,y) if x<y else 0 for y in range(t+d+1)] for x in range(t+d+1)]
        c,t=c+d,t+d
    return [row[:-1] for row in D[:-1]]


def advance(S,n):
    G,L,D=S
    P,H=G[-1]
    if n and P:
        c=H if H is not None else P[-1]
        L=L[:-1]+L[c:-1]*n
        D=reverse_rows(D,c,len(G)-1,n)
    else:
        L=L[:-1]
        D=[r[:-1] for r in D[:-1]]
    return step(G,n),L,D


def truncate(S,m):
    G,L,D=S
    assert 0<m<=len(G)
    return G[:m],L[:m],[r[:m] for r in D[:m]]


def ancestors(G,y,r):
    while len(G[y][0])>r:
        y=G[y][0][r]
        yield y


def owners(G,y):
    if G[y][1] is not None:
        y=G[y][1]
    out=[]
    for u in ancestors(G,y,0):
        P,g=G[u]
        if g is not None and P[0]==g and linked(G,g,y,len(G[g][0])):
            out.append(g)
    return out[::-1]


def price(G,y,r):
    hs=[len(G[g][0]) for g in owners(G,y) if len(G[g][0])<=r]
    return len(hs), r-(hs[-1] if hs else 0)+1


def hurdle(S):
    G,L,D=S
    t=len(G)-1
    if not second(G,t):
        return 0
    c=G[t][1]
    h=len(G[c][0])
    return max([0]+[D[x][y] for y in range(c+1,t)
                    if c in owners(G,y)
                    for r,x in enumerate(G[y][0]) if r>=h])


def verify(S):
    G,L,D=S
    assert len(G)==len(L)==len(D)
    stats['states']+=1
    if not G:
        return
    for y,(P,H) in enumerate(G):
        if H is not None:
            assert D[H][y]==0
            assert D[P[0]][y]==0
        if P and not L[y]:
            assert D[P[-1]][y]==0
        for r,x in enumerate(P):
            row=list(ancestors(G,y,r))
            delta=max(len(G[z][0])-r for z in row)
            assert max(D[z][y] for z in row)<=1+delta,(G,D,y,r)
            assert len(G[row[-1]][0])==r and D[row[-1]][y]<=1
            stats['rows']+=1
            stats['max_direct_distance']=max(stats['max_direct_distance'],D[x][y])
    stats['max_hurdle']=max(stats['max_hurdle'],hurdle(S))


def cover(S,n,k):
    """Check the minimum requirements for an ordinary-row cover.
    Represent finite additions to omega**2 by (omega sentinel, integer).
    """
    G,L,D=S
    T,M,F=advance(S,n)
    req={}
    def note(x,y,q):
        req[x,y]=max(req.get((x,y),(0,0)),q)
    def strong(d):
        return (10**6,k-d)
    for y,(P,H) in enumerate(G):
        for r,x in enumerate(P):
            note(x,y,price(G,y,r))
        for x in range(y):
            if D[x][y]<=k:
                note(x,y,strong(D[x][y]))
    # Compute exact transitive closure of the old requirement graph.
    for y in range(len(G)):
        for x in range(y):
            for z in range(x+1,y):
                if (x,z) in req and (z,y) in req:
                    note(x,y,min(req[x,z],req[z,y]))
    t=len(G)-1
    P,H=G[t]
    c=H if H is not None else P[-1]
    d=t-c
    pay=req[c,t]
    assert n and hurdle(S)<=k and (pay[1]>0 or pay[0]==10**6)
    for j in range(n):
        old=req.copy()
        for y in range(t,t+d+1):
            for x in range(y):
                if x<c or x>=t:
                    pair=(x if x<c else x-d,y-d)
                    if pair in old:
                        note(x,y,old[pair])
                elif (x,t) in old and (y==t or (c,y-d) in old):
                    # For a limit pay use a bound above every finite
                    # ordinary part, below omega**2.
                    cut=(pay[0],pay[1]-1) if pay[1] else (pay[0]-1,10**6)
                    q=min(old[x,t],cut)
                    if y!=t: q=min(q,old[c,y-d])
                    note(x,y,q)
        c,t=c+d,t+d
    for y,(P,H) in enumerate(T):
        for x in range(y):
            if F[x][y]<=k:
                assert req.get((x,y),(0,0))>=strong(F[x][y])
        for r,x in enumerate(P):
            assert req.get((x,y),(0,0))>=price(T,y,r),(S,n,k,y,r,price(T,y,r),req.get((x,y)))
    stats['covers']+=1


def expose(S,P):
    while S[0][-1]!=(P,None):
        S=truncate(advance(S,1),len(S[0]))
        stats['exposures']+=1
    return S


def witness(m):
    assert m>=2
    S=begin(0)
    S=expose(S,(9,3))
    S=truncate(advance(S,1),11)
    S=advance(S,1)
    assert second(S[0],10)
    S=advance(S,m)
    y=7+3*m
    x=y-3
    S=truncate(S,y+1)
    for p in range(m+1,2,-1):
        S=expose(S,(x+1,)+(x,)*p)
        S=truncate(advance(S,1),y+1+int(p==3))
        verify(S)
        assert S[2][x][y]>=m+3-p
    S=expose(S,(8,))
    S=truncate(advance(S,1),y+3)
    assert second(S[0],y+2) and S[0][y+2][1]==7
    assert S[2][x][y]>=m and hurdle(S)>=m
    verify(S)
    cover(S,1,hurdle(S))
    return S


def run():
    for m in range(2,6): witness(m)
    for n in range(4):
        for _ in range(15):
            S=begin(n)
            for _ in range(48):
                G,L,D=S
                verify(S)
                if len(G)<2: break
                m=0 if len(G)>44 or rng.random()<.34 else rng.randrange(1,3)
                if m and len(G)<29 and G[-1][0]:
                    cover(S,m,hurdle(S))
                S=advance(S,m)
        for m in range(1,6):
            S=begin(n)
            for _ in range(5):
                S=truncate(advance(S,1),len(S[0]))
                verify(S)
                if second(S[0],len(S[0])-1): break
            if not second(S[0],len(S[0])-1): continue
            S=advance(S,m)
            verify(S)
            for _ in range(100):
                if len(S[0])<2: break
                if len(S[0])<37 and S[0][-1][0]:
                    cover(S,1,hurdle(S))
                j=0 if not S[0][-1][0] or rng.random()<.31 else 1
                S=truncate(advance(S,j),len(S[0])-int(not j))
                verify(S)


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    run()
    print(dict(stats))

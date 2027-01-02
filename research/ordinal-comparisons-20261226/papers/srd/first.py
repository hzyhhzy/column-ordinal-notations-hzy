"""Check the layers, nested closures and price operations in first.md.
Purely finite checks. No ordinal rank is approximated by an integer here.
"""
from collections import Counter
from random import Random
from check_y import START, step, linked, counts
from fan import trace, tip
from cold import second
from grade import owners
from check import prepare

stat=Counter()
rng=Random(13425809)

def start(m):
    G=step(step(START,0),m)
    L=[-2]*3+[-1]*4+sum(([i]*3 for i in range(m+1)),[])
    for i in range(m+1):
        g=7+3*i
        assert G[g:g+3]==[(((g-1 if i else 3),3),None),
                          ((g,g,g),g),((g+1,g,g),g)]
    return G,L

def root1(G,y):
    while len(G[y][0])>1:
        y=G[y][0][1]
    return y

def check_layers(S):
    G,L=S
    assert len(G)==len(L)
    stat['words']+=1
    stat['width']=max(stat['width'],len(G))
    # Any pillar P that is still followed by an originally active
    # column in its bottom tree has retained its original four letters.
    for y,(P,H) in enumerate(G):
        if L[y]<0:
            continue
        r=root1(G,y)
        assert y>r+3 and len(P)>=2
        assert L[r]==-1 and G[r+1:r+4]==[
            ((r,r),r),((r+1,r),r),((r+2,r),None)]
        assert linked(G,r,y,0)
        for i,x in enumerate(P[1:],1):
            assert (i==1 and x==r) or (L[x]==L[y] and root1(G,x)==r)
        if H is not None:
            assert L[y]==L[H]
        for g in owners(G,y):
            assert L[g]==L[y]
            stat['owners']+=1
        z=y
        while z>r:
            assert G[z][0]
            z=G[z][0][0]
            if z>r and second(G,z):
                assert L[z]<L[y]
                assert all(x>z or (i==1 and x==r)
                           for i,x in enumerate(P[1:],1))
                stat['cold']+=1
        assert z==r
        stat['active']+=1

def go(S,n):
    G,L=S
    t=len(G)-1
    P,H=G[-1]
    K=step(G,n)
    J=trace(G,L,n)
    if n and H is None and L[t]>=0 and len(P)==2 and L[P[1]]<0:
        b,r=P
        assert r==root1(G,t)
        # Rebuild W_j by nesting, not by the shallow Y formula.
        expected=list(G[:-1])
        def attach(at,bottom,j):
            expected.append(((bottom,),None))
            for x in range(r+1,t):
                X,A=G[x]
                expected.append((tuple(v-r+at for v in X),
                                 A-r+at if A is not None else None))
            if j>1:
                attach(at+t-r,b-r+at,j-1)
        attach(t,b,n)
        assert K==expected
        stat['close']+=1
        stat['multiplicity']=max(stat['multiplicity'],n)
        stat['close_at_R']+=int(b==r)
        stat['close_at_V']+=int(second(G,b))
    if n and H is None and len(P)==1 and L[P[0]]>=0:
        stat['bottom_into_active']+=int(L[t]<0)
        stat['empty_root_copy']+=int(second(G,P[0]))
    if n and H is None and len(P)==1 and L[P[0]]<0 and len(G[P[0]][0])==1:
        stat['pillar_copy']+=1
    if n and H is not None and L[t]>=0:
        stat['high']+=1
        stat['second_high']+=int(second(G,t))
    if n and P and H is None and len(P)>1 and L[t]>=0 and L[P[-1]]>=0:
        x=P[-1]
        # The priced prefixes of the lower rows agree.
        for s in range(1,len(P)-1):
            def prefix(a):
                return [g for g in owners(G,a) if len(G[g][0])<=s]
            assert prefix(x)==prefix(t)
            stat['low_prefix']+=1
    check_layers((K,J))
    return K,J

def trim(S,n):
    G,L=S
    assert 0<n<=len(G)
    return G[:n],L[:n]

def expose(S,P):
    n=len(S[0])
    for i in range(counts(S[0])[-1]+1):
        if S[0][-1]==(P,None):
            check_layers(S)
            return S
        G,L=S
        S=trim((step(G,1),trace(G,L,1)),n)
        stat['literal_exposures']+=1
        if not (i & (i+1)):
            check_layers(S)
    raise RuntimeError('exposure')

def hard(m):
    S=trim(start(1),12)
    S=trim(go(expose(S,(9,)),1),12)
    S=go(S,m)
    y=7+4*m
    x=y-4
    S=trim(S,y+1)
    for p in range(m+1,2,-1):
        S=trim(go(expose(S,(x+1,)+(x,)*p),1),y+1+int(p==3))
    S=trim(go(expose(S,(8,)),1),y+4)
    u,v,t=y+1,y+2,y+3
    S=go(S,1)
    S=trim(S,y+1+(t-3)+1)
    S=trim(go(expose(S,(v,)),1),len(S[0]))
    assert S[0][-1][1]==7 and 7 in owners(S[0],y)
    go(S,2)
    stat['old_and_new']=m

def prices(m):
    # Interface and master pair positions for all levels.
    s=23+12*m
    M=[[i+1 if j==i else min(3,i) if i>=2 and j>i else 0
        for j in range(s+3)] for i in range(s+3)]
    d=2
    def band(length):
        nonlocal M,d
        a=d
        M,F=prepare(M,d,d+length+1,1)
        d=F(d)
        assert M[d][-1]==2 and M[d+1][-1]==d+1
        stat['bands']+=1
        assert all(M[x][y]>a for x in range(a+1,d) for y in range(x+1,d))
        return list(range(a+1,d))
    band(4)
    z=d
    bands=[]
    for i in reversed(range(m+1)):
        r=d
        shadow=band(3+9*(m-i))
        p=shadow[-1]
        q=d
        a,b=band(2)
        assert r<p<q<a<b<d
        bands.append((r,p,q,a,b,d))
    assert all(M[z][x] for x in range(z+1,len(M)))
    # Pump one master pair. Pair preconditions and old witnesses.
    for r,p,q,a,b,c in bands:
        N=M
        for _ in range(5):
            old=a
            N,F=prepare(N,a,b,q)
            a,b=F(a),F(b)
            assert N[old][a]>p and N[a][b]>q
            stat['pairs']+=1
    # Drop a closed token to a cheaper one, then copy its bottom parent.
    v,u,w=d+1,d+2,d+3
    M,F=prepare(M,u,w,z)
    u1,w1=F(u),F(w)
    M,F=prepare(M,u1,w1,z)
    u2=F(u1)
    assert M[v][u2] and M[u][u1]>=z
    M,F=prepare(M,v,u2,0)
    assert M[F(v)][F(u)] and M[F(u)][F(u1)]>=z
    stat['token']+=1

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    for m in range(6):
        prices(m)
        S=start(m)
        check_layers(S)
        for i in range(m+1):
            t=7+3*i
            T=trim(S,t+1)
            for n in (1,2,5):
                V=go(T,n)
                R=trim(V,t+1)
                go(R,2)
        for _ in range(65):
            T=S
            for k in range(60):
                if len(T[0])<8:
                    break
                n=0 if len(T[0])>85 or rng.random()<.24 else rng.randrange(1,4)
                T=go(T,n)
                if n and len(T[0])>18 and rng.random()<.51:
                    T=trim(T,rng.randrange(8,len(T[0])+1))
    for m in range(2,9):
        hard(m)
    print(dict(stat))

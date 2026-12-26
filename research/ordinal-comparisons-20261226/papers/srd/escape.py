"""Finite checks for escape.md.  Index 0 is always the bottom row."""
from collections import Counter,defaultdict
from random import Random
from itertools import combinations
from cold import start,advance,second,stack
from check_y import step,counts,linked
from check import prepare,strict
from grade import owners
from fan import tip,trace

stats=Counter()
rng=Random(9124842)

def trim(S,k):
    G,F=S
    # Same as native zero steps, preserving the awakening flags.
    while len(G)>k:
        G,F=advance(G,F,0)
    return G,F

def once(S,n=1,k=None):
    T=advance(*S,n)
    return T if k is None else trim(T,k)

def limits(S):
    G,F=S
    P,H=G[-1]
    if H is not None or len(P)<2:return []
    return [v for v in stack(G,len(G)-1)
              if F[G[v][1]] is not None and P[-1]<v]

def event(S):
    G,F=S
    return bool(limits(S)) and len(G[G[-1][0][-1]][0])>1

def init(S):
    G,F=S
    # Traverse the bottom tree, placing every V region before
    # the owner and the other descendants after it.
    before=defaultdict(list)
    after=defaultdict(list)
    roots=[]
    early=set()
    for j,(P,h) in enumerate(G):
        if not P:
            roots.append(j)
        elif h is None:
            p=P[0]
            if second(G,p):
                u=G[p][1]
                if F[u] is not None:
                    before[u].append(j)
                else:early.add(j)
            elif tip(G,p):
                after[G[p][1]].append(j)
            else:after[p].append(j)
    order=[]
    def visit(j):
        for z in before[j]: visit(z)
        order.append(j)
        for z in after[j]: visit(z)
    for j in roots:visit(j)
    rank={j:i+3 for i,j in enumerate(order)}
    Q=[]
    for j,(P,H) in enumerate(G):
        a=H if H is not None else G[P[0]][1] if j in early else j
        Q.append(rank[a])
    return Q

def verify(S,Q):
    G,F=S
    assert len(G)==len(Q)
    stats['states']+=1
    stats['width']=max(stats['width'],len(G))
    for y in range(3,len(G)):
        P,H=G[y]
        if H is not None:
            assert Q[y]==Q[H]
        V=[v for v in stack(G,y) if F[G[v][1]] is not None]
        for v in V:
            assert Q[y]<Q[v],(y,v,Q[y],Q[v],G)
            stats['cold']+=1
        for g in owners(G,y):
            if not G[g][0]:continue  # the first three columns, or a copy
            assert Q[g]<=Q[y],(y,g,Q[g],Q[y],G)
            stats['hot']+=1
            if V and g<V[-1]:stats['outsideOwner']+=1
            # Find the first tip of g appearing on this actual path.
            x=H if H is not None else y
            while x>g and not (G[x][1]==g and tip(G,x)):
                x=G[x][0][0]
            assert x>g
            if F[g] is not None:
                p=H if H is not None else y
                while G[p][0][0]!=x:p=G[p][0][0]
                assert not second(G,p)
        if V:
            assert all(a>V[-1] or a<=F[G[V[-1]][1]] for a in P[1:])

def closed(S,n):
    G,F=S
    x=len(G)-1
    P,H=G[x];b,r=P
    assert len(G[r][0])==1 and H is None
    K=step(G,n)
    W=G[:x]
    for i in range(n):
        end=len(W)
        W.append(((b if not i else end-(x-b),),None))
        for y in range(r+1,x):
            A,C=G[y]
            W.append((tuple(p-r+end for p in A),None if C is None else C-r+end))
    assert W==K
    stats['closed']+=1

def inherit(S,Q,n):
    G,F=S
    x=len(G)-1
    P,H=G[x]
    if n and event(S):
        stats['reject']+=1
        n=0
    if n and limits(S):
        closed(S,n)
        U=once(S,n,x+1)
        # This concrete run clips the packet until a single root remains.
        assert U[0][-1]==((P[0],),None)
        return U,Q[:x]+[Q[x]]
    c=H if H is not None else P[-1] if P else -1
    T=once(S,n)
    K,L=T
    opening=x-3 in F and F[x-3] is None
    if opening and n:
        assert c==x-3
        old=Q[c]
        R=[z+n if z>=old else z for z in Q[:x]]
        R.extend(v for i in range(n) for v in [old+n-i-1]*3)
        stats['open']+=1
        for u in range(n+1):
            j=c+3*u
            assert K[j+1]==((j,)*(len(K[j][0])+1),j)
            assert K[j+2]==((j+1,)+(j,)*len(K[j][0]),j)
            if u:assert K[j][0]==(j-1,)+G[c][0][1:]
    else:
        R=trace(G,Q,n)
    if n and H is not None:
        stats['high']+=1
        h=len(G[c][0])
        for j in range(c+1,x):
            if not linked(G,c,j,h):continue
            for i in range(1,n+1):
                z=j+i*(x-c)
                assert len(K[z][0])==len(G[j][0])+i
                if any(c<v for v in stack(G,j) if F[G[v][1]] is not None):
                    stats['outsideLift']+=1
    if n and H is None and P and not opening:
        stats['ordinary']+=1
        if len(P)>1:
            assert all(p>=c for p in P[:-1])
        if second(G,c):stats['atV']+=1
    return T,R

def crossing():
    # The last low parent retained by a splice need not be ownerless.
    S=once(once(start(1),0),2,16)
    for _ in range(6):S=once(S,1,16)
    assert S[0][-1]==((14,13,7),None)
    S=once(once(S,1,19),1,19)
    assert event(S)
    S=once(S,1,20)
    for _ in range(82):S=once(S,1,20)
    S=once(S,1,20)
    G=S[0]
    assert counts(G)==[1,3,4,2,5,8,10,4,9,14,17,8,17,25,42,51,63,75,83,17]
    assert 11 in owners(G,18) and 17 in stack(G,18)
    assert G[19][1]==11 and not second(G,19)
    Q=init(S);verify(S,Q)
    T,R=inherit(S,Q,2);verify(T,R)
    assert T[0][26][0]==(25,19,19,19,19)
    assert Q[11]<Q[18]<Q[15]
    return S

def arms(S):
    # All term prefixes are taken using index zero.
    Q=init(S);verify(S,Q)
    for _ in range(25):
        if len(Q)<=3:break
        n=rng.choice([0,0,1,1,2,3])
        S,Q=inherit(S,Q,n);verify(S,Q)
        if len(Q)>37 or (len(Q)>10 and rng.random()<.4):
            k=rng.randrange(max(3,len(Q)//3),min(35,len(Q))+1) if len(Q)<103 else 24
            S=trim(S,k);Q=Q[:k];verify(S,Q)

def reserve():
    # Independent mobile four-point reservoirs and an immutable root.
    M=[[i+1 if i==j else min(i,3) if i>=2 and i<j else 0
        for j in range(18)] for i in range(18)]
    z=2;r=2
    M,F=prepare(M,r,r+4,1);r=F(r)
    res=[]
    for _ in range(4):
        res.append([r,r+1,r+2,r+3])
        M,F=prepare(M,r,r+4,1);r=F(r)
    def check():
        for r,a,b,t in res:
            assert M[r][t]>=2 and M[a][b]>r
        assert all(M[z][x]>=1 for x in range(z+1,len(M)))
    check()
    for j in [1,0,2,0,3,2,1]:
        for _ in range(2):
            r,a,b,t=res[j]
            M,F=prepare(M,r,t,1)
            res=[[F(x) for x in C] for C in res]
            assert b<res[j][0] and M[a][b]>r
            chain=[]
            for i in range(6):
                chain.append(a)
                M,F=prepare(M,a,b,r)
                a,b=F(a),F(b)
                res=[[F(x) for x in C] for C in res]
                assert M[a][b]>r
            assert all(M[x][y]>=r for x,y in combinations(chain,2))
            assert b<res[j][0]
            check()
            stats['reservoir']+=1
    strict(M)

def main():
    reserve()
    s=once(start(1),1,15)
    assert event(s)
    X=crossing()
    for _ in range(5):arms(X)
    for b in range(6):
        for _ in range(22):
            S=start(b)
            for j in range(23):
                if len(S[0])<=4:break
                n=rng.choice([0,1,1,2])
                S=once(S,n,min(rng.randint(10,25),len(S[0])+5))
                if j%4==0:arms(S)
    print(dict(stats))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    main()

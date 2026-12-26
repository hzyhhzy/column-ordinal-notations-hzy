"""Check marked forests and preparations from packets.md on native Y histories."""
from __future__ import annotations
from collections import Counter
from random import Random
from typing import NamedTuple
import sys
from check_y import linked
from check import prepare, strict
from cold import start, advance, second, stack
from fan import family, trace
from grade import owners


stats=Counter()
allow_external=False
wide="--wide" in sys.argv or "--inside" in sys.argv
inside="--inside" in sys.argv
rng=Random(12484219)


class Block(NamedTuple):
    l:int
    r:int  # exclusive
    v:int
    k:int


class State(NamedTuple):
    G:list
    F:dict
    L:list
    B:list


def begin(n):
    G,F=start(n)
    return State(G,F,family(G),[])


def inspect(S):
    G,F,L,B=S
    N=len(G)
    stats['states']+=1
    stats['width']=max(stats['width'],N)
    assert len(L)==N
    # Equal intervals can have distinct layers after trimming.
    for i,(l,r,v,k) in enumerate(B):
        assert 3<=v<l<r<=N
        assert second(G,v) and F[G[v][1]] is not None
        assert G[l][1] is None
        for a,b,_,_ in B[:i]:
            assert r<=a or b<=l or (l<=a and b<=r) or (a<=l and r<=b)
        stats['blocks']+=1
        if r<N:stats['inert']+=1
        mx=0
        b=G[l][0][0]
        roots=0
        for y in range(l,r):
            P,h=G[y]
            assert h is None or h>=l
            assert P and linked(G,v,y,0)
            if not allow_external:assert all(x>=l or not G[x][0] for x in owners(G,y))
            if P[0]<l:
                assert P[0]==b and h is None
                roots+=1
            for q,x in enumerate(P[1:],1):
                if x<l:
                    if not inside:assert x<v
                    if not wide:assert q==1 and L[y]==2,(l,r,v,y,P,L)
                    assert k
                    if q>1:stats['upper']+=1
                    mx=max(mx,len(G[x][0]))
                    stats['edges']+=1
        if r<N:
            assert G[r][0]==() or G[r][0][0]<l,(G,B,r)
        if mx>1:stats['live']+=1
        if mx and r<N:stats['inert_external']+=1
        if roots>1:stats['parallel']+=1
    stats['nest']=max(stats['nest'],sum(r==N for _,r,_,_ in B))
    return S


def info(S,n):
    G,F,L,B=S
    t=len(G)-1;P,H=G[t]
    if not n or not P:return -1,[],False,0
    c=H if H is not None else P[-1]
    through=[a for a in B if a.l>c and a.r>t]
    V=[v for v in stack(G,t) if F[G[v][1]] is not None and v>c]
    if inside and through and not V:
        V=[u.v for u in through]
    if H is not None or len(P)<2 or not V:
        if through:assert H is None and len(P)==1
        return c,through,False,0
    assert G[c][1] is None
    if len(G[c][0])==1:
        assert len(P)==2
        assert all(x>=c for A,_ in G[c:t] for x in A[1:])
        return c,through,max(V),0
    if not inside and P[1]>=max(V):return None
    if wide:
        if not allow_external and any(x<c and G[x][0] for y in range(c,t) for x in owners(G,y)):
            stats['ownerReject']+=1
            return None
    else:
        if len(G[c][0])!=2 or L[c]!=2 or len(P)>3:return None
        for y in range(c,t):
            for i,x in enumerate(G[y][0][1:],1):
                if x<c and (i!=1 or L[y]!=2):return None
    k=min((a.k-1 for a in through),default=len(G))
    if k<=0:return None
    return c,through,max(V),k


def move(S,n):
    G,F,L,B=S
    t=len(G)-1;P,H=G[t]
    rs=info(S,n)
    if rs is None:
        stats['exceptions']+=1
        return None
    c,through,v,k=rs
    W,T=advance(G,F,n)
    d=t-c
    e=len(W)
    A=[]
    if v is not False:
        tag='one' if len(G[c][0])==1 else 'p'+str(len(P)-1)
        stats[tag]+=1
        if len(G[c][0])>2:stats['deep']+=1
        if v<c:stats['unguarded']+=1
        if through:
            stats['via_'+tag]+=1
            stats['pass']=max(stats['pass'],len(through))
            assert all(k<u.k for u in through)
        for j in range(1,n+1):
            A.append(Block(c+j*d,e,v+(j-1)*d if v>=c else v,k))
            g=c+j*d
            assert W[g][0][0]==P[0]+(j-1)*d
            assert W[g][0][1:]==tuple(y+(j-1)*d for y in P[1:-1])+G[c][0][len(P)-1:]
    if through and v is False:stats['bottom_out']+=1
    for l,r,u,h in B:
        if r<=t:
            A.append(Block(l,r,u,h))
        elif c>=0 and (l<=c or v is not False):
            A.append(Block(l,e,u,h))
        elif l<t:
            A.append(Block(l,t,u,h))
        # A block containing both c and t remains the enclosing context.
        if c<0 or l<c or (l==c and r>t):continue
        for j in range(1,n+1):
            end=e if (r>t and v is not False) else min(t,r)+j*d
            if l+j*d<end:
                A.append(Block(l+j*d,end,u+j*d if u>=c else u,h))
                if r<=t and H is not None:stats['high_carried']+=1
    J=trace(G,L,n)
    return inspect(State(W,T,J,A))


def clip(S,limit,slow=False):
    if slow:
        while len(S.G)>limit:S=move(S,0)
        return S
    G,F,L,B=S
    if len(G)<=limit:return S
    F={g:(G[g][0][1] if len(G[g][0])>1 else -1)
       if h is None and g+3>=limit else h for g,h in F.items() if g<limit}
    return inspect(State(G[:limit],F,L[:limit],
                         [Block(l,min(r,limit),v,k) for l,r,v,k in B if l<limit]))


def example(n,full=False):
    S=clip(move(begin(1),1),15,True)
    assert S.G[-1]==((13,7,7),None)
    S=move(S,n)
    assert len(S.G)==14+7*n
    if full:print('after p=2',n, S.B)
    z=14+7*(n-1)
    S=clip(S,z+1,True)
    for i in range(n):
        assert S.G[-1]==((z-1,z-7*(i+1)),None)
        S=clip(move(S,1),z+1,True)
        if full:print('after p=1',i+1,S.G[-1],len(S.B))
    assert S.G[-1]==((z-1,3),None)
    S=clip(move(S,1),z+1,True)
    assert S.G[-1]==((z-1,),None)
    return move(S,2)


def probes(reps):
    for n in range(1,8):
        example(n)
    for j in range(reps):
        if j%2:
            S=clip(move(begin(1),1),15)
            S=move(S,rng.randrange(1,5))
        elif j%4==0:S=begin(rng.randrange(5))
        else:S=example(1+rng.randrange(2))
        for it in range(48):
            if len(S.G)<=3:break
            v=rng.random()
            n=0 if v<.25 else 1 if v<.86 else 2
            if len(S.G)>53:n=0
            T=move(S,n)
            if T is None:T=move(S,0)
            if len(T.G)>len(S.G) and (rng.random()<.75 or len(T.G)>50):
                high=min(len(T.G),max(48,len(S.G)))
                z=rng.randint(len(S.G),high) if rng.random()<.42 else len(S.G)
                T=clip(T,z)
            if len(T.G)>3 and (len(T.G)>55 or rng.random()<.13):
                T=clip(T,rng.randrange(max(3,len(T.G)//2),len(T.G)))
            S=T


def shadows():
    # A main certificate with a common anchor, a generator and a reserve.
    b=4
    M=[[i+1 if i==j else min(i,b+1) if i>=b and i<j else 0
        for j in range(b+10)] for i in range(b+10)]
    slots=[]
    for p in [3,3,3,2,1]:
        x=b
        M,F=prepare(M,b,b+1,p)
        slots.append(x)
        b=F(b)
    z=slots[-1]
    main=[b+1,b+2,b+3,b+4,b+5,b+6]
    assert all(M[x][y]>0 for x in slots for y in main)
    assert M[main[-3]][main[-2]]>z
    # Insert a shorter copy at a former holder, then repeat with an
    # earlier anchor. Include all earlier holder and child positions.
    groups=[(slots,main)]
    for i in [4,3,2,1,0]:
        slots,main=groups[0]
        c=slots[i]
        t=main[-1]
        old=M
        M,F=prepare(M,c,t,0)
        assert all(old[x][:t]==M[x][:t] for x in range(t))
        assert t-1<F(c)
        g2=[([F(x) for x in zs],[F(x) for x in ys]) for zs,ys in groups]
        assert all(M[F(x)][F(y)]>0 for zs,ys in groups for x in zs for y in ys)
        assert all(M[F(ys[-3])][F(ys[-2])]>t-1 for zs,ys in groups)
        assert all(zs[:i]==slots[:i] for zs,ys in groups)
        groups=g2+[(slots,main[:3])]
        stats['shadows']+=1
    strict(M)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    if not wide:shadows()
    probes(int(sys.argv[1]) if len(sys.argv)>1 else 150)
    print(dict(stats))

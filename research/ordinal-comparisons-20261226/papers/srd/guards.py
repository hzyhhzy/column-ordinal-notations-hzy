"""Guarded realization of T(b,n) and checks of the low exterior donors."""
from check_y import (START,stats,step,expose,linked,invariant,rows,transport,
                     pulse,boot,cut,prepare,moves)
from grade import owners
from cold import stack
from itertools import combinations
from random import Random
import sys

def verify(M,G,f,Q,bank,b,R,Z=()):
    bank=invariant(M,G,f,Q,bank,b,Z)
    assert R[b]==f[b] and len(R)==len(f)
    for j in range(b,len(R)):
        x=R[j]
        assert G[x][1] is None and len(G[x][0])==b+1
        if j>b:
            assert f[j-1]<x<f[j] and linked(G,f[j-1],x,1) and linked(G,x,f[j],1)
        assert not owners(G,x)
        stats["donors"]+=1
    for x in f[b:]+[u for u in Q[b:len(Q)-bool(Z)]]+list(Z):
        assert not stack(G,x)
    for h in bank:
        w,U,V,X=bank[h]
        assert not stack(G,h) and not stack(G,U)
        assert stack(G,X)==[V] and not owners(G,X)
    P=[None]*len(G)
    for y,(A,H) in enumerate(G):
        if A:
            v=A[0]
            P[y]=v if G[v][1] is not None and G[v][0][0]!=G[v][1] else P[v]
        if P[y] is not None:
            v=P[y]
            if A==(v,G[v][1]) and v==G[v][1]+2 and y==v+1 and P[v] is None:
                stats["frozen_leaves"]+=1
            else:
                assert not owners(G,y),(y,A,v,owners(G,y))
                assert not any(G[x][1] is not None and G[x][0][0]!=G[x][1]
                               for x in (y,)),(y,A,v)
                stats["survivors"]+=1
    stats["states"]+=1
    stats["width"]=max(stats["width"],len(G))
    return bank


def init(b,n):
    M=boot(b,n)[0]
    G=step(START,b)
    g=len(G)-4
    F=g-4
    G=step(G,1)
    G=step(expose(G,g+2,0),1)[:len(G)]
    stride=len(G)-1-g
    G=step(G,2*n+1)
    f=[None]*b+[F]+[g+j*stride for j in range(1,n+1)]
    R=[None]*b+[F]+[None]*n
    Q=[None]*b+[x+1 for x in f[b:]]
    Z=[g+j*stride+1 for j in range(n+1,2*n+1)]
    G=G[:Z[-1]+1]
    for j in range(b+1,b+n+1):
        c=f[j]
        t=Z.pop()
        assert len(G)==t+1
        G=step(expose(G,c+1,0),1)[:t+1]
        assert G[t]==G[c+1] and G[t][1]==c
        G=step(expose(G,F,3),1)[:t+2]
        assert G[t][0][:3]==(c,c,c) and len(G[t][0])==b+1
        assert G[t+1][1]==t
        G=step(expose(G,c,2),1)
        d=t+1-c
        assert G[t+1]==((t,t)+G[c][0][2:],None)
        R[j]=t
        f=f[:j]+[x+d for x in f[j:]]
        Q=Q[:j]+[x+d for x in Q[j:]]
        Z=[x+d for x in Z]
        G=G[:(Z or Q)[-1]+1]
        stats["installed"]+=1
    bank={g:(1,g+1,g+2,g+3)}
    verify(M,G,f,Q,bank,b,R)
    return M,G,f,Q,bank,b,R


def run_round(state,script,keep=None):
    M,G,f,Q,bank,b,R=state
    bank=verify(*state)
    Z=[f[-1]+j*(Q[-1]-f[-1]) for j in range(1,2*len(script)+1)]
    if Z:G=step(expose(G,f[-1],1),len(Z))[:Z[-1]+1]
    for c,u,p in script:
        bank=verify(M,G,f,Q,bank,b,R,Z)
        q,g,r=rows(G,f[u],bank)[p+2]
        if g in bank and bank[g][0]>1:
            d=R[r]
            assert linked(G,d,bank[g][3],1)
            stats["first" if r==b else "guarded"]+=1
            prev=f
            G,f,Q,Z,bank=pulse(G,f,Q,Z,bank,g,r,[0,d])
            R=[x if x is None or x<g else x+f[-1]-prev[-1] for x in R]
            bank=verify(M,G,f,Q,bank,b,R,Z)
        else:
            Z.pop()
            G=G[:Z[-1]+1]
        q,g,r=rows(G,f[u],bank)[p+2]
        assert r==p and q>=2
        G=step(expose(G,f[u],0),1)[:len(G)]
        assert G[-1]==G[f[u]]
        G=step(expose(G,f[c],q),1)
        d=Z.pop()-f[c]
        plus={rows(G,f[y],bank)[c+2][1]
              for x,y in combinations(range(b,len(f)),2) if c<M[x][y]}
        A=transport(bank,f[c],d)
        for h in plus:
            w,U,V,X=A[h+d]
            A[h+d]=(w+u-c,U,V,X)
        bank.update(A)
        f=f[:u]+[x+d for x in f[c:]]
        Q=Q[:u]+[x+d for x in Q[c:]]
        R=R[:u+1]+[x+d for x in R[c+1:]]
        Z=[x+d for x in Z]
        if Z:G=G[:Z[-1]+1]
        M,_=prepare(M,c,u,p)
        stats['prepared']+=1
    if keep is None:keep=len(M)-1
    assert b<keep<len(M)
    f,Q,M,R=f[:keep],Q[:keep],cut(M,keep),R[:keep]
    G=G[:Q[-1]+1]
    bank=verify(M,G,f,Q,bank,b,R)
    stats["rounds"]+=1
    return M,G,f,Q,bank,b,R


def survey(N):
    rng=Random(3124733)
    for b in range(2,6):
        for n in range(1,4):
            T=init(b,n)
            for a in moves(T[0]):run_round(T,[a])
    for c in (2,3,4):
        T=run_round(init(2,4),[(2,4,1),(5,6,2)])
        T=run_round(T,[(c,7,0),(13-c,14-c,c)])
    for _ in range(N):
        T=init(rng.randint(2,6),rng.randint(2,3))
        for j in range(3):
            if not list(moves(T[0])) or len(T[1])>3500:break
            script,M=[],T[0]
            for i in range(rng.randint(1,3)):
                a=rng.choice(list(moves(M)))
                script.append(a)
                M,_=prepare(M,*a)
            T=run_round(T,script,rng.randrange(T[5]+1,len(M)))
    print(dict(stats))


if __name__=="__main__":
    if not __debug__:raise RuntimeError('Run without -O')
    survey(int(sys.argv[1]) if len(sys.argv)>1 else 30)

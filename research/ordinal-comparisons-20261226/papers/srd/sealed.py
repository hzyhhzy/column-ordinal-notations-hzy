"""Finite checks of the sealed block split in sealed.md. Uses genuine Y steps."""
from __future__ import annotations
from collections import Counter
from itertools import combinations
from random import Random
import check_y as y
from check_y import START, step, expose, linked, rows, transport
from check import strict, prepare, moves

stats=Counter()
rng=Random(258914)


def projection(G,g,U,E):
    """The sealed part after the first tip U, up to E inclusive."""
    V=U
    out=[]
    for x in range(U+1,E+1):
        P,H=G[x]
        if H==g and P[0]==U:
            V=x
            out.append(((),None))
        else:
            assert V>U and P[0]>=V and all(i>V for i in P[1:])
            assert H is None or H>V
            if P[0]==V:
                assert len(P)==1 and H is None
            out.append((tuple(i-U-1 for i in P),H-U-1 if H is not None else None))
    return out


def local(G):
    return [((),None)]+[(tuple(0 if i==0 else i-2 for i in P),
                         None if H is None else H-2) for P,H in G[3:]]


def boot(n,b,s):
    assert b>=n+2 and s>=1
    G=step(START,n+1)
    g=len(G)-4
    U,V=g+1,g+2
    G=step(G,1)[:g+4]
    G=step(expose(G,3,1),1)
    G=step(expose(G,V,0),1)[:len(G)]
    C=projection(G,g,U,len(G)-2)
    assert C[:-2]==local(step(START,n))
    d=len(G)-1-g
    l=b-n-1
    G=step(G,l+s)
    f=[None]*b+[g+(l-1)*d]+[g+(l+i)*d for i in range(1,s+1)]
    Q=[None]*b+[x+1 for x in f[b:]]
    G=G[:Q[-1]+1]
    M=[[i+1 if i==j else 0 for j in range(len(f))] for i in range(len(f))]
    for i,j in combinations(range(b,len(f)),2): M[i][j]=b+int(i>b)
    a=g+l*d
    bank={a:(1,a+1,a+2,a+1+len(C))}
    assert projection(G,a,a+1,a+1+len(C))==C
    return M,G,f,Q,bank,b


def invariant(M,G,f,Q,bank,b,Z=(),donors=None):
    strict(M)
    assert (Z[-1] if Z else Q[-1])==len(G)-1
    pts=f[b:]
    assert all(linked(G,i,j,1) for i,j in combinations(pts,2))
    for j in range(b,len(f)-bool(Z)):
        assert f[j]<Q[j]<(len(G) if j+1==len(f) else f[j+1])
        assert linked(G,f[j],Q[j],1)
    active=set()
    for j in range(b+1,len(f)):
        A=rows(G,f[j],bank)
        for i in range(b,j):
            for r in range(M[i][j]):
                q,g,price=A[r+2]
                assert linked(G,f[i],f[j],q)
                if r<b:
                    assert q==r+2
                    continue
                w,U,V,E=bank[g]
                assert q==len(G[g][0]) and q>=b+2 and f[price]<g<U<=E<f[i]
                assert linked(G,g,f[i],q) and linked(G,g,f[j],q)
                assert linked(G,U,f[i],0) and linked(G,U,f[j],0)
                assert G[U]==((g,)*(q+1),g)
                assert linked(G,f[price],g,1)
                assert not any(g<=x<=E for x in pts)
                active.add(g)
    for g in active:
        w,U,V,E=bank[g]
        projection(G,g,U,E)
        stats['checks']+=1
    assert all(bank[g][3]<t for g,t in combinations(sorted(active),2))
    return {g:bank[g] for g in active}


def split_control(G,g,U,E,z,n):
    C=projection(G,g,U,E)
    assert z==len(G)-1 and C
    G=step(expose(G,U,0),1)[:z+1+len(C)]
    assert projection(G,g,z,len(G)-1)==C
    t=len(G)-1
    P,H=G[t]
    if H==g and P[0]==z:
        return G,C[:-1]
    c=P[-1] if H is None else H
    W=step(G,n+1)[:t+n*(t-c)+1]
    K=step(C,n)
    if not (W[-1][1]==g and W[-1][0][0]==z):
        v=len(W)-1
        while not (W[v][1]==g and W[v][0][0]==z):
            v=W[v][0][0]
        W=step(expose(W,v,0),1)[:len(W)]
    assert W[-1][1]==g and W[-1][0][0]==z
    assert projection(W,g,z,len(W)-2)==K
    stats['local_moves']+=1
    return W,K


def pulse(G,f,Q,Z,bank,g,r,donors=None):
    w,U,V,E=bank[g]
    z=Z.pop()
    assert w>1
    G,K=split_control(G,g,U,E,z,0)
    d=len(G)-1-g
    delta=(w-1)*d
    G=step(G,w-1)
    def shift(i):
        return i if i is None or i<g else i+delta
    Z,f,Q=map(lambda a:list(map(shift,a)),(Z,f,Q))
    bank[g]=(1,U,V,E)
    A={t:info for t,info in bank.items() if t<g}
    A.update(transport(bank,g,delta))
    for j in range(w-1):
        h=j*d
        A[g+h]=(1,z+h,z+h+1,z+h+len(K))
        assert projection(G,g+h,z+h,z+h+len(K))==K
    stats['pulses']+=1
    return G[:Z[-1]+1],f,Q,Z,A


def run():
    y.invariant=invariant
    y.pulse=pulse
    for n in range(4):
        for b in range(n+2,n+5):
            T=boot(n,b,4)
            invariant(*T)
            for g,(w,U,V,E) in T[4].items():
                for i in range(3):
                    split_control(T[1],g,U,E,len(T[1])-1,i)
            S=y.round_y(T,[(b,b+2,1),(b+3,b+4,b)])
            for c in (b,b+1,b+2):
                d=b+5-c
                before=stats['pulses']
                y.round_y(S,[(c,b+5,0),(b+4+d,b+5+d,c)])
                assert stats['pulses']==before+1
    for _ in range(56):
        n=rng.randrange(3)
        T=boot(n,n+2+rng.randrange(2),4)
        for _ in range(3):
            M=T[0]
            script=[]
            for _ in range(rng.randrange(1,4)):
                a=rng.choice(list(moves(M)))
                script.append(a)
                M,_=prepare(M,*a)
            T=y.round_y(T,script,rng.randrange(T[5]+1,len(M)))
            if len(T[1])>3000 or not list(moves(T[0])):
                break


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    run()
    print(dict(stats),dict(y.stats))

"""Exercise the owner labels of layered.md, including the hot example."""
from __future__ import annotations
import sys
from typing import NamedTuple
from random import Random
from collections import Counter
import packets as p
from grade import owners
from cold import second,stack
from check_y import linked

stats=Counter()
rng=Random(13510017)
p.inside=p.wide=True
p.allow_external=True


class Lift(NamedTuple):
    S:p.State
    # (body, owner) -> rank at the innermost layer of body.
    Q:dict


def begin(n):
    return Lift(p.begin(n),{})


def view(G,B):
    # Outermost naked text uses -1. For equal intervals either id suffices.
    return [max((u.l for u in B if u.l<=y<u.r),default=-1) for y in range(len(G))]


def price(T):
    S,Q=T
    G,F,L,B=S
    m=view(G,B)
    D={}
    touched=set()
    for y in range(len(G)):
        if m[y]<0:continue
        for x in owners(G,y):
            if not G[x][0] or x>=m[y]:continue
            q=Q[y,x];touched.add((y,x))
            assert q>=0
            assert D.setdefault((m[y],x),q)==q,(G,B,Q,D,y,x)
            stats['placed']+=1
    assert set(Q)==touched
    stats['states']+=1
    return T


def move(T,n):
    S,Q=T
    G,F,L,B=S
    meta=p.info(S,n)
    if meta is None:
        stats['budget']+=1
        return None
    c,through,v,k=meta
    t=len(G)-1
    V=p.move(S,n)
    W=V.G
    A={}
    m=view(W,V.B)
    def old(x):
        return x if x<t else c+(x-t)%(t-c)
    for y in range(len(W)):
        if m[y]<0:continue
        for x in owners(W,y):
            if not W[x][0] or x>=m[y]:continue
            oy,ox=old(y),old(x)
            if (oy,ox) in Q:
                q=Q[oy,ox]
                if y>=t and G[t][1]==c and second(G,t) and ox==c:
                    shift=y-oy
                    if x<c+shift:
                        if q==0:
                            stats['spent']+=1
                            return None
                        q-=1
                        stats['insert']+=1
                    else:stats['conserved']+=1
                elif y>=t and G[t][1]==c and ox==c:
                    stats['first']+=1
            else:
                assert y>=t and v is not False,(S,n,witness(y,x,m[y]))
                assert ox in owners(G,oy)
                q=len(G)
                stats['new']+=1
            A[y,x]=q
    return price(Lift(V,A))


def witness(y,x,l):
    return 'body %d, owner %d, layer %d'%(y,x,l)


def trim(T,w,slow=False):
    if slow:
        while len(T.S.G)>w:T=move(T,0)
        return T
    S,Q=T
    return price(Lift(p.clip(S,w),{(y,x):q for (y,x),q in Q.items() if y<w}))


def exposed(T):
    # A[1] and no packet decoration at the beginning.
    T=trim(move(move(T,0),2),16,True)
    for _ in range(6):T=trim(move(T,1),16,True)
    for _ in range(2):T=trim(move(T,1),19,True)
    assert T.S.G[-1]==((17,13),None) and not T.S.B
    T=trim(move(T,1),20,True)
    assert T.Q[18,11]>0
    return T


def first():
    T=exposed(begin(1))
    for _ in range(82):T=trim(move(T,1),20,True)
    T=trim(move(T,1),20,True)
    assert T.S.G[19][1]==11 and not second(T.S.G,19)
    U=move(T,2)
    assert U.S.G[26][0]==(25,19,19,19,19)
    assert U.Q[26,19]==T.Q[18,11]
    return U


def second_tip():
    # Leave a V in the body of U before forming the hot branch.
    T=begin(1)
    for _ in range(5):T=trim(move(T,1),15,True)
    assert second(T.S.G,14)
    T=trim(move(T,2),18,True)
    for _ in range(6):T=trim(move(T,1),18,True)
    assert T.S.G[-1]==((15,14,7),None)
    for l in (21,21,22):T=trim(move(T,1),l,True)
    assert T.Q[20,11]==21 and T.S.B[-1].l==20
    for _ in range(82):T=trim(move(T,1),22,True)
    assert T.S.G[-1]==((12,),None)
    T=trim(move(T,1),23,True)
    assert second(T.S.G,22) and T.S.G[22][1]==11
    T=move(T,2)
    assert T.Q=={(20,11):21,(31,11):20,(31,22):21,
                 (42,11):20,(42,22):20,(42,33):21}
    assert T.S.G[42]==((41,33,33,33,33,33),None)
    return T


def survey(n):
    basis=exposed(begin(1))
    C=first()
    D=second_tip()
    for j in range(n):
        T=[basis,C,begin(1),begin(2),begin(4),D][j%6]
        for i in range(39):
            S,Q=T
            t=len(S.G)
            if t<=3:break
            z=rng.choice([0,1,1,1,2]) if t<52 else 0
            U=move(T,z)
            if U is None:U=move(T,0)
            if len(U.S.G)>t and rng.random()<.86:
                L=t if rng.random()<.55 else rng.randrange(t,min(t+7,len(U.S.G)))
                U=trim(U,L)
            if len(U.S.G)>6 and (len(U.S.G)>53 or rng.random()<.12):
                U=trim(U,rng.randrange(max(5,len(U.S.G)*2//3),len(U.S.G)))
            T=U


if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    survey(int(sys.argv[1]) if len(sys.argv)>1 else 120)
    print(dict(stats));print(dict(p.stats))

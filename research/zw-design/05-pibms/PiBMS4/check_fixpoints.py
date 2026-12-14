"""Recompute the successive fixed points and intermediate powers, see fixpoints.zh-CN.md.
When g>3 check the actual local states. For g=3 also calculate all recursive rows.
"""
import sys
from collections import Counter
from math import comb
from rule import seed,choices,branch,child
from single import project
from support import fs,read,counts,state_depth,walk
import recursive as q
if not __debug__:raise RuntimeError('Run without -O')
FULL='--full' in sys.argv
stats=Counter()
def state(h,T=None):
    D=([[(h[0],[],[])]] if h[0] else []) if T is None else T
    for i in h[1:]:D=branch(D,i)
    return D

def two(h):return ((),((h,0),))

def top(A):
    B,_=project(A)
    h=A[-1][-1][0]
    assert B==two(h)
    return h

def check(A,C):
    assert counts(A)==C
    assert read(C)==A
    stats['counts']+=1
    return top(A)

def spots(A,T,x):
    D=state(top(A))
    if D!=x(T):raise AssertionError(('structure',counts(A)))
    stats['states']+=1

def Vforest(T,j):
    return [T,(two((-1,)+(0,)*j),[T,T])]

def family(g,t):
    S=seed(g);B=fs(S,t);P=counts(B);c=P[-1]
    T=choices(g,[],[],t-1)
    d=1+(g-2)*t;l=d+1
    assert state(top(B))==[T]
    assert state_depth((),top(B))==d
    N=walk((t+1,)+(1,)*(g-3),S)
    assert check(N,P+(c+l+1,))==(g,t)+(0,)*(g-3)
    assert choices(*state(top(N))[0][0],0)==T
    return S,B,P,T,d,l,N

def suite(g,t,J):
    S,B,P,T,d,l,N=family(g,t)
    c=P[-1]
    U=lambda k:P+tuple(c+i*l for i in range(1,k+1))
    ref=g==3
    if ref:
        sigma=q.fixed(t-1)
        assert q.image(B)==sigma
        assert q.image(N)==q.fixed(t)
        sq=q.product(sigma,sigma)
    def value(A,v):
        if q.image(A)!=v:raise AssertionError((counts(A),q.text(q.image(A)),q.text(v)))
        stats['values']+=1
    def qi(i):
        return q.tower(q.ONE,i+1) if t==1 else (q.fixed(t-2) if not i else
            q.tower(q.product(q.fixed(t-2),q.fixed(t-2)),i))
    D=[T];R=[T,T]
    for n in range(1,J+1):
        A=fs(N,n)
        h=check(A,P+tuple(c+l*i+comb(i,2) for i in range(1,n+1)))
        assert state(h)==D
        stats['states']+=1
        if ref:value(A,q.seed(sigma*2) if n==1 else q.tower(sq,n))
        for m in range(1,J+1):
            L=fs(A,m)
            V=state(top(L))
            if n==1:
                assert V==branch([T],m-1)
                if ref:value(L,q.seed(q.add(sigma,qi(m-1))))
            elif m==1:
                assert V==D[:-1]
                if ref:value(L,q.seed(sigma*3 if n==2 else q.tower(sq,n-2)*2))
            else:
                assert V[:-1]==D[:-1]
                Z,W=V[-1]
                assert W==D[-1][1] and top(Z)==(-1,m-2)
                for _ in range(n-2):
                    assert W[0][0]==seed(-2)
                    Lstar=branch(W,m-2)
                    assert len(Lstar)==1 and Lstar[0][0]==two((-2,m-2))
                    W=W[0][1]
                assert W==[T,T] and branch(W,m-2)==[T]+branch([T],m-2)
                if ref:value(L,q.tower(q.product(sigma,qi(m-2)),n))
            stats['double']+=1
        D=D+[(seed(-1),R)]
        R=[(seed(-2),R)]
    A=fs(N,2);W=[T,T]
    for j in range(2*d+1):
        h=check(A,U(j+1)+(c+(j+2)*l+1,))
        assert state(h)==Vforest(T,j)
        stats['states']+=1
        if ref:value(A,q.seed(q.product(sigma,q.seed(q.width(W)))))
        if j==d:
            assert W==[T]
            for m in range(1,J+1):
                L=fs(A,m)
                if m==1:
                    check(L,U(d+2))
                else:
                    Y,K=state(top(L))[-1]
                    assert K==[T,T] and top(Y)==(-1,)+(0,)*d+(m-2,)
                    if ref:value(L,q.seed(q.product(sigma,q.seed(qi(m-2)))))
        if j<2*d:
            A=fs(A,2);W=branch(W,0)
    assert W==[]
    for k in range(1,2*d+J+2):
        C=U(k);Y=read(C)
        assert state(check(Y,C))==[T]
        if k>=2*d+1:assert fs(A,k-2*d-1)==Y
        if ref:value(Y,q.seed(sigma*(k+1)))
        for m in range(1,J+1):
            L=fs(Y,m)
            assert state(top(L))==branch([T],m-1)
            if ref:value(L,q.seed(sigma*k+qi(m-1)))
            stats['multiples']+=1
    stats['families']+=1

if __name__=='__main__':
    for g in range(3,8 if FULL else 6):
        for t in range(1,7 if FULL else 4):
            suite(g,t,7 if FULL else 4)
        print('g',g,dict(stats),flush=True)

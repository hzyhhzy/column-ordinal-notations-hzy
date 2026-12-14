"""The diagonal family, in ordinary BMS and inside the rows of every raw grade tested."""
from check_fixpoints import FULL,state,top,family
from collections import Counter
from single import project
from rule import seed
from support import counts,read,fs,walk
import recursive as q
stat=Counter()

def high(j,k=1,link=False):
    P=[()]
    for r in range(j+1):
        c=((q.LOW,0),) if not r else ((q.ONE,r),(q.LOW,0))
        P.extend([c]*(1 if r<j else k))
    if link:P.append(((q.ONE,j+1),))
    return (tuple(P),)

def lc(A,d,T):
    X=state(top(A))
    assert len(X)==2 and X[0]==T
    M,H=X[1];assert H==[T,T]
    assert state((-1,)+(0,)*(2*d-1),H)==[(seed(-1),[])]
    def finite(h):
        assert h[:-1]==(-1,)+(0,)*(2*d-1)
        return q.ONE*(h[-1]+1)
    return q.map_rows(project(M)[0],finite)

def base(J,L):
    A=read((1,2,3,3,4,6))
    B=q.parse('()(1,1)(2,2)')
    assert q.image(A)==B
    for j in range(J):
        X=high(j);Y=high(j,link=True)
        assert q.native(B,j)==X
        assert q.cmp(X,Y)<0 and q.cmp(Y,high(j+1))<0
        R=fs(A,j)
        assert counts(R)==(1,2,3,3,4)+tuple(range(5,5+2*j))
        assert q.image(R)==Y
        for m in range(L):
            assert q.image(fs(R,m))==high(j,m+1+(not j))
            stat['low double']+=1
    return B

def test(g,t,B,J,L):
    S,U,P,T,d,l,N=family(g,t)
    ref=g==3
    c=P[-1]
    c0=c+3*l+1
    c1=c+4*l+3
    b=c1+l+2
    p=P+(c+l,c+2*l,c0,c1,b)
    W=walk((2,2)+(1,)*(2*d-2)+(3,2),N)
    assert counts(W)==p+(b+l+4,) and read(counts(W))==W
    assert lc(W,d,T)==B
    if ref:
        inner=lambda z:q.product(q.fixed(t-1),z)
        val=lambda z:q.seed(inner(z))
        X=q.image(W)
        assert X==val(B)
        assert q.inverse(X)==counts(W)
        assert q.image(fs(W,0))==q.seed(inner(high(0))*2)
    for j in range(J):
        A=fs(W,j+1)
        tail=tuple(b+(r+1)*l+(r+1)*(r+2)+1 for r in range(j+1))
        assert counts(A)==p+tail
        K=high(j) if j else high(0,link=True)
        assert lc(A,d,T)==K
        if ref:
            u=q.image(A)
            assert u==val(K)
            assert q.native(X,j)==val(high(j))
            if j:assert u==q.native(X,j)
            else:assert q.cmp(q.native(X,0),u)<0 and q.cmp(u,q.native(X,1))<0
            stat['ordinal match' if j else 'first gap']+=1
        stat['steps']+=1
        for m in range(1,L+1):
            R=fs(A,m)
            if not j:z=high(0,m)
            elif m==1:z=high(j-1,link=True)
            else:z=q.native(K,m-1)
            assert lc(R,d,T)==z
            if ref:
                r=3-j if m==1 and j<=1 else 1
                assert q.image(R)==q.seed(inner(z)*r),(j,m,q.text(q.image(R)),q.text(q.seed(inner(z)*r)))
                stat['ordinal double']+=1
            stat['high double']+=1
    stat['families']+=1

if __name__=='__main__':
    B=base(35 if FULL else 9,12 if FULL else 6)
    for g in range(3,8 if FULL else 6):
        for t in range(1,6 if FULL else 4):
            test(g,t,B,12 if FULL else 6,7 if FULL else 4)
        print('g',g,dict(stat),flush=True)

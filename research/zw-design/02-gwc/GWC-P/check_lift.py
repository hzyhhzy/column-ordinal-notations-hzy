"""Copy a whole prefix inside a BMS reflection, including active high calls."""
from random import Random
from time import monotonic
from gwc_p import Col, expand, counts, via
from rule import Col as Tiny, expand as compact

R=Col()


def pack(A):
    if A is None:
        return None
    return tuple(Tiny(x.d,x.r,x.m,x.rows,x.hold,
                     x.wires[0][0] if x.active else 0,x.slots,x.wires[x.active:]) for x in A)


def shift(X,w,raise_roots):
    return tuple(x if x.d else
                 Col(rows=tuple(j+w for j in x.rows) or ((0,) if raise_roots else ())) for x in X)


def join(P,X):
    return P+shift(X,len(P),False)


def lift(P,X):
    return P+shift(X,len(P),True)


def mark(P):
    return P+(Col(rows=(0,0)),)


def cap(A,n):
    return (A and len(A)<=88 and all(len(x.rows)<=130 and len(x.slots)<=270 and
            len(x.wires)<=40 for x in A) and len(A)*(n+1)<=600)


def edges(A):
    for i,x in enumerate(A):
        if not x.d:
            assert len(x.rows)<=i
            assert all(0<=p<i and not A[p].d for p in x.rows)
        elif not x.m:
            a=i-1
            while A[a].d:
                assert A[a].d==x.d and not A[a].m
                a-=1
            assert len(A[a].rows)<=1
        else:
            assert A[i-1].m>0 or (len(A[i-1].rows)==2 and A[i-1].rows[0]==A[i-1].rows[1])


def sample(n=35000):
    rng=Random(52391)
    stop=monotonic()+140
    checked=marks=cuts=live=shifted=multi=recovered=0
    seeds=([(3,),(4,),(5,),(4,2,1),(4,3,1),(4,3,6),(4,2,8,2,2,2,1,1,2,1)])
    for seq in seeds:
        P=via(*seq)
        t=P
        for i in range(9):
            B=expand(mark(P),i)
            assert B==t
            assert counts(B)==tuple(c+j for j in range(i+1) for c in counts(P))
            t=lift(P,t)
    for _ in range(n):
        if checked>=n or monotonic()>stop:
            break
        d=rng.randint(4,9)
        seq=rng.choice((*seeds,(d,rng.randint(2,6),1,rng.randint(1,6)),
                         (d,rng.randint(2,9),rng.randint(4,17)),(d,2,rng.randint(7,13))))
        X=via(*seq)
        P=via(*rng.choice(seeds))
        for _ in range(70):
            j=rng.choice((0,0,1,1,1,1,2,2,2,3,4))
            if checked>=n or not cap(X,j):
                break
            edges(X)
            a=counts(X)
            x=X[-1]
            X0=expand(X,j)
            X1=expand(X,j+1)
            assert pack(X0)==compact(pack(X),j)
            assert X0==X1[:len(X0)]
            assert len(X0)==len(X)-1+j*(len(X1)-len(X0))
            if x.m:
                M=expand(X,5)
                digits=counts(M)[-5:]
                assert len(set(y-x for x,y in zip(digits,digits[1:])))==1
            b=counts(X0)
            assert b<a and (not j or x==R or b[len(a)-1]==a[-1]-1)
            W=lift(P,X)
            assert counts(W)==counts(P)+tuple(u+1 for u in a)
            if x!=R:
                assert expand(W,j)==lift(P,X0)
                assert expand(W,0)==lift(P,X[:-1])
            else:
                assert expand(W,j)==sumword(W[:-1],j+1)
            assert expand(join(P,X),j)==join(P,X0)
            if not x.d and x.rows:
                q=x.rows[-1]
                cuts+=int(any(u.d for u in X[q:-1]))
                shifted+=int(len(X[q].rows)==1 and x.rows[0]==q)
                marks+=int(x.rows==(q,q))
            live+=int(x.m>0)
            recovered+=int(x.m==1 and bool(x.wires))
            multi+=int(X.count(R)>1)
            checked+=1
            if X0 and (len(X0)>48 or rng.randrange(14)==0):
                X0=X0[:rng.randint(1,len(X0))]
            X=X0
    print(dict(steps=checked,marks=marks,cross=cuts,shifted=shifted,live=live,returns=recovered,multi=multi))
    assert checked==n and cuts and marks and shifted and live and recovered and multi


def sumword(A,n):
    return sum((shift(A,len(A)*i,False) for i in range(n)),())


if __name__=='__main__':
    sample()

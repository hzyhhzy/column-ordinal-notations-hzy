"""Copy a whole prefix inside a BMS reflection, including active high calls."""
from random import Random
from time import monotonic
from dataclasses import replace
from gwc_phi import Col, counts, expand, via, offers


R=Col()


def shift(X,w,raise_roots):
    return tuple(replace(x,rows=(tuple(j+w for j in x.rows) or
                                ((0,) if raise_roots and x==R else ())),
                         wires=tuple((t+w,s,f) for t,s,f in x.wires))
                 for x in X)


def join(P,X):
    return P+shift(X,len(P),False)


def lift(P,X):
    return P+shift(X,len(P),True)


def mark(P):
    return P+(Col(rows=(0,0)),)


def cap(A,n):
    if not A or len(A)*(n+1)>480:
        return False
    total=0
    seen=set()
    work=[A]
    while work:
        B=work.pop()
        if id(B) in seen:
            continue
        seen.add(id(B))
        total+=len(B)
        if total>1100 or len(B)>96:
            return False
        for x in B:
            if len(x.slots)>180 or len(x.wires)>24 or len(x.rows)>110:
                return False
            if x.a:
                work.append(x.a)
    return True


def equal(A,B):
    # Compare shared controls only once per pair.
    seen=set()
    work=[(A,B)]
    while work:
        A,B=work.pop()
        if A is B or (id(A),id(B)) in seen:
            continue
        seen.add((id(A),id(B)))
        if len(A)!=len(B):
            return False
        for x,y in zip(A,B):
            if x is y:
                continue
            if (x.rows,x.d,x.r,x.slots,x.wires)!=(y.rows,y.d,y.r,y.slots,y.wires):
                return False
            work.append((x.a,y.a))
    return True


def edges(A,seen=None):
    if seen is None:
        seen=set()
    if id(A) in seen:
        return
    seen.add(id(A))
    for i,x in enumerate(A):
        assert len(x.rows)<=i
        assert all(0<=p<i and (not A[p].d or A[p].r) for p in x.rows)
        if x.r:
            if x.a:
                assert x.a[0]==R and all((u.rows or u==R) for u in x.a)
                edges(x.a,seen)
            assert x.a or x.wires
            assert len(x.rows) in (1,2)
            assert all(0<abs(q)<=x.d for q in x.slots)
            for t,s,f in x.wires:
                assert 0<=t<i and A[t].a and A[t].d==x.d and A[t].r==x.r
                assert 0<=s<=x.r+2 and len(f)==len(A[t].slots)==len(set(f))
                for j,v in enumerate(f):
                    assert 0<=v<len(x.slots)
                    assert abs(A[t].slots[j])==abs(x.slots[v])
                    if A[t].slots[j]>0 and x.slots[v]>0:
                        assert j==v and A[t].slots[:j]==x.slots[:v]
                        assert all(f[k]==k or abs(x.slots[k])>x.slots[v] for k in range(j))
        elif x.d:
            a=i-1
            while A[a].d:
                assert A[a].d==x.d and not A[a].r
                a-=1
            assert len(A[a].rows)<=1


def sample(n=35000):
    rng=Random(52391)
    stop=monotonic()+140
    checked=marks=cuts=live=shifted=multi=recovered=0
    seeds=[(3,),(4,),(5,),(4,2,1),(4,3,1),(4,3,6),(4,2,3,1,4,3,2,2,1),(5,3,3,1,3,2,2,1,1)]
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
                         (d,rng.randint(2,9),rng.randint(4,17)),(d,2,rng.randint(7,13)),
                         (d,2,3,1,rng.randint(2,5),2,2),(d,2,3,1,3,2,2,1,1,1)))
        X=via(*seq)
        P=via(*rng.choice(seeds))
        for _ in range(46):
            j=rng.choice((0,0,1,1,1,1,2,2,2,3,4))
            if checked>=n or not cap(X,j):
                break
            edges(X)
            a=counts(X)
            x=X[-1]
            X0=expand(X,j)
            X1=expand(X,j+1)
            assert equal(X0,X1[:len(X0)])
            assert len(X0)==len(X)-1+j*(len(X1)-len(X0))
            if (x.d and not x.r) or x.a:
                M=expand(X,6)
                digits=counts(M)[-6:]
                delta=tuple(y-u for u,y in zip(digits,digits[1:]))
                if x.r:
                    assert all(v>0 for v in delta)
                    if not x.a[-1].rows:
                        assert len(set(delta))==1
                    while len(delta)>1:
                        delta=tuple(v-u for u,v in zip(delta,delta[1:]))
                        assert min(delta)>=0
                elif X[-2].d:
                    assert delta==(2,4,8,16,32)
                elif x.d==2:
                    assert all(y==2*u-counts(X[:-1])[-1]+1 for u,y in zip(digits,digits[1:]))
                else:
                    assert len(set(digits[1:]))==1
            if x.r and not x.a:
                Q=expand(X,4)
                w=(len(Q)-len(X)+1)//4
                z=counts(Q)[len(X)-1:]
                assert z==z[:w]*4
                assert w==1+len(offers(X,x))
            b=counts(X0)
            assert b<a and (not j or x==R or b[len(a)-1]==a[-1]-1)
            W=lift(P,X)
            assert counts(W)==counts(P)+tuple(u+1 for u in a)
            if x!=R:
                assert equal(expand(W,j),lift(P,X0))
                assert equal(expand(W,0),lift(P,X[:-1]))
            else:
                assert equal(expand(W,j),sumword(W[:-1],j+1))
            assert equal(expand(join(P,X),j),join(P,X0))
            if not x.d and x.rows:
                q=x.rows[-1]
                cuts+=int(any(u.d for u in X[q:-1]))
                shifted+=int(len(X[q].rows)==1 and x.rows[0]==q)
                marks+=int(x.rows==(q,q))
            live+=int(x.r>0)
            recovered+=int(x.r and not x.a)
            multi+=int(X.count(R)>1)
            checked+=1
            if X0 and (len(X0)>48 or rng.randrange(14)==0):
                X0=X0[:rng.randint(1,len(X0))]
            if X0 and x.r and not x.a and j and len(X0)>len(X) and rng.random()<0.6:
                X0=X0[:rng.randrange(len(X)+1,len(X0)+1)]
            X=X0
    print(dict(steps=checked,marks=marks,cross=cuts,shifted=shifted,live=live,returns=recovered,multi=multi))
    assert checked==n and cuts and marks and shifted and live and recovered and multi


def sumword(A,n):
    return sum((shift(A,len(A)*i,False) for i in range(n)),())


if __name__=='__main__':
    sample()

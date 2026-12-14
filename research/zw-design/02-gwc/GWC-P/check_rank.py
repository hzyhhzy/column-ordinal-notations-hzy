"""Independent finite checks for the low ordinal evaluation of GWC-P.

Ordinals below epsilon_0 are descending tuples of exponents, recursively.
This script never descends a large notation to exhaustion.
"""
from random import Random
from time import monotonic
from gwc_p import Col, base, chosen, direct, transmit, grow, expand, via, counts


def add(a,b):
    return (tuple(i for i in a if i>=b[0])+b) if b else a


def finite(n):
    return ((),)*n


O = ()
I = finite(1)
omega = (I,)
S = (finite(2),)


def J(k):
    return (add(I,k),)


def table(H):
    """Use the first spine and just one possible cut instead of enumerating children."""
    u = [O]
    e = [O]
    k = [O]
    p = [O]
    sums = [O]
    for j,x in enumerate(H[1:],1):
        assert 1<=x.m<=8
        f=x.wires[0][0] if x.active else 0
        assert not f or H[f].m>=x.m
        if x.m==8:
            assert not x.wires
        if x.active<len(x.wires):
            assert H[x.wires[x.active][0]].m==4, [(b.m,b.active,b.j,b.picked,tuple((t,s) for t,s,_ in b.wires)) for b in H]
        a = O
        if x.wires:
            q,s,_=chosen(H,x,max(0,x.m-2))
            t=x.wires[q][0]
            a=u[t]
            if q:
                assert q==2 and s==x.r+2
                assert H[f].m==4 and H[t].m in (6,7)
                a=add(u[f],(e[t],))
            elif f and x.active<len(x.wires):
                assert H[t].m in (6,7)
                a=add(u[x.wires[x.active][0]],(e[t],))
        p.append(a)
        host = base(x)
        if x.m==1:
            u.append(O)
            e.append(O)
            h=k[host]
            if x.hold and x.wires:
                h=add(h,(a,))
            k.append(h+I if host else O)
        else:
            if x.m==8:
                b=S
            elif x.m==7:
                b=add(e[f],omega)
            elif x.m==6 and f:
                b=add(e[f],I)
            else:
                b=finite(x.m-2)
            if x.m==5 and f and H[f].m==5 and x.active>1:
                t,s,_=x.wires[1]
                if H[t].m>=6:
                    assert x.j==0 and s==x.r+2
                    a=add(a,(e[t],))
            e.append(b)
            u.append(add(a,(b,)))
            k.append(add(k[host],(u[-1],)))
        sums.append(add(sums[-1],J(k[-1])))
    return u,e,k,p,sums


def test(N=10000):
    end=monotonic()+95
    rng=Random(577013)
    fresh=held=moved=live=0
    paths=([2,2,2,1,1,2,1],[2,1,2,2,1,1,2,1],
           [2,2,2,2,1,1,2,1],[4,3,2,1,1,2,1],[])
    for runs in range(N):
        if live>=N or monotonic()>end:
            break
        m=rng.choice((7,8))
        trail=list(rng.choice(paths if m==8 else (paths[0],paths[3],[])))
        A = via(rng.choice((4,5,7)),rng.randint(2,5),m+1)
        anchor=len(A)-1-m
        for step in range(32):
            if live>=N or not A[-1].m or len(A)>58 or len(A[-1].slots)>200:
                break
            H=A[anchor:]
            x=H[-1]
            u,e,k,p,sums=table(H)
            live+=1
            if x.hold:
                held+=1
            if x.active<len(x.wires):
                moved+=1
            if x.wires:
                q,s,_=chosen(H,x,max(0,x.m-2))
                fresh+=int(bool(q))
                y=x
                while y.m>2:
                    y=grow(H[:-1],y,1)[0]
                t=transmit(H,y)
                assert table(H[:-1]+(t,))[0][-1]==p[-1]
            if x.m==1:
                t=direct(H,x)
                z=table(H[:-1]+(t,))[2][-1] if t.m else O
                assert k[-1]==(z+I if t.m else O)
            else:
                ns=H[:-1]+grow(H[:-1],x,5)
                child=table(ns)
                Y=child[2][-5:]
                assert all(v<w for v,w in zip(Y,Y[1:])) and Y[-1]<k[-1]
                if x.m>2:
                    D=child[0][-5:]
                    assert child[3][-5]==p[-1]
                    assert all(v<w for v,w in zip(D,D[1:])) and D[-1]<u[-1]
                    assert all(t[-1]>=finite(x.m-3) for t in D)
                assert child[-1][-1]<sums[-1]
            n=trail.pop(0) if trail else rng.choice((1,1,1,2,2,2,3,4))
            A=expand(A,n)
    print(dict(records=live,crossings=fresh,holds=held,received=moved))
    assert live==N and fresh and held and moved


if __name__=='__main__':
    test()

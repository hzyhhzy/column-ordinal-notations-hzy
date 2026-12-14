"""Bounded seam tests, no proof by sampling."""
from random import Random
from time import monotonic
from gwc_d import Col, via, counts, expand
from rule import Col as Small, expand as short

R = Col()


def mul(P,X):
    return tuple(t for x in X for t in (P if x==R else (x,)))


def cap(A,n):
    return (0<len(A)<=88 and
            all(len(x.rows)<=130 and len(x.slots)<=270 and len(x.wires)<=40
                for x in A) and
            len(A)*(n+1)<=600)


def addr(x):
    if x.d==0:
        return (0,0)
    if x.r==0:
        return (x.d-1,int(x.d==1))
    return (x.d-2,x.r-int(x.d>2)+int(x.m==0))


def pack(A):
    if A is None:
        return None
    return tuple(Small(*addr(x),x.m,x.rows,x.p,x.b,x.hold,
                  x.wires[0][0] if x.active else 0,x.slots,x.wires[x.active:]) for x in A)


def trial(N,seed=83059):
    rnd = Random(seed)
    t = monotonic()
    done = roots = high = live = splits = cross = prev = 0
    for _ in range(N):
        if done>=N or monotonic()>t+120:
            break
        j = rnd.randint(3,8)
        q = rnd.choice((3,3,4,7,12,16))
        A = via(j) if q==3 or j==3 else via(j,rnd.randint(2,7),q)
        P = via(j)
        cases = [P,via(j+1,2,2),via(4,2,9,2,2,2,1,1,2,1,1)]
        for _ in range(63):
            if done>=N or monotonic()>t+120:
                break
            n = rnd.choice((0,0,1,1,1,1,2,2,2,3,4))
            if not cap(A,n):
                break
            a = counts(A)
            if a[-1]>1:
                for root in (P,rnd.choice(cases)):
                    assert not root[-1].rows
                    W = mul(root,A)
                    assert counts(W)==tuple(v for val in a for v in (counts(root) if val==1 else (val,)))
                    B = expand(W,n)
                    C = mul(root,expand(A,n))
                    assert B==C,(counts(root),a,n,counts(B),counts(C))
                    roots += int(A[-1].rows==(0,))
                    high += int(A[-1].d>=2)
                    live += int(A[-1].m>=1)
                    cross += int(root[-1].m>0)
            B = expand(A,n)
            C = expand(A,n+1)
            assert pack(B)==short(pack(A),n)
            assert B==C[:len(B)]
            assert len(B)==len(A)-1+n*(len(C)-len(B))
            b = counts(B)
            assert b<a and (not n or a[-1]==1 or b[len(a)-1]==a[-1]-1)
            splits += b.count(1)>1
            prev += A[-1].m==1 and bool(A[-1].wires)
            done+=1
            if len(B)>45 and n>0:
                B=B[:rnd.randint(1,len(B))]
            A=B
    print(dict(steps=done,roots=roots,high=high,active=live,base_active=cross,multi=splits,returns=prev))
    assert done==N and roots and high and live and cross and splits and prev


if __name__=='__main__':
    trial(30000)

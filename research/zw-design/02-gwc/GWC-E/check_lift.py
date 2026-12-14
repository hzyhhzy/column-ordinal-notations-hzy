"""Bounded checks of exponent lifting, including mixed type and depth."""
from dataclasses import replace
from random import Random
from time import monotonic
from gwc_e import Col, via, counts, expand
from check_product import cap

R=Col()


def lift(P,X):
    key=P[-1]
    return P+tuple(key if x==R else replace(x,h=x.h+1) for x in X)


def test(N):
    rng=Random(29643)
    done=cuts=active=towers=lower=multi=0
    deadline=monotonic()+140
    for s in range(3,14):
        P = via(s)
        for n in range(25):
            assert counts(via(s+1,2,n))==(1,s)+tuple(1+(s-1)*i for i in range(1,n+1))
            assert via(s+1,2,2)==lift(P,P)
            assert via(s+1,2,2,n)==lift(P,expand(P,n))
    for _ in range(N):
        if done>=N or monotonic()>=deadline:
            break
        s=rng.choice((3,3,3,4,4,5,8,11))
        P=X=via(s)
        if s>3:
            X=expand(X,rng.choice((2,2,3,5,7)))
            if rng.randrange(2):
                X=expand(X,rng.randint(1,13))
        for _ in range(40):
            if done>=N or not cap(X,4):
                break
            B=lift(P,X)
            assert counts(B)==(1,s)+tuple(c+s-1 for c in counts(X))
            n=rng.choice((0,1,1,1,2,2,3,4))
            Y=expand(X,n)
            if X[-1]==R:
                assert expand(B,0)==lift(P,Y)
            else:
                assert expand(B,n)==lift(P,Y)
            done+=1
            cuts+=X[-1].rows==(0,)
            active+=X[-1].m>0
            towers+=X[-1].m==0
            lower+=X[-1].h>1
            multi+=X.count(R)>1
            if len(Y)>=45 or (Y and rng.randrange(15)==0):
                Y=Y[:rng.randint(1,len(Y))]
            X=Y
    print(dict(steps=done,cuts=cuts,active=active,bars=towers,nested=lower,multiple_roots=multi))
    assert done==N and cuts and active and towers and lower and multi


if __name__=="__main__":
    test(32000)

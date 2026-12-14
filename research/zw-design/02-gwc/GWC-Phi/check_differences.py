"""Finite differences, cohort filtering and finite growth labels. Python 3.10+."""
from random import Random
from time import monotonic
from gwc_phi import counts, expand, via, offers, restore, cohort
from check_lift import cap


def diffs(s):
    while s:
        yield s
        s=[b-a for a,b in zip(s,s[1:])]


def degree(x):
    if not x.d:
        return max(0,len(x.rows)-1)
    if not x.r:
        return None
    F=x.a
    t=0
    while F:
        t+=1
        if not F[-1].rows:
            break
        if not F[-1].a:
            t+=1
            break
        F=F[-1].a
    return t


def table():
    checked=0
    for d in (2,3,5):
        for r in (1,2,5):
            A=via(d+2,r+1)
            assert counts(A)==(1,d+1)+(4,)*r
            old=[]
            for i in range(2,13):
                X=expand(A,i)
                assert counts(X)==(1,d+1)+(4,)*(r-1)+tuple(1+(2<<k) for k in range(i))
                L=counts(expand(X,14))
                v=[L[-15]]+list(L[-14:])
                if i==2:
                    assert v==[3+n for n in range(15)]
                else:
                    assert [v[j]-v[j-1]+1 for j in range(1,len(v))]==old[1:]
                old=v
                checked+=len(v)
            x=via(d+2,r+1,3,1,2,8)
            T=expand(x,1)[-1]
            assert len(T.wires)==7 and not T.a
            assert len({cohort(x,t) for t,_,_ in T.wires})==1
            assert len(tuple(offers(x,T)))==7
            for k,m in enumerate(offers(x,T)):
                y=restore(x,T,*m)
                assert len(y.wires)==k and len(y.a)==1
                assert y.slots==x[m[0]].slots
    print('closed row law',checked)


def probe(limit=10000):
    rng=Random(179)
    done=high=ordinary=terminal=blocks=0
    stop=monotonic()+125
    for _ in range(limit):
        if done>=limit or monotonic()>stop:
            break
        a=rng.choice([(3,rng.randrange(3,12)),(5,2,3,1,3,3,2,2,1,1),
                      (4,3,rng.randrange(2,9)), (6,3,3,1,rng.randrange(2,6),3)])
        A=via(*a)
        for _ in range(40):
            if done>=limit or not cap(A,3):
                break
            x=A[-1]
            k=degree(x)
            if k is not None and k<=12 and x.rows:
                m=k+4
                B=expand(A,m)
                if len(B)>4000:
                    break
                tail=counts(B)[len(A)-1:]
                delta=len(tail)//m
                assert len(tail)==m*delta
                assert tail[0]+1==counts(A)[-1]
                for j in range(delta):
                    steps=list(diffs(list(tail[j::delta])))
                    assert all(min(s)>=0 for s in steps)
                    assert not any(steps[k+1])
                    if not j and not x.d:
                        assert min(steps[k])>0
                    blocks+=1
                high+=int(bool(x.a))
                ordinary+=int(not x.d)
                terminal+=int(x.r and not x.a)
                done+=1
            z=rng.choice((0,1,1,1,2,2,2,3))
            A=expand(A,z)
            if len(A)>34 or (A and rng.random()<.09):
                A=A[:rng.randrange(1,len(A)+1)]
    print(dict(tests=done,streams=blocks,active=high,ordinary=ordinary,terminal=terminal))
    assert done==limit and min(high,ordinary,terminal)>0


if __name__=='__main__':
    table()
    probe()

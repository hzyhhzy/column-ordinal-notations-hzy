"""Bounded comparison of the standalone 17-line rule with the other definitions."""
from random import Random
from time import perf_counter
from mini import TOP,fs
from zwr import fs as ref
from digits import read
from bare import fs as numbers


def data(a):
    if a is None: return TOP
    return [(h,[(t[0],k,tuple(m)) for t,k,m in W]) for h,W in a]


def digits(a):
    return [h for h,W in a]


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O.")
    rng=Random(802733)
    start=perf_counter()
    recent=[TOP,[],[(1,[])]]
    steps=restores=pairwise=0
    for trial in range(750):
        a,b=TOP,None
        for j in range(18):
            if perf_counter()-start>35: raise TimeoutError('bounded mini tests')
            if not a or len(a)>57: break
            n=rng.randrange(2,10) if a==TOP else rng.choice([0,1,1,1,2,2,3,5])
            y=fs(a,n)
            z=ref(b,n)
            assert y==data(z) and y<a
            assert digits(y)==numbers(None if a==TOP else digits(a),n)
            steps+=1
            if j%3==2 and y:
                q=len(y)-rng.randrange(min(9,len(y)))
                y,z=y[:q],z[:q]
                assert y==data(read(digits(y)))
                restores+=1
            other=rng.choice(recent)
            for op in (lambda u,v:u<v,lambda u,v:u==v):
                assert op(y,other)==op(digits(y),digits(other))
                pairwise+=1
            a,b=y,z
            if len(recent)<30: recent.append(y)
            else: recent[rng.randrange(3,30)]=y
    print(steps,'steps',restores,'reparses',pairwise,'comparisons; %.3fs'%(perf_counter()-start))

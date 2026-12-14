"""Probe finite look-ahead. Fixed random seed, bounded indices and dimensions."""
from collections import Counter
from random import Random
from time import monotonic

from check_i import via, inspect, safe
from gwc_i import base, receiver, counts, expand

rng = Random(85641)
end = monotonic()+105
MAX = 1200


def typ(A):
    x = A[-1]
    if not x.h:
        return 'successor'
    if not x.d:
        return 'outer'
    if x.m < 0:
        if x.k:
            return 'local'
        if x.r>1:
            return 'grade'
        return 'row' if x.d>x.r else 'depth'
    if x.m==0:
        return 'bar'
    if x.m==1:
        j=len(A)-1
        while A[j].m>=0:
            j-=1
        if receiver(A[j:],x):
            return 'transfer'
        return 'call' if base(x) else 'single_return' if x.b else 'atom'
    if x.m==2:
        return 'low'+str(x.m)
    return 'grow'


def viable(A,n):
    if not A or len(A) > MAX:
        return False
    if n==0:
        return True
    if any(len(x.slots)>300 or len(x.wires)>70 for x in A):
        return False
    x=A[-1]
    if x.m==1:
        j=len(A)-1
        while A[j].m>=0:
            j-=1
        nr=1
        if n*max(2*nr,1)+len(A)>MAX:
            return False
        if nr*(len(x.wires)+1)*(len(x.slots)+1)>16000:
            return False
    return True


def trial(A,indices):
    k=len(indices)
    rows=[]
    m=2*k+5 if typ(A)=='grade' else k+5
    for n in (m,m+1,m+2,m+3,m+5):
        if not viable(A,n):
            return
        B=expand(A,n)
        signs=[]
        for j in indices:
            if not viable(B,j):
                return
            signs.append(typ(B))
            B=expand(B,j)
        if len(B)>MAX:
            return
        data=counts(B)
        rows.append((n,tuple(signs),len(B),sum(len(x.slots) for x in B),
                     sum(len(x.wires) for x in B),sum(data)))
    a,b=rows[:2]
    slope=b[2]-a[2]
    width=len(expand(A,1))-len(A)+1
    assert slope>=width>0 and slope%width==0,(A,indices,rows)
    for r in rows[2:]:
        t=r[0]-a[0]
        assert a[1]==b[1]==r[1],(counts(A),indices,rows)
        assert all(r[l]==a[l]+t*(b[l]-a[l]) for l in (2,3,4)),(counts(A),indices,rows)
        assert r[5]==a[5]+t*(b[5]-a[5])+(t*(t-1)//2)*(rows[2][5]-2*b[5]+a[5]),(counts(A),indices,rows)
    return slope//width


def run(count):
    histogram=Counter()
    z=0
    for i in range(4*count):
        if z>=count or monotonic()>end:
            break
        n=rng.randrange(3,9)
        kind=i%9
        if kind==0:
            A=via(n)
        elif kind==1:
            A=via(n,2)
        elif kind==2:
            A=via(n,3+rng.randrange(6))
        elif kind==3:
            A=via(n,3,2,rng.randrange(1,4))
        elif kind==4:
            A=via(3,2,3)
        elif kind==5:
            A=via(n,3,2)
        elif kind==6:
            A=via(n,3,3)
        elif kind==7:
            A=via(n,3,4+rng.randrange(4))
        else:
            A=via(n,3+rng.randrange(3),6+rng.randrange(4),2,2)
        for t in range(24):
            if z>=count or not safe(A) or monotonic()>end:
                break
            if A[-1].h:
                indices=[rng.choice((0,0,0,1,1,1,1,2,2,3,6)) for j in range(rng.randint(1,10))]
                folds=trial(A,indices)
                if folds:
                    histogram[typ(A)]+=1
                    histogram['copies' if folds>1 else 'single']+=1
                    z+=1
            if not A:
                break
            x=A[-1]
            A=expand(A,rng.choice((1,2,2,3)) if x.m>2 else rng.choice((0,1,1,1,2)))
    assert z==count,(z,histogram)
    print(z,dict(histogram))


if __name__=='__main__':
    run(5400)

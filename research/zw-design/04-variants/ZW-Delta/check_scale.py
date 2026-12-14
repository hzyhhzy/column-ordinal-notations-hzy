"""Unit change, direct reading and commutation with [n], checked on real columns."""
from check_omega import read
import zw_delta1 as R
from multiples import seed,compact
from scale import encode,decode,shift,step
from itertools import combinations_with_replacement
import random,time

def check(A,B,e,n):
    v=encode(A,e)
    assert decode(A,v)==e
    a=read(v,R)
    assert R.key(a)[1]==v
    assert len(v)==len(A)+e[0]+len(e)-1+int(A==[1,2] and bool(e[0]))
    q=shift(A,B,v)
    assert shift(B,A,q)==v
    b=read(q,R)
    assert R.key(b)[1]==q
    if e[-1] and A!=[1,2] and B!=[1,2]:
        expected=step(e,n)
        y=R.key(R.fs(a,n))[1]
        z=R.key(R.fs(b,n))[1]
        assert y==encode(A,expected) and z==encode(B,expected)
        assert shift(A,B,y)==z
        return 1
    return 0

if __name__=='__main__':
    clock=time.monotonic()
    r=random.Random(8587879)
    bases=[[1,2]]+[seed(t+2)+list(range(t+2,1,-1)) for t in range(1,13)]
    bases+=[compact(h,[j]) for j in range(1,9) for h in range(3,12)]
    bases+=[[1,2,2]+list(range(3,t+3)) for t in range(1,9)]
    count=paired=0
    for k in range(1,7):
        for s in combinations_with_replacement(range(8),k):
            e=list(reversed(s))
            A,B=r.sample(bases,2)
            paired+=check(A,B,e,r.randint(0,5))
            count+=1
    for i in range(1300):
        A,B=r.sample(bases[1:],2)
        e=sorted([r.randint(1,18) for j in range(r.randint(1,16))],reverse=True)
        paired+=check(A,B,e,r.randint(0,9))
        count+=1
    print('bases',len(bases),'word pairs',count,'matching steps',paired,'seconds',round(time.monotonic()-clock,2))

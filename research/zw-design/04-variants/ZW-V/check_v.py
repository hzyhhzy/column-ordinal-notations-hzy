"""Bounded enumeration by true encoded length for the independent ZW-V core."""
from functools import cmp_to_key
import sys,time,random
from support import G,read_r,from_code,text,size,islim,examples,W,E
from zw_v import cmp,phi,fs,raw,one,key,code

def labels(k):
    a=raw(None,k)
    while len(a)>0:
        if len(a)==k:yield a
        a=raw(a,k-len(a)+1)[:k]
    if k==0:yield []

def universe(n):
    sums=[[[]]]
    primes=[[]]
    for k in range(1,n+1):
        p=[(None,u) for u in labels(k-1)]
        for j in range(k):
            for a in sums[j]:
                for b in sums[k-1-j]:
                    t=phi(a,b)
                    if len(t)==1 and t[0][0] is a and t[0][1] is b:p.append((a,b))
        primes.append(p)
        z=[[t]+rest for j in range(1,k+1) for t in primes[j] for rest in sums[k-j]
           if not rest or cmp([t],rest[:1])>=0]
        sums.append(z)
    return sums

def valid(t):
    assert code(from_code(code(t)))==code(t)
    assert size(t)==len(code(t))

def check(x,range_n=6):
    valid(x)
    assert cmp(x,x)==0
    if not islim(x):
        assert fs(x,4)==x[:-1]
        return
    a=fs(x,0)
    valid(a)
    sizes=[]
    for n in range(1,range_n+1):
        b=fs(x,n)
        assert cmp(a,b)<0 and cmp(b,x)<0 and cmp(x,b)>0
        valid(b)
        sizes.append(size(b))
        s=size(x)
        assert sizes[-1]<=n*s+s*s,(text(x),text(b),n)
        a=b
    assert all(sizes[j]+sizes[j-2]==2*sizes[j-1] for j in range(2,len(sizes))),(text(x),sizes)
    assert sizes[1]>sizes[0]
    return sizes[2]-sizes[1]!=sizes[1]-sizes[0]

def randomized(count):
    r=random.Random(8801)
    bank=[[],one,G(0),G(1),*examples().values()]
    for _ in range(count):
        a=r.choice(bank)
        b=r.choice(bank)
        k=r.randrange(8)
        if k==0:x=a+one
        elif k==1:x=fs(a,r.randrange(1,5))
        elif k==2:x=W(a)
        elif k==3:x=E(a)
        else:x=phi(a,b)
        if size(x)>48:continue
        if k>3 and not (not b and len(a)==1 and a[0][0] is None) and x!=b:
            assert size(x)==size(a)+size(b)+1
        check(x,5)
        bank.append(x)
    return len(bank)

def main():
    t0=time.monotonic()
    n=int(sys.argv[1]) if len(sys.argv)>1 else 5
    assert 3<=n<=7
    total=universe(n)
    print('counts',[len(t) for t in total],flush=True)
    words=sorted(sum(total,[]),key=cmp_to_key(cmp))
    assert len({tuple(code(x)) for x in words})==len(words)
    early=0
    for i,x in enumerate(words):
        if i:assert cmp(words[i-1],x)<0
        early+=bool(check(x))
        if i%1000==0:assert time.monotonic()-t0<150
    for x in examples().values():check(x,10)
    for j in range(12):
        y=G(j)
        assert phi(y,[])==y and W(y)==y and E(y)==y
    x=W(one)
    for k in range(32):
        assert size(x)==2+2*k
        for j in [1,2,3,7,10]:
            assert size(fs(x,j))==j+1+2*k*k+5*k
        x=phi(x,one)
    print('quadratic family',32*5)
    print('total',len(words),'initial adjustments',early,'random bank',randomized(1400))
    print('OK',round(time.monotonic()-t0,2),'seconds')
if __name__=='__main__':main()

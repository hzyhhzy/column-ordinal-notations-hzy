"""Interval test for the shortness theorem in size.zh-CN.md.
For every selected limit term a and n, check ALL smaller selected b of size <= n.
The extremal b suffices. Some b can have many more digits than n.
"""
from collections import Counter
import sys,hashlib
import recursive as q
from shortness import measure,size
from rule import seed
from support import gen,read,counts,fs
if not __debug__:raise RuntimeError('Run without -O')
full='--full' in sys.argv
bound=8 if full else 6
levels=(1,2,3,4,5,6,7,8) if full else (1,2,3,4,5)
H=hashlib.sha256()
stat=Counter()
special=[q.fixed(i) for i in (0,1,2,3,5,8,11)]
for t in [q.ONE,q.OMEGA,q.E0,q.MU,q.fixed(3)]:
    special.extend([t*i for i in (2,3,5,7,9)])
    special.extend([q.tower(q.product(t,t) if t!=q.ONE else q.ONE,i) for i in (2,3,4,6,7)])
special.extend([q.parse(s) for s in ['()(1^F7)(1)(2,1^F7)','()(1^F3,1^F0)','()(1^F1)(2^F0)(3^w)',
    '()(1^F2)(1)(2,1^F2)(2)','()(1^()(1^F0)(1)(2,1)(3,2))']])

def grid(W):
    terms={counts(A) for A in gen(W,4)}
    terms.add(())
    for x in special:terms.add(q.inverse(x))
    return sorted(terms)

def bounds():
    B=grid(bound)
    amount=[0]*(levels[-1]+1)
    largest=[None]*len(amount)
    global_amount=amount.copy();global_largest=largest.copy()
    total=[0]*len(amount)
    span=Counter()
    for j,c in enumerate(B):
        A=read(c)
        if j%25000==0:print('word',j,'of',len(B),flush=True)
        stat['words']+=1
        if c==(1,5):amount,largest=global_amount,global_largest
        if c and c[-1]>1:
            stat['limit mothers']+=1
            for n in levels:
                if not amount[n]:continue
                T=fs(A,n)
                t=counts(T)
                x=q.image(T)
                m=size(x,c==(1,5))
                if t<=largest[n] or m<=n:
                    raise AssertionError((c,n,t,largest[n],m,q.text(x)))
                stat['intervals']+=1
                stat['boundary attained']+=m==n+1
                total[n]+=amount[n]
                H.update((str((c,n,t,m,largest[n]))+'\n').encode('ascii'))
        if c==(1,5):break
        Y=q.image(A)
        u,i=measure(Y)
        span[u]+=1
        for n in levels:
            if u>n:continue
            amount[n]+=1
            largest[n]=c
            if i+2<=n:
                global_amount[n]+=1
                global_largest[n]=c
    print('admissible local widths',sorted(span.items()))
    print('ordered pairs by index',total[1:])
    stat['pairs']=sum(total)
    print(dict(stat))
    print(H.hexdigest())

def scale():
    for X in special:
        for p in [q.E0,q.LAMBDA,q.MU,q.fixed(4),q.fixed(10)]:
            y=q.left_product(p,X)
            assert size(y)>=size(X) and size(y,True)>=size(X,True),(q.text(X),q.text(y))
            stat['multiplications']+=1

if __name__=='__main__':
    scale()
    bounds()

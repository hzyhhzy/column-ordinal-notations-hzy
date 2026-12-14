"""Finite-difference audit for Fold-BM. Run with python -B differences.py."""
from collections import Counter
from fold_bm import fs, counts, tag, parts
from widths import digits
from verify import words

def delta(v):
    return tuple(y-x for x,y in zip(v,v[1:]))

def newton(v):
    a=[]
    while v:
        a.append(v[0])
        v=delta(v)
    return tuple(a)

def depth(h):
    n=0
    while h!=tag(0):
        h=parts(h,1)[0]
        n+=1
    return n

def sequences(A,order):
    j=len(A)-2
    b,r=A[-1][-1]
    m=len(A)-1-b
    n=order+j
    x=r[-1]
    a,G=x
    fixed=x==tag(0)
    p=0 if fixed else 1 if G and not G[-1] else 2
    if p==2:
        bases=[1+depth(parts(x,i)[0]) for i in range(1,n+1)]
        assert min(delta(bases))>0
        assert all(z==0 for z in delta(delta(bases[j:])))
    u=digits(fs(A,n))
    for k in range(m):
        t=u[b+k::m]
        assert len(t)==n+1
        d=delta(t)
        assert min(d)>=0 and min(delta(d))>=0
        assert min(d)>0 or max(d)==0
        coeff=newton(t[0 if fixed else j:])
        assert min(coeff)>=0
        if not fixed and max(d)>0: assert min(coeff)>0
        if fixed and 0 in coeff: assert not any(coeff[coeff.index(0):])
        yield p,k,t,newton(t)

def audit(w,s,order):
    cases=Counter()
    negative=Counter()
    witness=None
    for A in words(w,s):
        if not A[-1]: continue
        for kind,k,t,z in sequences(A,order):
            cases[kind]+=1
            if min(z)<0:
                negative[kind]+=1
                if witness is None:
                    witness=counts(A),k,t,z
    print('width,second,order:',w,s,order,'fixed,repeat,rising',dict(cases),
          'negative at start',dict(negative),'first',witness,flush=True)

def top():
    for a in range(1,6):
        X=fs(None,a+2)
        f=digits(fs(X,12))
        b=lambda k:(3*k-1 if a==1 else (a+1)+(k-1)*(a+3))
        assert f==tuple(1+sum(b(k)**(i-k+1) for k in range(1,i+1)) for i in range(13))
    assert digits(fs(fs(None,2),18))==tuple(2**i for i in range(19))
    print('Tower counts passed.',flush=True)

if __name__=='__main__':
    top()
    audit(7,2,7)
    audit(5,3,7)
    audit(4,5,6)

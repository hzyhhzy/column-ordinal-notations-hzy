"""ZW-r: exact relative coefficients at a high seed, without ordinal arithmetic.
The compressed records here are proved in multiples.zh-CN.md. They are tested
by rebuilding the same words with the original ZW-r columns.
"""
from multiples import seed,triangular
from itertools import count

ATOM=-2
U=-1
def C(p):
    return [(i,i>0) for i in range(-1,p)]

def degree(t):
    if t==ATOM:return -1
    if t==U:return 0
    top=max(i for i,_ in t)
    live=max((i for i,a in t if a),default=0)
    return (triangular(top) if top>=0 else 0)+live+1

def blocks(t):
    while True:
        yield ATOM
        for i,a in t:
            if i<0:yield U
            elif not a:yield C(i)
            else:yield C(i)+[(j,b and j<i) for j,b in t]

def plus(v,k):
    if k<0:return v
    i=len(v)
    while i and v[i-1]<k:i-=1
    return v[:i]+[k]

def digit(t,h):return 1 if t==ATOM else h if t==U else 2

def check_exponents(e):
    if not e or any(type(j)!=int or j<0 for j in e) or sorted(e,reverse=True)!=e:
        raise ValueError('expected a nonempty nonincreasing list of natural numbers')

def old_polynomial(h,exponents):
    e=list(exponents)
    check_exponents(e)
    ans=seed(h)
    if e==[0]:return ans
    ans.append(h)
    s=[0,0]
    stream=map(C,count())
    while s!=e:
        t=next(stream)
        b=plus(s,degree(t))
        if b>e:
            assert digit(t,h)==2
            stream=blocks(t)
        else:
            s=b
            ans.append(digit(t,h))
    return ans

def trace_old(h,word):
    v=list(word)
    a=seed(h)
    if v==a:return [0],[]
    if v[:h+1]!=a+[h]:raise ValueError('expected the duplicated seed')
    s=[0,0]
    stream=map(C,count())
    seen=[]
    for c in v[h+1:]:
        t=next(stream)
        if c==1 and digit(t,h)==2:
            stream=blocks(t)
            t=next(stream)
        if digit(t,h)!=c:raise ValueError('unexpected digit in polynomial')
        s=plus(s,degree(t))
        seen.append(t)
    if v[-1]==1:raise ValueError('nonzero remainder after the coefficient')
    return s,seen

def parse_old(h,word):
    v=list(word)
    s,_=trace_old(h,v)
    if old_polynomial(h,s)!=v:raise ValueError('not a normalized coefficient')
    return s

if __name__=='__main__':
    import sys
    if len(sys.argv)<4 or sys.argv[1] not in ('write','read'):
        raise SystemExit('polynomial_r.py write 6 4,3,3,1,0  or  read 6 COUNTS')
    f=old_polynomial if sys.argv[1]=='write' else parse_old
    print(','.join(map(str,f(int(sys.argv[2]),[int(i) for i in ' '.join(sys.argv[3:]).replace(',',' ').split()]))))

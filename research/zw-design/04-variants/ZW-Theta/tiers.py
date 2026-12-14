"""Rank the six row patterns in polynomial.zh-CN.md without using step, fs or calls.
The allowed interval is checked by the caller. Coefficients are stored in unary.
"""
from zw_theta import one

INF=float('inf')
def plus_power(h,i):
    return tuple(j for j in h if j>=i)+(i,)

def sum_cnf(x,y):
    return tuple(i for i in x if i>=y[0])+y if y else x

def active(x):
    return [w for w in x[2] if w[3]]

def level(x):
    i=1
    while True:
        assert x[0]==2*one
        w=active(x)
        assert w and w[0][3]==2
        if len(w)==1:return i
        assert len(w)==2 and w[1][3]==3
        x=w[1]
        i+=1

def shape(x):
    a=x[0]
    w=active(x)
    if a==3*one:
        if not w:return 'T',1,0
        assert len(w)==1 and w[0][3] in (1,2)
        return ('Z',0,0) if w[0][3]==2 else ('T',level(w[0])+1,0)
    assert a==2*one
    if w and w[0][0]==3*one:
        assert w[0][3]==3 and len(w)<=2
        return 'B',level(w[1])+1 if len(w)>1 else 1,0
    if w and w[0][3]==2:return 'C',level(x),0
    k=0
    while w and w[-1][3]==3:
        w=active(w[-1])
        k+=1
    if not w:return 'J',0,k
    assert len(w)==1 and w[0][3]==1
    return 'D',level(w[0]),k

def rank(pattern):
    t,i,k=pattern
    if t=='Z':return (INF,)
    if t=='J':return (0,)*(k+1)
    return (i,)*(k+1)+(0,)*'TBCD'.index(t)

def group(S):
    g=()
    for x in S:g=sum_cnf(g,rank(shape(x)))
    return g

def degree(M):
    h=()
    for S in M:h=plus_power(h,group(S))
    return h

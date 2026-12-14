"""Universal scaling law for the 32-line system. Hypothesis on A is mathematical:
A is the standard word for P=X*omega, X>0. Neither function decides this premise.
Example: python -B -S scale.py 1,2,3,3,2 4,3,3,1,0
"""
from sys import argv

def encode(A,e):
    A,e=list(A),list(e)
    if not A or A[-1]<2:raise ValueError('need a nonzero limit base P=X*omega')
    if not e or any(type(t)!=int or t<0 for t in e) or e!=sorted(e,reverse=True):
        raise ValueError('expected nonempty nonincreasing natural exponents')
    d=A[-1]
    return A+([d] if A==[1,2] and e[0] else [])+list(range(d+1,d+1+e[0]))+[d+t for t in e[1:]]

def decode(A,V):
    A,V=list(A),list(V)
    if not A or V[:len(A)]!=A:raise ValueError('wrong base prefix')
    y=V[len(A):]
    d=A[-1]
    if A==[1,2] and len(y)>=2 and y[:2]==[2,3]:y=y[1:]
    j=0
    while j<len(y) and y[j]==d+j+1:j+=1
    e=[j]+[v-d for v in y[j:]]
    if encode(A,e)!=V:raise ValueError('not a relative polynomial')
    return e

def shift(A,B,V):
    """Replace the units A by B, keeping the same relative coefficient."""
    return encode(B,decode(A,V))

def step(e,n):
    if not e or not e[-1]:raise ValueError('the coefficient must be a limit')
    if n<0:raise ValueError('n >= 0 required')
    return list(e[:-1])+[e[-1]-1]*(n+(len(e)==1))

if __name__=='__main__':
    if len(argv)!=3:raise SystemExit('scale.py 1,2,3,3,2 4,3,3,1,0')
    A,e=([int(i) for i in u.split(',')] for u in argv[1:])
    v=encode(A,e)
    assert decode(A,v)==e
    print('assuming P = X*omega with X > 0')
    print(','.join(map(str,v)))

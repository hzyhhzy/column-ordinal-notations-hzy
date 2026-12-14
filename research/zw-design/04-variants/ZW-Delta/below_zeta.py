"""Ordinals below zeta_0. A CNF is a decreasing tuple of principal terms.
(0,x) is omega^x, (1,x) is epsilon_x. No polynomial or rank oracle.
Use the constructors on actual smaller ordinal expressions. The output matrices
use zero-padded triples, omitting zeroes in the printed format.
"""
from functools import lru_cache
cached=lru_cache(maxsize=120000)
Z=(0,0,0)
A=(1,1,0)
B=(2,1,0)
H=(1,1,1)
ONE=((0,()),)

def eps(x): return ((1,x),)
def E(x): return x if len(x)==1 and x[0][0] else ((0,x),)
def deg(t): return (t,) if t[0] else t[1]
def finite(x):return not x or x[0]==ONE[0]

@cached
def cmp(x,y):
    for a,b in zip(x,y):
        if a==b:continue
        if a[0]==b[0]: return cmp(a[1],b[1])
        if a[0]==0: return cmp(a[1],(b,))
        return cmp((a,),b[1])
    return (len(x)>len(y))-(len(x)<len(y))

def add(x,y):
    if not y:return x
    k=len(x)
    while k and cmp((x[k-1],),(y[0],))<0:k-=1
    return x[:k]+y

def tail(x,y):
    assert cmp(x,y)<=0
    k=0
    while k<len(x) and x[k]==y[k]:k+=1
    out=y[k:]
    assert add(x,out)==y
    return out

def under(x):
    while x:
        if x[0][0]: return x[:1]
        x=x[0][1]
    return ()

def W(x):return E(deg(x[0])+ONE) if x else ()   # x times omega
def F(x):return E(W(x))
def G(x):return eps(F(F(x)))
def up(m,d=1):return tuple((a+d,b,c) for a,b,c in m)
def fmt(m):
    return ' '.join(('('+','.join(map(str,c))+')' if max(c)>=10
                     else ''.join(map(str,c)).rstrip("0") or '0') for c in m) or 'empty'

@cached
def encode(x,plus):
    if not x:return ()
    if len(x)>1:
        return sum((encode((t,),plus) for t in x),())
    op,a=x[0]
    if not op:
        if not a:return (Z,)
        e=under(a)
        p=encode(e,plus) if e else (Z,)
        b=e
        if plus:
            while cmp(W(E(b)),a)<=0:
                b=W(E(b))
                p+=(A,)
        return p+up(encode(tail(b,a),plus))
    if not plus:
        g=a+ONE if finite(a) else a
        return (Z,)+sum(((A,)+up(encode(deg(t),False),2) for t in g),())
    eta=()
    out=(Z,H)
    while True:
        nxt=F(F(eps(eta)))
        if cmp(nxt,a)>0:break
        eta=nxt
        out+=(A,B)
    for t in tail(eta,a):
        u=deg(t)
        out+=(A,)+up(encode(u+ONE if finite(u) else u,True),2)
    return out

def demo():
    x=eps(())
    for k in range(5):
        print('G',k,len(encode(x,False)),len(encode(x,True)))
        if k==2:
            print('BM4',fmt(encode(x,False)))
            print('+1D',fmt(encode(x,True)))
        x=G(x)
    x=eps(())
    for k in range(10):
        assert len(encode(x,False))==2*k+2
        assert len(encode(x,True))==(k+1)**2+1
        x=eps(x)
    x=ONE
    for k in range(16):
        if k>=2:assert len(encode(x,True))==1+k*(k-1)//2
        x=E(x)
if __name__=='__main__':demo()

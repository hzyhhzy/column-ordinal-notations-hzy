"""PiBMS parent tables and their exact count notation. Python 3.10+."""
from functools import lru_cache
from rule import fs,leaf,child,prev,key,seed

@lru_cache(maxsize=32768)
def end(h):
    return leaf(h)

@lru_cache(maxsize=16384)
def strip(h,a):
    n=0
    donor=[]
    while h!=a:
        n+=1
        if end(h):
            h=prev(h)
            donor.append(h)
        else:
            i=0
            while key(child(h,i))<=key(a):i+=1
            h=child(h,i)
    return n,tuple(donor)

@lru_cache(maxsize=65536)
def cost(A,a=()):
    total=0
    lo=()
    for h,p in A[-1]:
        if key(h)>key(a):
            u,L=strip(h,max(lo,a,key=key))
            total+=u+sum(cost(A[:p+1],r) for r in L)
        lo=h
    return total

def digit(A):return 1+cost(A)

def counts(A):
    if A is None:return None
    return tuple(digit(A[:i+1]) for i in range(len(A)))

def view(A):
    return 'TOP' if A is None else ','.join(map(str,counts(A))) or '0'

def walk(p,A=None):
    for n in p:
        if type(n) is not int or n<0:raise ValueError(n)
        A=fs(A,n)
    return A

def read(C):
    if C is None:return None
    if not C:return ()
    if C[0]!=1 or any(type(i) is not int or i<1 for i in C):raise ValueError(C)
    if len(C)==1:return ((),)
    B=seed(C[1]-1)
    for j in range(1,len(C)):
        if j>=len(B) or digit(B[:j+1])<C[j]:raise ValueError((j,C))
        for t in range(digit(B[:j+1])-C[j],0,-1):B=fs(B[:j+1],len(C)-j if t==1 else 1)
    return B[:len(C)]

def gen(w,m):
    def go(A,S):
        k=len(A)
        while k<len(S):
            T=S[:k+1]
            yield T
            if k+1<w:yield from go(T,S)
            if not T[-1]:break
            S=fs(T,w-k)
    if w:
        yield ((),)
        if w>=2:yield from go(((),),fs(None,m))

def naive(A):
    k=1
    while A[-1]:
        A=fs(A,1)[:len(A)]
        k+=1
    return k

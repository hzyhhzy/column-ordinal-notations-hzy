"""PiBMS parent tables and their exact count notation. Python 3.10+."""
from functools import lru_cache
import rule
from rule import leaf,branch,child,prev,key,seed

class Many:
    """Replayable batch. len is capped at two, iteration is exact even far past the first pair."""
    def __init__(self,X,j):self.X,self.j=X,j
    def __len__(self):return 2
    def __iter__(self):
        for x in self.X:
            if self.j>=0 or x[0]==2:yield from rule.choices(*x,self.j)

def collect(X,j):
    g=Many(X,j)
    it=iter(g)
    a=next(it,None)
    if a is None:return []
    return [a] if next(it,None) is None else g

def factor_depth(x,memo=None):
    """Number of zero branches from one factor to the unit."""
    if type(x)==tuple:
        A,T=x
        if not A:return 1
        return sum(zero_cost(T,h,Y[i-1][0] if i else (),memo)
                   for Y in A for i,(h,p) in enumerate(Y))
    if len(x)>1:return 1
    v=0
    g,V,W=x[0]
    if g==1:return 1
    while W and W[-1][1]==3:
        v+=g-1
        g,V,W=W[-1][0]
    return v+g-int(bool(W and rule.choices(2,V,W,0)))

def location(T,h,memo):
    """Keep every owner alive until this top-level distance query returns."""
    a=(h[0],id(T) if h[0]<0 else 0)
    if a not in memo:
        D=T if h[0]<0 else [[(h[0],[],[])]] if h[0] else []
        memo[a]=[D,{},None]
    z=memo[a]
    for i in h[1:]:
        if i not in z[1]:z[1][i]=[branch(z[0],i,lambda h,R:not location(R,h,memo)[0],collect),{},None]
        z=z[1][i]
    return z

def state_depth(T,h,memo=None):
    q=len(h)
    while q>1 and not h[q-1]:q-=1
    if memo is None:memo={}
    z=location(T,h[:q],memo)
    if z[2] is None:z[2]=sum(factor_depth(x,memo) for x in z[0])
    return z[2]-(len(h)-q)

def zero_cost(T,h,a=(),memo=None):
    if memo is None:memo={}
    z=0
    while h!=a:
        r=prev(h)
        if key(r)>=key(a):
            z+=1+state_depth(T,h,memo)
            h=r
        else:
            h=first_above(h,a)
            z+=1
    return z

@lru_cache(maxsize=16384)
def distance(h):
    j=len(h)
    while j>1 and h[j-1]==0:j-=1
    return distance(h[:j])-(len(h)-j) if j<len(h) else state_depth((),h)

@lru_cache(maxsize=32768)
def end(h):
    return distance(h)==0 if len(h)>6 else leaf(h)

def fast_test(h,T):return leaf(h,T) if T or h[0]<0 else end(h)

def fs(A,n,T=()):return rule.fs(A,n,T,fast_test)

def first_above(h,a):
    i=0
    while key(child(h,i))<=key(a):i+=1
    return child(h,i)

@lru_cache(maxsize=16384)
def strip(h,a):
    n=0
    donor=[]
    while h!=a:
        r=prev(h)
        if key(r)>=key(a):
            n+=distance(h)+1
            donor.append(r)
            h=r
        else:
            h=first_above(h,a)
            n+=1
    return n,tuple(donor)

def lower(A,t):
    """Keep the old width for t countdown steps, skipping whole donor intervals."""
    Y=A[-1]
    while t:
        h,p=Y[-1]
        C=Y[:-1]
        lo=C[-1][0] if C else ()
        r=prev(h)
        if key(r)<key(lo):
            Y=C+((first_above(h,lo),p),)
            t-=1
            continue
        d=distance(h)
        if t<=d:
            a=(h[0]-t,) if len(h)==1 else h+(0,)*t
            Y=C+((a,p),)
            break
        t-=d+1
        Y=C+(((r,p),) if r!=lo else ())
        b=cost(A[:p+1],r)
        if t>=b:t-=b
        else:Y+=tuple((u,v) for u,v in A[p] if key(u)>key(r))
    return A[:-1]+(Y,)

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
        t=digit(B[:j+1])-C[j]
        if t:
            X=lower(B[:j+1],t-1)
            h,p=X[-1][-1]
            w=j-p if end(h) else 1
            B=fs(X,1+(len(C)-1-j)//w)[:len(C)]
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

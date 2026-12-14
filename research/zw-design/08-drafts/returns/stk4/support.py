"""Counting and a shared evaluator of rule.py. No external packages.

The textbook evaluator uses plain lists. This one caches a record once,
implements the same maps with tuples, and skips long runs of zero steps.
A path (g, i, j, ...) starts at root g. The empty path is 0 and None is TOP.
"""
from functools import lru_cache
from math import comb
import rule

def simple_counts(A):
    """Independent literal check. For small cases only."""
    if A is None:return None
    digits=[]
    for T in A:
        k=0
        while T is not None:
            k+=1
            T=rule.step(T,0)
        digits.append(k)
    return tuple(digits)

def simple_read(C):
    if C is None:return None
    if not C:return []
    if any(type(x)!=int or x<1 for x in C):raise ValueError(C)
    A=rule.fs(None,C[0]+1)
    for i,c in enumerate(C):
        if len(A)<=i:raise ValueError(C)
        k=simple_counts(A[i:i+1])[0]-c
        if k<0:raise ValueError(C)
        if k:
            S=A[i]
            for _ in range(k-1):S=rule.step(S,0)
            A=A[:i]+[rule.step(S,j) for j in range(len(C)-i)]
    return A[:len(C)]

class Record:
    """Internals of a nonzero command. A zero command is None. Brackets are tuples."""
    __slots__='g','V','W','spine','args'
    def __init__(self,g,V=(),W=()):
        self.g,self.V,self.W=g,V,W
        self.spine=[]
        self.args=None
    def grow(self,i):
        if not self.spine:self.spine.append(Record(self.g-1,self.V,self.W))
        while len(self.spine)<=i:
            p=self.spine[-1]
            self.spine.append(Record(self.g-1,self.V+(1,2),self.W+((p,3,tuple(range(len(p.V)))),)))
        return (self.spine[0],)+tuple(t for m in self.spine[1:i+1] for t in (None,m))
    def options(self):
        for r,(y,s,f) in enumerate(self.W):
            if s:yield y,s,f,r
            if s<3:
                for j,k in enumerate(y.V):
                    if k>0 and self.V[f[j]]>0:
                        yield y,3,tuple(t if t<j else f[t] if abs(v)<k else -1 for t,v in enumerate(y.V)),r
    def feed(self):
        if self.args is not None:return self.args
        out=[]
        for y,a,M,r in self.options():
            m=len(y.V)
            u=list(range(m,m+len(self.V)))
            for t,j in enumerate(M):
                if j>=0:
                    assert u[j]>=m and abs(self.V[j])==abs(y.V[t])
                    u[j]=t
            W=tuple((z,min(c,a-1),tuple(u[t] for t in h)) for j,(z,c,h) in enumerate(self.W) if j!=r)
            out.append(Record(y.g,y.V+tuple(-abs(v) for v in self.V),y.W+W))
        self.args=tuple(out) or (None,)
        return self.args

def weight(x):
    if type(x) is tuple:return 1+depth(x)
    return x.g if x else 1

def depth(S):
    return sum(map(weight,S))

@lru_cache(maxsize=16384)
def step(S,i):
    if not S:raise ValueError("past a leaf")
    T,x=S[:-1],S[-1]
    if type(x) is tuple:return T+tuple(step(x,j) for j in range(i+1)) if x else T
    if not x:return T+tuple(step(T,j) for j in range(1,i+1)) if T else T
    if x.g==1:return T+x.feed()*i if i else T
    return T+x.grow(i)

def drop(S,k):
    """Exactly k zero steps."""
    if k<0 or k>depth(S):raise ValueError('past a leaf')
    while k:
        T,x=S[:-1],S[-1]
        c=weight(x)
        if k>=c:
            S=T
            k-=c
        elif type(x) is tuple:return T+(drop(x,k),)
        else:return T+(Record(x.g-k,x.V,x.W),)
    return S

@lru_cache(maxsize=256)
def root(g):
    return (Record(g),) if g else ()

def parent_child(h,i):
    return (h[0]-1,) if len(h)==1 and not i else h+(i,)

def prev(h):
    while len(h)>1 and not h[-1]:h=h[:-1]
    return parent_child(h[:-1],h[-1]-1) if len(h)>1 else ()

def right(h):
    return h[:-1]+(h[-1]+1,) if len(h)>1 else (h[0]+1,1)

def key(h):
    if h is None:return (float('inf'),)
    return h+(float('inf'),) if h else ()

def check(h):
    if h is None or h==():return h
    if type(h)!=tuple or any(type(i)!=int or i<0 for i in h) or len(h)>1 and not h[1]:raise ValueError(h)
    state(h)
    return h

def state(h):
    T=root(h[0])
    k=0
    for i in h[1:]:
        if i:
            if k:T=drop(T,k);k=0
            T=step(T,i)
        else:k+=1
    return drop(T,k) if k else T

def addresses(h):
    L=[]
    while h:
        L.append(h)
        h=prev(h)
    return tuple(reversed(L))

def code(h):
    if h is None:return None
    return tuple(1+depth(state(p)) for p in addresses(h))

def read(C):
    if C is None:return None
    if not C:return ()
    if any(type(c)!=int or c<=0 for c in C):raise ValueError(C)
    h=(C[0]-1,)
    for d in C[1:]:
        v=right(h)
        k=1+depth(state(v))-d
        if k<0:raise ValueError('digit exceeds its column maximum')
        h=v+(0,)*k
    return h

def fs(h,n):
    if type(n)!=int or n<0:raise ValueError(n)
    if h is None:return (n-1,) if n else ()
    if not h or not n or not depth(state(h)):return prev(h)
    return parent_child(h,n-1)

def next_index(h):
    if not h:return (0,)
    v=right(h)
    return v+(0,)*depth(state(v))

def next_block(h):
    v=right(h)
    return v+(0,)*(depth(state(v))-depth(state(h)))

def next_power(h):
    v=next_block(h)
    if v[-1]:return h[:-1]
    z=v[:-1]+(1,)
    j=depth(state(z))-depth(state(h))
    return v[:-1] if j==0 else z+(0,)*(j-1)

def coefficients(S):
    """The i-th child digit is sum b_j * binomial(i,j), beginning at i=0."""
    if not S:return ()
    z=depth(S)
    x=S[-1]
    if type(x) is Record:
        return z,(x.g if x.g>1 else depth(x.feed()))
    a=coefficients(x if type(x) is tuple else S[:-1])
    return (z,)+tuple(v+w for v,w in zip(a,a[1:]+(0,)))

def poly(a,i):
    return sum(v*comb(i,j) for j,v in enumerate(a))

def expand(C,n):
    if type(n)!=int or n<0:raise ValueError(n)
    if C is None:return (n,) if n else ()
    if not C or not n or C[-1]==1:return C[:-1]
    b=coefficients(state(read(C)))
    return C[:-1]+tuple(poly(b,i) for i in range(n))

def words(g,w):
    """All positive count words of length <= w and first digit <= g+1."""
    def walk(C,h):
        yield C,h
        if len(C)==w:return
        v=right(h)
        t=depth(state(v))
        for k in range(t+1):
            yield from walk(C+(t+1-k,),v+(0,)*k)
    if w>0:
        for j in range(g+1):yield from walk((j+1,),(j,))

def view(C):
    return 'TOP' if C is None else ','.join(map(str,C)) if C else '0'

def parse(s):
    s=s.strip().replace('，',',')
    if s.upper()=='TOP':return None
    if s=='0':return ()
    C=tuple(map(int,s.split(',')))
    read(C)
    return C

if __name__=='__main__':
    import sys
    for a in sys.argv[1:] or ('2','1,2,3,4,5','2,4','2,4,6','3'):
        C=parse(a)
        h=read(C)
        print(view(C),'@',h,'b=',coefficients(state(h)) if h else '-')
        for i in range(1,6):print('  [%d]'%i,view(expand(C,i)))

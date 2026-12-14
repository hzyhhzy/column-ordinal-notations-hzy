"""Two bands of recursive TBMS row notation below F_(omega*2).
See bands.zh-CN.md. Only the first branch above F_omega is needed.
An early Above exception saturates at the first value outside this range.
"""
from functools import lru_cache
from rule import choices,branch,child,leaf,key
from support import read,counts,location,end
from single import project,restore
from tbms import LimitError
import recursive as q

class Above(ValueError):
    def __init__(self):super().__init__('at least F_(omega*2)')

class Budget:
    def __init__(self):self.calls=0;self.memo={};self.answers={};self.kept=[]
    def step(self,n=1):
        self.calls+=n
        if self.calls>1400000:raise LimitError('two-band return search')

def index(x,B,depth=0):
    g,V,W=x
    B.step(1+len(W)+len(V)+sum(len(f) for y,s,f in W))
    if depth>400 or len(W)>180 or len(V)>1000:raise LimitError('record depth or size')
    if g==3:
        if any(y[0]==3 and s for y,s,f in W):raise Above()
        if any(v>0 for v in V) or any(s for y,s,f in W):
            raise ValueError('not on the initial branch')
        return -1  # omega
    if g!=2:raise ValueError('unsupported record')
    # An ordinary return of strength >=2 to the empty x3 restores
    # x3 with a positive link to itself. Skip the other alternatives.
    for j,(y,s,f) in enumerate(W):
        if y[0]==3 and s>=2 and not (s==3 and j==len(W)-1):raise Above()
    T=choices(*x,0)
    if not T:return 0
    v=max((index(z,B,depth+1) for z in T),key=q.index_key)
    return v+1 if v>=0 else v-1

def width(D,B):
    b=q.ONE
    for X in D:
        B.step()
        if type(X)!=tuple:
            v=(max((index(x,B) for x in X),key=q.index_key),)
        else:
            A,T=X
            v=q.map_rows(A or q.root(-1),lambda h:along(T,h[1:],B))
        b=q.product(b,v)
    return b

def along(T,path,B):
    D=T
    prefix=(-1,)
    off=()
    for j in path:
        if not D:raise ValueError('child of leaf')
        if j>200 or len(D)>220:raise LimitError('two-band row width')
        B.step()
        if j:
            v=width(location(T,prefix+(j-1,),B.memo)[0],B)
            off=q.add(off,v*j if type(D[-1])==tuple and q.independent(D[-1]) else v)
        prefix+=(j,)
        D=location(T,prefix,B.memo)[0]
    return q.add(off,width(D,B))

@lru_cache(maxsize=4096)
def endpoint(h):
    if key(h)<key((3,)):return q.endpoint(h)
    if h==(3,):return q.omega_fixed()
    if key(h)>=key((4,1)):raise Above()
    if h[:2]!=(4,1):raise ValueError('row address')
    return along([[(4,[],[])]],h[1:],Budget())

def image(A):
    if A is None:raise Above()
    return q.map_rows(project(A)[0],endpoint)

def forward(C):
    if C is None or C>=(1,5,11):raise Above()
    if C<(1,5):return q.forward(C)
    return image(read(C))

@lru_cache(maxsize=4096)
def locate(z):
    if q.cmp(z,q.omega_fixed())<0:return q.locate(z)
    if z==q.omega_fixed():return (3,)
    h=(4,1)
    while True:
        if end(h):raise ValueError('invalid two-band row')
        for i in range(201):
            a=child(h,i)
            try:v=endpoint(a)
            except Above:break
            if v==z:return a
            if q.cmp(v,z)>0:break
        else:raise LimitError('two-band sibling search')
        h=a
        if len(h)>300:raise LimitError('two-band address length')

def inverse(X):
    B=tuple(tuple((locate(h),p) for h,p in x) for x in q.unpack(X))
    C=counts(restore(B))
    if forward(C)!=X:raise ValueError('noncanonical two-band table')
    return C

if __name__=='__main__':
    import sys
    for s in sys.argv[1:] or ('Fw','Fw+1','Fw+2','Fw+3'):
        X=q.parse(s)
        h=locate(X) if len(X)==1 and type(X[0])==int else ()
        A=inverse(X)
        print(q.text(X),h,','.join(map(str,A)),flush=True)

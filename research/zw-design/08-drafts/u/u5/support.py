"""PiBMS parent tables and their exact count notation. Python 3.10+."""
from functools import lru_cache
import rule
from rule import child,prev,key

def index_batch(h):
    S=[(h[0],[],[])]
    for i in h[1:]:
        S=rule.step(S,i)
        if S is None:raise ValueError(h)
    return S

def shadow(x,memo,inset=False):
    if type(x)==list:return 1+sum(shadow(y,memo,True) for y in x)
    u=id(x),inset
    if u not in memo:
        g,V,W=x
        a=next((shadow(y,memo,inset)+1 for y,s,f in reversed(W) if s or y[0]>2 and any(p>0 and V[f[j]]>0 for j,p in enumerate(y[1]))),0)
        memo[u]=g-2+a
    return memo[u]

@lru_cache(maxsize=16384)
def index_zero(h):
    k=len(h)
    while k>1 and not h[k-1]:k-=1
    if k<len(h):return index_zero(h[:k])-(len(h)-k)
    if h[0]<2:raise ValueError('index root')
    memo={}
    try:S=index_batch(h)
    except ValueError:return -1
    return sum(shadow(x,memo) for x in S)

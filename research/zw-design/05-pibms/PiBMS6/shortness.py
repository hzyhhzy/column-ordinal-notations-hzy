"""Width and nested height in the recursive numerical notation, below F_(omega*2).
This module never reads a Pi-BMS digit or uses its fundamental sequence.
"""
from functools import lru_cache
from recursive import split,literal

@lru_cache(maxsize=16384)
def atom_size(x):
    """Return (local size, maximum finite tail of an F index) of one principal summand."""
    if type(x)==int:return 2,(x if x>=0 else -1-x)
    head,Y=split(x)
    width=len(literal(head))
    m=max(width,1+len(x)-width)
    high=-1
    for col in x:
        for h,_ in col:
            sub,k=measure(h)
            m=max(m,sub+1)
            high=max(high,k)
    return m,high

def measure(X):
    """Use the actual cumulative heights, not the unreduced sum of their labels."""
    m,k=len(X),-1
    for x in X:
        b,h=atom_size(x)
        m,k=max(m,b),max(k,h)
    return m,k

def size(X,global_bound=False):
    """Original bound below F_omega. Use band_size for the two bands."""
    m,k=measure(X)
    return max(m,k+2) if global_bound and k>=0 else m

@lru_cache(maxsize=16384)
def band_cost(x):
    if type(x)==int:return x+2 if x>=0 else 1-x
    head,Y=split(x)
    width=len(literal(head))
    t=max(width,1+len(x)-width)
    return max(t,max((1+band_size(h) for col in x for h,_ in col),default=0))

def band_size(X):
    """Use i+2 for F_i and F_(omega+i) and charge every enclosing height."""
    return max(len(X),max(map(band_cost,X),default=0))

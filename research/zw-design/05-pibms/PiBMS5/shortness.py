"""Width and nested height in the recursive numerical notation, below F_omega.
This module never reads a Pi-BMS digit or uses its fundamental sequence.
"""
from functools import lru_cache
from recursive import split,literal

@lru_cache(maxsize=16384)
def atom_size(x):
    """Return (local size, maximum F index) of one principal summand."""
    if type(x)==int:return 2,x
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
    """Use global_bound=True when the mother may be at or above F_omega."""
    m,k=measure(X)
    return max(m,k+2) if global_bound and k>=0 else m

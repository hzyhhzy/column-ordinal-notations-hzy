"""Independent recursive-matrix size, usable at every ordinary index."""
from functools import lru_cache
from recursive import split,literal
import indices as u

@lru_cache(maxsize=16384)
def atom_size(x):
    """Return (size, maximum index-tree root in use)."""
    if u.token(x):return u.path_cost(x),u.address(x)[0]
    head,Y=split(x)
    w=len(literal(head))
    m=max(w,1+len(x)-w)
    high=-1
    for col in x:
        for h,_ in col:
            sub,k=measure(h)
            m=max(m,sub+1)
            high=max(high,k)
    return m,high

def measure(X):
    m,k=len(X),-1
    for x in X:
        b,h=atom_size(x)
        m,k=max(m,b),max(k,h)
    return m,k

def size(X,top=False):
    """For the additional external TOP a sufficient bound also counts the root."""
    m,k=measure(X)
    return max(m,k+2,3) if top else m

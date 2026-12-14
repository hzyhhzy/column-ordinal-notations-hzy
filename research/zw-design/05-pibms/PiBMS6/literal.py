"""Optional prefix cache for tests of the unshortened rule.
Only caches branch(D,i), optionally streams the batch, never uses distances, costs, digits or inverted counts.
All cached states retain their initial row owner. Used on one test at a time.
"""
from contextlib import contextmanager
import rule

@contextmanager
def sharing(batch=None):
    cache={}
    def cached_leaf(h,T=()):
        if h[0]>=0:k=h[0]
        else:k=-1-id(T)
        if k not in cache:
            start=T if h[0]<0 else [[(h[0],[],[])]] if h[0] else []
            cache[k]=(start,{})
        D,N=cache[k]
        for j in h[1:]:
            if j not in N:N[j]=(rule.branch(D,j,batch=batch),{})
            D,N=N[j]
        return not D
    old=rule.leaf,rule.fs.__defaults__
    rule.leaf,rule.fs.__defaults__=cached_leaf,((),cached_leaf)
    try:yield cached_leaf
    finally:
        rule.leaf,rule.fs.__defaults__=old
        cache.clear()

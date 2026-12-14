"""Compute the epsilon indices of the finite children of 3 in Pi-U.
Use a polynomial sum of omega**degree, one degree per term (descending).
Every state is a finite ordered environment. Link to P_k, grade, paired
positions. Zero names the positive position in that row.
"""
import sys
from functools import lru_cache
from collections import Counter, namedtuple
Stats=namedtuple("Stats","height base free")
def inc(t):return t+(0,)
def lift(t,d):return tuple(i for i in t if i>=d)+(d,) if d else t

def pr(t):
    if not t:return '0'
    return '+'.join((('w' if j==1 else 'w^'+str(j))+('*'+str(m) if m!=1 else '')) if j else str(m) for j,m in Counter(t).items())

def norm(W):
    # For the optional bounded run keep at most two identical links.
    # The last one can be consumed as the head, and maxima ignore multiplicity.
    A=[{0:0},{0:0}]
    seen=Counter()
    Z=[]
    for k,s,f in reversed(W):
        if not k and not s:continue
        q=(k,s,f)
        if seen[q]>=2:continue
        seen[q]+=1
        Z.append((k,s,tuple(m.setdefault(t,len(m)) for m,t in zip(A,f))))
    return tuple(reversed(Z))

def child(W,k,a,M):
    m=len(M)
    old=((k-1,3,(0,0) if k>1 else ()),) if k else ()
    return norm(old+tuple((l,min(s,a-1),tuple(0 if j<m and v==M[j] else v+1 for j,v in enumerate(f))) for l,s,f in W))

def choices(W):
    for k,s,f in reversed(W):
        if s:yield k,s,f
        if s<3:
            for j,t in enumerate(f):
                if not t:yield k,3,(0,)*j

@lru_cache(None)
def root(n):return ((n-1,3,(0,0) if n>1 else ()),) if n else ()

budget=100000; seen=0; biggest=0
@lru_cache(None)
def summary(W):
    global seen,biggest
    seen+=1
    if seen>budget:raise RuntimeError('symbolic budget')
    biggest=max(biggest,len(W))
    C=R=()
    d=0
    for i,(k,a,M) in enumerate(choices(W)):
        if not i:R=inc(summary(root(k)).free)
        Y=child(W,k,a,M)
        h,b,t=summary(Y)
        if i:R=max(R,inc(t))
        if a>1:
            d=max(d,1+h)
            C=max(C,inc(b))
        else:C=max(C,inc(t))
    return Stats(d,lift(C,d),lift(max(R,C),d))

if __name__=='__main__':
    import time
    sys.setrecursionlimit(1600)
    if len(sys.argv)>2:budget=int(sys.argv[2])
    wall=time.time()
    for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 4):
        try:
            h,b,x=summary(root(i))
            print(i,h,pr(b),pr(x),seen,biggest,round(time.time()-wall,3),flush=True)
        except (RecursionError,RuntimeError) as e:
            print('stop',e,seen,biggest,flush=True)
            break

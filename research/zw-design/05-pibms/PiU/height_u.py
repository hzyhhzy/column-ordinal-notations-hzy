from math import comb
from functools import lru_cache
from collections import Counter
import sys
def f(b):return comb(b+1,2)
def F(a):return comb(a+2,3)
def E(a,b,k):
    return sum(F(i)+f(j)+t+1 for i in range(1,a+1) for j in range(1,i+1)
               for t in range(1,j+1) if (i,j,t)<=(a,b,k))
def D(n):
    if not n:return 0
    return n+f(n-1)+F(n-1)+1+E(n-1,n-1,n-1)
def differences(a):return [j-i for i,j in zip(a,a[1:])]
def delta(a):
    out=[]
    while a:
        out.append(a[0])
        a=differences(a)
    return out

# Compressed marked positions. (t,s,x,y) where x,y are the equality names
# in rows one and two, and 0 means current (positive).  -1 means no slot.
def origin(k):
    return ((k-1,3,0,0) if k>1 else (0,3,-1,-1),) if k else ()
def canonical(W):
    # Enumerate only strong continuations. A negative mark that is not
    # paired to any live command can never become positive in such a walk.
    F1={0};F2={0}
    for k,s,x,y in W:
        if s>=2 and k:F1.add(x);F2.add(y)
    layers={}
    for k,s,x,y in W:
        if s<2:
            if not k or x not in F1:continue
            if y not in F2:y=-1
            s=0
        R=layers.setdefault(x,{}).setdefault(y,set())
        R.add((k,s))
    layers0=[]
    for x,X in layers.items():
        rows=tuple(sorted(((0 if y<=0 else 1,min(0,y),tuple(sorted(R))) for y,R in X.items())))
        layers0.append((0 if x<=0 else 1,min(0,x),rows))
    a=b=0;ans=[]
    for u,x,rows in sorted(layers0):
        if u:a+=1;x=a
        for v,y,R in rows:
            if v:b+=1;y=b
            ans.extend((k,s,x,y) for k,s in R)
    return tuple(ans)

def act(W,k,a,r,t):
    return canonical(origin(k)+tuple((l,min(s,a-1),0 if x==r else x+1 if x>=0 else -1,0 if y==t else y+1 if y>=0 else -1) for l,s,x,y in W))
def moves(W):
    for k,s,x,y in W:
        if s>=2:yield act(W,k,s,x if k else -2,y if k else -2)
        if s<3:
            if not x:yield act(W,k,3,-2,-2)
            if not y:yield act(W,k,3,0,-2)
budget=200000
@lru_cache(None)
def height(W):
    if height.cache_info().misses>budget:raise RuntimeError('budget')
    return max((height(Z)+1 for Z in set(moves(W))),default=0)
def main():
    v=[D(n) for n in range(13)]
    print('predicted',v,'binomial',delta(v),'binomial from 1',delta(v[1:]),flush=True)
    for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 4):
        try:
            h=height(origin(i))
            print(i,h,D(i),height.cache_info(),flush=True)
            assert h==D(i)
        except RuntimeError as e:print('end',e,flush=True);break

if __name__=='__main__':main()

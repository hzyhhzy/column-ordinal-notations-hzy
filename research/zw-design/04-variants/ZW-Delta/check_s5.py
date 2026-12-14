"""ZW-Delta at S5. Finite high actions of the projected ZW-r columns.
Value of (h,p,A): pair (d,c), with I = omega^(omega*d+c) before
adding the freely chosen tail of low cuts. This is not used by fs.
"""
import time,sys
from functools import lru_cache
sys.setrecursionlimit(5200)
start=time.monotonic()
records=[]
lookup={}
in_progress=set()

def state(h,p,actions):
    v=h,p,frozenset(actions)
    if v not in lookup:
        assert len(lookup)<100000 and time.monotonic()-start<25
        lookup[v]=len(records)
        records.append(v)
    return lookup[v]

def seeds(n):
    a=[]
    for p in range(n+1):
        a.append(state(3,p,((j,a[j+1]) for j in range(p-1))))
    return a

def grow(x):
    h,p,A=records[x]
    assert h==3
    a=set(A)
    yield state(2,p,a)
    for i in range(p):
        y=state(2,p,a)
        yield y
        a.add((i,y))
    yield state(2,p,a)

def back(x,i,t):
    h,p,A=records[x]
    g,q,B=records[t]
    assert h==2 and (i,t) in A
    return state(g,q,B | {(j,s) for j,s in A if j<i})

@lru_cache(None)
def exponent(x):
    assert x not in in_progress
    in_progress.add(x)
    h,p,A=records[x]
    if h==3:
        ds=[exponent(y)[0] for y in grow(x)]
        assert ds==sorted(ds)
        r=(1+ds[-1],0)
    elif A:
        d,c=max(exponent(back(x,i,t)) for i,t in A)
        r=(d,c+2)
    else:r=(0,1)
    in_progress.remove(x)
    return r

if __name__=="__main__":
    a=seeds(5)
    for p,x in enumerate(a):
        d,c=exponent(x)
        print('p',p,'d',d,'c',c,'states',len(records))
        assert (d,c)==([1,1,2,4,12,516][p],0)
    u,v,w=list(grow(a[3]))[:3]
    assert exponent(u)==exponent(v)==(2,2)
    print('S5[4][3][1] active row, source increment, return increment')
    for i,t in sorted(records[w][2]):
        print(i,exponent(t),exponent(back(w,i,t)))
    assert max(exponent(back(w,i,t)) for i,t in records[w][2])==(3,0)

"""Bounded search for structural patterns of the open links. Not a proof."""
from collections import Counter
from time import monotonic
from random import Random
import mcs

def run(seed=29):
    rng=Random(seed)
    end=monotonic()+5.0
    results={}
    count=0
    for trial in range(1800):
        m=2+trial%4
        x=mcs.seed(m)
        path=[]
        for depth in range(34):
            if monotonic()>end or count>=30000: break
            if not x or len(x)>85 or sum(map(len,x))>650: break
            count+=1
            opens={}
            def found(key):
                if key not in results:
                    results[key]=(m,path[:])
                    print(key,m,path,mcs.show(x)[:330])
            for j,w in enumerate(x):
                for i,(h,f) in enumerate(w):
                    if h==f[0][0]+1:
                        if len(f)!=1: found('open table')
                        p=f[0][0]
                        if p in opens: found('chain')
                        if i: found('late')
                        opens[j]=p
                    elif len(f)==1 and f[0][0] in opens: found('closed to open')
                    if len(f)>1 and ((f[-1][0] in opens)!=(j in opens)): found('changes')
            if opens and max(Counter(opens.values()).values())>m: found('many')
            if opens and max(i-p for i,p in opens.items())>m: found('long')
            if depth and rng.random()<.29 and x[-1]:
                n=rng.randrange(len(x[-1]))
                x=x[:-1]+(x[-1][:n+1],)
                path.append(('trim',n+1))
            if not x[-1] or depth and rng.random()<.17: b=0
            else: b=rng.choice([1,1,1,2,3]) if depth else rng.randint(1,5)
            x=mcs.fs(x,b)
            path.append(b)
        if monotonic()>end or count>=30000: break
    print(count,results.keys())
if __name__=='__main__': run()

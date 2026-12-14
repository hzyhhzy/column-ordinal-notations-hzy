from e0_layers import W,fs,excess
from random import Random
from time import monotonic
from collections import Counter

def samples(a,rounds=900,depth=30):
    rng=Random(583)
    end=monotonic()+7
    for i in range(rounds):
        g=a
        path=()
        for _ in range(depth):
            if not g or len(g)>64:break
            if monotonic()>end:return
            yield g,path
            n=rng.choice([0,1,1,1,2,2,3])
            g=fs(g,n)
            path+=n,

T6=((),((0,W),),((1,1),(0,2)))
T7=((),((0,W),),((1,1),(0,W)))
T8=((),((0,W),),((1,2),))
T9=((),((0,W),),((1,2),(0,W)))
T10=((),((0,W),),((1,W),))
def probe(term):
    example={}
    counts=Counter()
    for g,path in samples(term):
        for j,col in enumerate(g):
            def add(k):
                counts[k]+=1
                if k not in example or len(g)<len(example[k][0]):example[k]=g,path,j
            for p,r in col:
                if g[p] and g[p][-1][-1]==W:
                    cats=(r, j-p,g[p][0][0]-p,len(g[p]))
                    if cats!=(1,1,-1,1):add("handle")
                    if len(col)>=2 and col[1][0]!=p-1:add("next")
                    if len(col)>=2 and col[1][1]>p:add("handle_plus")
                if r==W:
                    if len(col)>1:add("omega_multi")
                    if any(v!=((p,W),) for v in g[p+1:j]):add("omega_gap")
                if r!=W and excess(j,p,r):
                    if any(v!=((p,W),) for v in g[p+1:r]):add("gap")
                    if (p,r)!=col[-1]:add("lowhigh")
        counts["test"]+=1
    print(counts)
    for k,(g,path,j) in example.items():print(k,path,g[:j+1])

if __name__=="__main__":
    for a in (T6,T7,T8,T9,T10):probe(a)

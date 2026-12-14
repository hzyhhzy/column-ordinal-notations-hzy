"""Bounded breadth first search only. Depth and width bounds are not ordinal bounds."""
from collections import deque
from time import monotonic
import mcs

def losses(x):
    if not x or not x[-1]:
        return
    h,f=x[-1][-1]
    c,p,j=f[0][0],*f[-1]
    if len(f)==p+1-c:
        return
    missing=set(range(c,p))-set(dict(f))
    for i in range(p+1,j):
        for k,g in x[i]:
            m={t for pair in g for t in pair}&missing
            if k-1 in missing or m:
                yield ('pair' if m else 'grade',len(g)==1),i,(k,g),missing

def run():
    end=monotonic()+9
    for m in [1,2]:
        q=deque([(mcs.seed(m),())])
        seen=set()
        got={}
        while q and len(seen)<28000 and monotonic()<end:
            x,seq=q.popleft()
            if not x or x in seen or len(seq)>10: continue
            seen.add(x)
            for kind,i,g,miss in losses(x):
                if kind not in got:
                    print(m,seq,kind,i,g,'missing',miss,'ctrl',x[-1][-1])
                    got[kind]=seq
            for n in ((1,2,0,3) if seq else range(1,8)):
                if not x[-1] and n: continue
                if len(q)>19000: break
                if x[-1] and len(x)+n*(len(x)-1-x[-1][-1][1][-1][0])>28: continue
                y=mcs.fs(x,n)
                if y not in seen and sum(map(len,y))<=94:
                    q.append((y,seq+(n,)))
        print(m,len(seen),len(q))
if __name__=='__main__':run()

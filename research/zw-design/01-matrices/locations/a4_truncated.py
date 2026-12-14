"""Bounded search for truncated highest-parent intervals."""
from a3_oracle import concrete as C
from collections import Counter
from time import monotonic
from random import Random


def e(A,mode='mid'):
    n=len(A)
    end=list(range(n))
    for i,x in enumerate(A):
        if len(x.p)==3:
            p=x.p[2]
            end[p]=max(end[p],x.p[1] if mode=='mid' else i)
    E=[0]*n
    for p,j in enumerate(end):
        if j>p:
            for v in range(p+1,j+1):
                E[v]=max(E[v],E[p]+1)
    return max(E),E,end

def explore(m=1, rounds=90, depth=12, seconds=4, width=350):
    start=C.expand(C.from_counts((1,3,4,8,16)),m)
    d=monotonic()+seconds
    seen=Counter();rng=Random(134816+m);best=-1
    for j in range(rounds):
        A=start
        path=[]
        for it in range(depth):
            if monotonic()>d:break
            x=len(A)-1
            if x<3 or x>width:break
            candidates=[i for i in range(3,x+1) if A[i].q>=2]
            if not candidates:break
            i=x if A[x].q>=2 and rng.random()<.46 else rng.choice(candidates[-min(70,len(candidates)):])
            k=rng.choice((1,1,2,3))
            path.append((x+1,i+1,A[i].q,A[i].p,k))
            if len(A)>200 and it>5:break
            A=C.expand(A[:i+1],k,stop=width+1)
            u,E,ends=e(A)
            seen[u]+=1
            if u>best:
                best=u
                print("best",u,"m",m,"over",len(A),"path",path)
                t=E.index(u);conflicts=[]
                while E[t]:
                    p=next(p for p in range(t) if ends[p]>=t and E[p]==E[t]-1)
                    z=next(i for i,c in enumerate(A) if len(c.p)==3 and c.p[2]==p and c.p[1]>=t)
                    conflicts.append((p,t,ends[p],z,A[z].p))
                    t=p
                print(conflicts)
    print('total',seen)
if __name__=='__main__':explore()

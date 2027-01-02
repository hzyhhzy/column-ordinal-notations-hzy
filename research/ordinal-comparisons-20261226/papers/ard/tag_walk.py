"""Track copies of U with or without a preserved prefix."""
from decor import load, stats, step, check
from iblp import Line, scan
from random import Random
from collections import Counter
import sys
addr="030120000"+"1"*11
def facts(a,w):
    x,i,j,v,t=a.rows[w]
    I=a.rows[i]
    ready=True
    typ=(len(I),a.rows[0][i-1],I[-2]==x)
    frozen=True
    for y in range(i,w):
        r=a.rows[y]
        if r[0] < i and r[0]!=x:
            ready=False
            if not (len(r)==5 and a.rows[0][y-1]==3 and r[2]<x and r[-2]>=x):
                frozen=False
        if any(z<i and z!=x for z in r) and r[0]==x:
            frozen=False
            ready=False
    return typ,ready,frozen

def act(a,U,k):
    if not k or a.is_succ():return step(a,0),{j for j in U if j < len(a.rows)-1}
    sites=[]
    rows=[None]+[Line(d,tuple(r)) for r,d in zip(a.rows[1:],a.rows[0])]
    tr,phi=scan(rows,k,sites=sites)
    out=step(a,k)
    assert [(g.p,g.pts) for g in tr[1:]]==list(zip(out.rows[0],map(tuple,out.rows[1:])))
    if k==1:sites=[phi]
    p=rows[-1].cut()
    marks={j for j in U if j<len(a.rows)-1}
    if not marks:return out,marks
    for f in sites:
        for j in U:
            if p<=j<len(a.rows)-1 and j in f:
                x,i,q,v,w=a.rows[j]
                t=f[w]
                if all(r in f for r in (x,i,q,v)) and out.rows[t]==[f[x],f[i],f[q],f[v],f[w]]:
                    marks.add(t)
                    g=facts(out,t)
                    count[g]+=1
                    if g not in paths or len(paths[g][1])>len(path):
                        paths[g]=(path[0],path[1:],out,t)
                else:count["split"]+=1
    return out,marks

if __name__=="__main__":
    rng=Random(77183);paths={};count=Counter()
    for it in range(int(sys.argv[1])):
        n=rng.randint(2,5)
        a=load(addr+str(n))
        U=set(range(6,len(a.rows),4))
        path=str(n)
        for _ in range(110):
            if not U or len(a.rows)>145:break
            if len(a.rows)-1 in U:k=0
            else:k=rng.choice([0]*int(1+it%7)+[1,2,3])
            path+=str(k)
            a,U=act(a,U,k)
    print(count.most_common(14))
    for g in sorted(paths,key=lambda g:len(paths[g][1]))[:18]:
        n,q,y,t=paths[g]
        print(g,n+q,y.rows[t],y.rows[y.rows[t][1]])

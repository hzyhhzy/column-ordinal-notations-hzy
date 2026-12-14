"""Finite tests for stability.md, including returns not selected by the NER.
Usage: python -B -S stability.py. No external packages or thread pools.
"""
from collections import Counter
from random import Random
from fold_p import chain, joins

stats=Counter()
rng=Random(20261214)

class Limit(Exception): pass
def cap(E):
    P,A=E
    if len(A)>1600 or len(P)>440 or len(A)*len(P)>50000: raise Limit

def pos(E): return [i for i,x in enumerate(E[0]) if x>0]
def ids(E,i):
    return [j for j,(_, (Q,_),f) in enumerate(E[1]) if i<len(Q) and Q[i]>0 and f[i]==i]
def which(E):
    for i in reversed(pos(E)):
        active=ids(E,i)
        if active: return i,active[-1]
    return None

def full(E,i,j):
    P,A=E
    g,(Q,F),f=A[j]
    assert Q[i]==P[i]>0 and f[i]==i
    v=list(Q)
    u={}
    for x in range(len(P)):
        if x<i: u[x]=x
        elif abs(P[x])<Q[i] and x in f: u[x]=f.index(x)
        else:
            u[x]=len(v)
            v.append(-abs(P[x]))
    assert len(set(u.values()))==len(P)
    return g,(tuple(v),F+tuple((k,T,tuple(u[x] for x in m)) for k,T,m in A))

def run(E):
    route=[]
    h=0
    while h==0:
        cap(E)
        ij=which(E)
        if not ij: break
        i,j=ij
        r=E[1][j]
        route.append((i,r[0],id(r[1])))
        # Step with the actual rule. The selected source is checked separately.
        h,E=next(joins(E))
        assert h==r[0]
    cap(E)
    return route,h,E

def audit(E,k):
    cap(E)
    P,A=E
    q=pos(E)
    b=q[-1] if q else None
    a=q[-2] if len(q)>=2 else None
    sig,h,B=run(E)
    if q:
        assert [P[i] for i in q]==sorted([P[i] for i in q],reverse=True)
    assert bool(h)==(len(q)>=2)
    if not q: case='none'
    elif len(q)==1 or ids(E,b): case='linear'
    elif P[a]==P[b]: case='equal'
    else: case='lower'
    def delta(i): return sum(abs(p)>=P[i] for p in P[i:]) if i is not None else 0
    for m,(_,V) in enumerate(chain(0,E,k)):
        path,g,R=run(V)
        F=m*len(A)+m*(m-1)//2
        before=[]
        if case=='none': diff=m
        elif case=='linear':
            diff=m+F
            before=[b]*m
        elif case=='equal':
            diff=m+len(A)*m*(m+3)//2+(m+1)*m*(m-1)//6+m*(m-1)//2
            for t in range(m,0,-1): before.extend([b]*t+[a])
        else:
            diff=m+(m+2)*F
            before=([b]*m+[a])*m+[b]*m
        assert [x[0] for x in path[:len(before)]]==before
        assert path[len(before):]==sig
        assert h==g and pos(B)==pos(R)
        assert len(R[1])-len(B[1])==diff
        assert len(R[0])-len(B[0])==delta(a)*before.count(a)+delta(b)*before.count(b)
        stats['path checks']+=1
        stats['steps']+=len(path)
        stats['max steps']=max(stats['max steps'],len(path))
    stats[case]+=1
    stats['old route']+=len(sig)
    stats['max old']=max(stats['max old'],len(sig))

def grow(E,g,j):
    return list(chain(g,E,j+1))[-1][1]

def test():
    nil=((),())
    for a in range(1,6):
        for b in range(1,a+1):
            E=grow(grow(nil,a,1),b,1)
            audit(E,9)
    for trial in range(1700):
        E=nil
        h=rng.randrange(2,8)
        for j in range(26):
            try:
                cap(E)
                if h==1:
                    audit(E,5 if len(E[1])<8 else 3)
                if h:
                    h-=1
                    E=grow(E,h,rng.randrange(0,4))
                    continue
                q=pos(E)
                opts=[(i,t) for i in q for t in ids(E,i)]
                if not opts: break
                if rng.randrange(7)==0:
                    h,E,_=rng.choice(E[1])
                    stats['direct']+=1
                else:
                    i,t=which(E) if trial%3==0 else rng.choice(opts)
                    if (i,t)!=which(E): stats['non-greedy']+=1
                    h,E=full(E,i,t)
            except Limit:
                stats['size stops']+=1
                break
    assert stats['path checks']>5000
    print(dict(sorted(stats.items())))

if __name__=="__main__": test()

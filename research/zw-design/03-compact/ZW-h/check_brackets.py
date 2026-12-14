"""Check birth classes and interval readers against the literal expansion."""
from collections import Counter
from random import Random
from time import perf_counter
from zwh import fs, key
from brackets import brackets

stats=Counter()
rng=Random(224471)
t0=perf_counter()

def guard():
    if stats['calls']>45000 or stats['rank_nodes']>80000 or perf_counter()-t0>35:
        raise TimeoutError('bounded birth checks')


def flat(t):
    guard()
    stats['rank_nodes']+=1
    if t[0]==1: return 0
    ys=fs([t],1)
    return max(flat(y) for y in ys)+1


def check(a):
    guard()
    if not a: return
    stats['calls']+=1
    x,W=a[-1]
    d,rows=brackets(key(a)[1])
    assert d==max([x]+[t[0] for t,i,f in W])
    pos={}
    for p,t in enumerate(a):
        pos.setdefault(id(t),p)
    ids=[]
    seen=set()
    classes={}
    last=-1
    history=[]
    for t,i,f in W:
        g,V=t
        assert i+1==sum(1 for k,(u,_,v) in enumerate(V) if k==len(v) and g==u[0])
        assert classes.setdefault(len(V),id(t))==id(t)
        if id(t) in seen:
            stats['duplicates']+=1
            continue
        assert list(dict.fromkeys(id(u) for u,_,_ in V))==ids
        assert len(V)>last
        last=len(V)
        ids.append(id(t))
        seen.add(id(t))
        p=pos[id(t)]
        if i==-1:
            history.append([])
        else:
            assert p==history[-1][-1][1]+1
        assert i+1==len(history[-1])
        history[-1].append((g,p,t))
    assert len(history)==len(rows)
    stats['batches']+=len(rows)
    stats['deepest']=max(stats['deepest'],len(rows))
    for batch,(g,j,p,q,yes) in zip(history,rows):
        assert len(batch)==j+1 and all(s==g for s,k,t in batch)
        assert p==batch[-1][1] and q==p+1
        _,_,t=batch[-1]
        V=t[1]
        same=x==g and len(W)==len(V)+1
        assert yes==same
        if yes:
            stats['exact']+=1
            assert W[-1][0] is t and tuple(W[-1][2])==tuple(range(len(V)))
            assert all(u is v for u,v in zip(W,V))
    if d==2 and len(W)<=3 and stats['rank_nodes']<12000:
        stats['flat']+=1
        rank=flat(a[-1])
        if W:
            assert len(rows)==1
            j=rows[0][1]
            y=fs([(3,[])],j+2)
            lo,hi=map(flat,y[-2:])
            assert lo<rank<=hi and (rank==hi)==rows[0][-1]
        else: assert rank==1


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    for _ in range(950):
        a=fs(None,rng.randrange(3,10))
        for _ in range(19):
            if not a or len(a)>75: break
            check(a)
            h,W=a[-1]
            m=rng.randrange(1,7) if h>2 else rng.choice([0,1,1,1,1,2])
            a=fs(a,m)
            if h==2 and W and m and rng.randrange(3):
                a=a[:len(a)-rng.randrange(len(W))]
    print(dict(stats),'elapsed %.3f s'%(perf_counter()-t0))

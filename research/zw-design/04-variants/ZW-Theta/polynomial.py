"""Three levels of CNF checked against the general rule, through X in polynomial.zh-CN.md."""
from collections import Counter
from zw_theta import step,T,one
from tiers import shape,group,degree,plus_power,INF

def cnf(K):
    a=()
    for M in K:a=plus_power(a,degree(M))
    return a

def drop(q,i):
    return tuple(j for j in q if j>=i)

def predicted(S,n,stats):
    v=group(S)
    if v[-1]==0:return [v[:-1]]*(n+1)
    i=v[-1]
    L=group(S[:-1])
    p=v[:-1]
    assert drop(L,i)==p
    if i==INF:
        assert L==(1,0) and not p
        if stats is not None:stats['q infinity']+=1
        return [(1,1,0,0)]+[(j+1,) for j in range(1,n+1)]
    e=L.count(i-1)
    assert (0<=e<=3 if i==1 else 2<=e<=2+(i==2)),(v,i,L,e)
    if stats is not None:stats['q shift '+str(e)]+=1
    return [p+(i-1,)*(e+1+j)+(0,)*(3 if j==0 and i>1 else 0) for j in range(n+1)]

def check_index(t,n=5,stats=None):
    d,r,B,K=t
    if not K or not K[-1] or (B and B[-1]!=one[0]):return
    assert r==1
    M=K[-1]
    h=degree(M)
    old=cnf(K[:-1])
    prefix=drop(old,h)
    tail=old[len(prefix):]
    assert len(tail)<=1
    if tail:assert tail[0] in [degree(M[:i]) for i in range(len(M))]
    z=step(t,n)[-1][-1]
    assert z[:len(K)-1]==K[:-1]
    rows=z[len(K)-1:]
    v=h[-1]
    if not v:
        p=h[:-1]
        assert len(rows)==n and all(degree(C)==p for C in rows)
        shift=tail.count(p)
        expect=prefix+(p,)*(n+shift)
        event='repeat +'+str(shift)
    else:
        assert len(rows)==n+1
        left=degree(M[:-1])
        lower=tuple(j for j in left if j<v)
        p=h[:-1]
        assert len(lower)<=2 and len(set(lower))<=1,(h,lower)
        assert len(lower)<2 or v==lower[0]+(0,)
        ideals=predicted(M[-1],n,stats)
        assert list(map(group,rows[-1][-n-1:]))==ideals
        if v[-1]==0:
            e=lower.count(v[:-1])
            event='m shift '+str(e)
            wanted=[p+(v[:-1],)*(i+1+e) for i in range(n+1)]
        else:
            assert not lower or lower[0]<ideals[0] or v==(1,) and lower==((0,),)
            e=lower.count(ideals[0])
            event='m limit'
            wanted=[p+(a,)*(1+e if i==0 else 1) for i,a in enumerate(ideals)]
        for i,Q in enumerate(rows):assert degree(Q)==wanted[i],(h,degree(Q),wanted[i],i,lower)
        expect=prefix+(wanted[-1],)
    assert cnf(z)==expect,(cnf(K),h,expect,cnf(z))
    if stats is not None:
        stats[event]+=1
        if tail:stats['old lower']+=1

def check(depth=13,d=1):
    stats=Counter()
    def visit(t,left):
        stats['visited']+=1
        if not t[-1][-1]:return
        check_index(t,5,stats)
        if not left:return
        h=degree(t[-1][-1])
        children=step(t,max(1,left-1))[1:]
        if not h[-1]:children=children[:2]
        for j,y in enumerate(children[:left],1):
            visit(y,left-j)
    from support import walk
    Y=walk([d+1,1,3,1,1])
    for _,t in Y[:-1]:
        if t and t[:2]==(d,1) and t[3] and t[3][-1]:check_index(t,5,stats)
    visit(T(d,1,3*one),depth)
    visit(Y[-1][1],depth)
    print('index depth',depth,'family',(d,1),dict(stats))

if __name__=='__main__':
    import sys
    check(*map(int,sys.argv[1:]))

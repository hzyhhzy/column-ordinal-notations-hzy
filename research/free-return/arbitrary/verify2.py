"""Second check using unmodified row maps. Only count subsets symbolically
after the height-one reset, for slots that cannot be used as pivots."""
from step import step
from count2 import reset, visit


def outcomes(state, sealed=0, optimize=False):
    h,A=state
    if h:
        for n in range(3):
            yield 1,(n,),step(h,A,n),sealed
    for n,(k,B,f) in enumerate(A):
        for i,(_,C,_) in enumerate(B):
            if i!=len(C) or f[i]!=i: continue
            assert not(sealed and (k or 1<=n<=sealed))
            eligible=[j for j in range(i+1,len(B)) if f[j]>i]
            if sealed and optimize and i==0:
                assert all(1<=j<=sealed for j in eligible[:sealed])
                weight=1<<sealed
                eligible=eligible[sealed:]
            else:weight=1
            for mask in range(1<<len(eligible)):
                J=[j for t,j in enumerate(eligible) if (mask>>t)&1]
                args=(n,i,J)
                yield weight,args,step(h,A,*args),(len(A) if k==1 else sealed)


def run(state, sealed=0, optimize=False, cache=None):
    # A height-one reset of given size has the same statistics for all
    # possible interiors. Keep the first actual full representative.
    if cache is not None and sealed and state[0]==1 and sealed in cache:
        return cache[sealed]
    nodes,leaves,best=1,0,[]
    for w,a,y,s in outcomes(state,sealed,optimize):
        size,tips,tail=run(y,s,optimize,cache)
        nodes+=w*size
        leaves+=w*tips
        if len(tail)>=len(best):best=[a]+tail
    result=nodes,leaves or 1,best
    if cache is not None and sealed and state[0]==1:
        cache[sealed]=result
    return result


if __name__=='__main__':
    X=2,[]
    for a in [(3,), (2,0,[1]), (1,), (5,1,[2])]:
        X=step(*X,*a)
    assert X[0]==0 and len(X[1])==11
    assert X[1][10][2]==[0,6,2,8,9]
    for a,k in [((4,1,[]),1), ((12,0,[]),0), ((4,1,[]),1)]:
        X=step(*X,*a)
        assert X[0]==k
    print('two returns through c from the four-step example confirmed')
    seen={}
    n,l,p=run((2,[]),optimize=True,cache=seen)
    assert (n,len(p),l)==visit(2,[])
    for m,(size,leaves,tail) in seen.items():
        w=2**m
        assert (size,len(tail),leaves)==reset(m)==(8*w*w+10*w+5,5,8*w*w+4*w+1)
    print('sealed sizes checked:',sorted(seen))
    for m in range(2,7):
        X=step(2,[],2)
        if m>2:X=step(*X,m-2)
        X=step(*X,1,0)
        size,leaves,tail=run(X,m,False)
        assert (size,len(tail),leaves)==reset(m)
    X=2,[]
    for a in p:
        X=step(*X,*a)
        assert X is not None
    assert not list(outcomes(X))
    print('nodes, depth, leaves:',n,len(p),l)
    print('witness:',p)

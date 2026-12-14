"""Check the frozen records and the explicit return argument of mixed.zh-CN.md."""
from collections import Counter
from support import one,omega,read,counts,fs,records,walk,case
from zw_theta import calls,step,T

def audit(Words):
    k=Counter()
    seen=set()
    def check(x,d,r):
        A,V,W=x
        who=(id(A),id(V),id(W),d,r)
        if who in seen:return
        seen.add(who)
        k['records']+=1
        assert A and A!=one
        word(A)
        if W and W[-1][3]==r+2:
            a,p,l,_,_=W[-1]
            assert len(W)-1<=len(l)<=len(W)
            assert all(x is y for x,y in zip(l,W[:-1]))
            assert all(x[1] is not p for x in W[:-1])
            assert key(next(calls(r+2,V,W)))==key(W[-1])
            k['exact returns']+=1
        for a,p,l,s,f in W:
            assert a and a!=one and len(p)==len(f)==len(set(f)) and 0<=s<=r+2
            if not s:
                k['zero strength']+=1
                if any(w>0 and V[j]>0 for w,j in zip(p,f)):
                    k['live cuts at zero']+=1
                    assert list(calls(r+2,V,((a,p,l,s,f),)))==[(a,p,l)]
            if s==r+2:
                assert f==tuple(range(len(p))) and V[:len(p)]==p
            assert all(abs(V[j])==abs(v) for v,j in zip(p,f))
            check((a,p,l),d,r)
    def word(X):
        for h,t in X:
            if not t:continue
            d,r,B,K=t
            word(B)
            for M in K:
                for S in M:
                    if S and any(a==2*one for a,v,w in S) and any(a!=2*one for a,v,w in S):
                        k['mixed occurrences']+=1
                    for x in S:check(x,d,r)
    for X in Words:
        seen.clear()
        word(X);k['words']+=1
    return k

def key(x):
    a,p,l=x[:3]
    return id(a),id(p),id(l)

def test_mixed(d=1,r=1,N=8):
    R=r+2
    X=walk([d+1,r,3,1,1])
    assert case(X[-1])=='rise'
    Y=read(counts(X))
    assert records(X)==records(Y)
    if d==r==1:
        from verify import MIX
        assert counts(X)==MIX
    a,b,B,K=X[-1][1]
    assert not B and (a,b)==(d,r)
    S=K[-1][-1]
    assert len(S)==2
    (C,P,L),(A,V,W)=S
    assert A==3*one and C==2*one
    assert len(W)==1 and W[0][3]==R-1 and W[0][0]==2*one
    assert len(L)==1 and len(W[0][2])==1
    U=W[0]
    t=U[2][0]
    assert t[0]==3*one and not t[2]
    assert key(L[0])==key(t) and key(S[0])==key(U)
    weak=list(calls(R,P,L))
    assert weak and all(y[0]==3*one and not y[2] for y in weak)
    def series(S):
        return step((d,r,(),((S,),)),N)[-1][-1][-1]
    G=series(S)
    assert len(G)==N+1
    raw=[]
    for i,Z in enumerate(G):
        assert key(Z[0])==key(U)
        if not i:
            assert len(Z)==2
            Y=Z[1]
            assert tuple(map(key,calls(R,*Y[1:])))==(key(U),)
        else:
            # Rebuild the unshortened raw target from the preceding row.
            V1=V+list(range(1,d+1))
            assert len(Z)==4 and key(Z[1])==key(raw[-1])
            Y=2*one,V1,W+((*Z[1],R,tuple(range(len(Z[1][1])))),)
        if not i:raw.append(Y); continue
        yy=tuple(calls(R,*Y[1:]))
        assert len(yy)==2 and key(yy[0])==key(Z[1])
        a2,v2,w2=yy[1]
        assert a2==2*one and len(w2)==2 and key(w2[0])==key(t)
        assert key(w2[1])==key(Z[1]) and w2[1][3]==R-2
        left,right=tuple(calls(R,v2,w2))
        a3,v3,w3=right
        assert a3==3*one and len(w3)==1 and key(w3[0])==key(Z[1]) and w3[0][3]==R-2
        assert [key(u) for u in calls(R,v3,w3)]==[key(Z[1])]
        def body(x):return x[0],x[1],[(key(y),y[3:]) for y in x[2]]
        assert list(map(body,Z[2:]))==[body(left),body(right)]
        if i<N:
            Y=G[i+1][1]
            assert len(Y[2])==2 and key(Y[2][-1])==key(Z[1])
        raw.append(Y)
    return X

def samples():
    from verify import examples
    for C in examples():
        X=read(C)
        yield X
        yield fs(X,3)
    for d,r in [(1,1),(2,1),(3,3),(1,5)]:
        X=test_mixed(d,r)
        yield X
        for i in range(1,5):
            Y=fs(X,i)
            yield Y
            for j in range(1,3):
                Z=fs(Y,j)
                yield Z
                yield fs(Z,2)
    for d,r,A in [(1,1,4*one),(2,1,4*one),(1,2,5*one),(1,1,omega+one)]:
        t=T(d,r,A)
        def visit(S,left):
            if not S or len(S)>56 or any(len(w)>16 or len(v)>250 for a,v,w in S):return
            u=d,r,(),((S,),)
            yield ((0,u),)
            if not left:return
            for i,C in enumerate(step(u,2)[-1][-1][-1],1):
                if i<=left:yield from visit(C,left-i)
        yield from visit(t[-1][-1][-1],8)

if __name__=='__main__':
    c=audit(samples())
    print('factor',dict(c))
    assert c['mixed occurrences'] and c['live cuts at zero']

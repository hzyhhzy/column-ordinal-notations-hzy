"""Check the independent six-pattern evaluation against raw wires and ordinal ranks."""
from collections import Counter
from veblen import active,shape,rank,f,V,L1,pair,unit,eps,cmp,value,head
from zpsi import calls,step,one
from support import walk

T=lambda i:('T',i,0)
B=lambda i:('B',i,0)
C=lambda i:('C',i,0)
D=lambda i,k:('D',i,k)
J=lambda k:('J',0,k)
Z='Z',0,0
U='U',1,0

def wires(t,i,k):
    if t=='U':return [(3,T(1)),(3,B(1))]
    if t=='J':return [(3,J(k-1))] if k else []
    if t=='B':return [(3,T(1))]+([(1,C(i-1))] if i>1 else [])
    if t=='C':return [(2,B(1))]+([(3,C(i-1))] if i>1 else [])
    if t=='D':return [(1,C(i))]+([(3,D(i,k-1))] if k else [])
    if t=='T':return [(1,C(i-1))] if i>1 else []
    if t=='Z':return [(2,B(1))]
    raise AssertionError(t)

def children(x):
    t,i,k=x
    if t=='J':return [J(k-1)] if k else []
    if t=='B':return ([C(i-1)] if i>1 else [])+[T(i)]
    if t=='C':return ([C(i-1)] if i>1 else [])+[B(i)]
    if t=='D':return ([D(i,k-1)] if k else [])+[C(i)]
    if t=='U':return [B(1),Z]
    raise AssertionError(x)

def child(x,j):
    t,i,k=x
    if t=='Z':return C(j+1)
    assert t=='T'
    return J(j) if i==1 else D(i-1,j)

def fold(u):
    if not u:return eps
    y=rank(*u[0])
    return L1(y) if len(u)==1 else pair(y,fold(u[1:]))

def inspect(y,d,stats):
    A,V,W=y[:3]
    h=shape(y)
    t,i,k=h
    w=active(y)
    assert [(a[3],shape(a)) for a in w]==wires(*h),h
    dead={j for _,P,_,s,f in W if not s for v,j in zip(P,f) if v>0}
    gen={j for a in w if a is not w[-1] or a[3]!=3 for j in a[4]}
    assert all(V[j]<0 for j in dead) and not dead&gen,h
    assert all(s==3 or all(v<0 or V[j]<0 for v,j in zip(P,f)) for _,P,_,s,f in W)
    if t in 'TZ':assert all(v<0 for v in V)
    if t=='C':assert not dead or min(dead)>=2*d+(i>1)*d
    if t=='B':assert not w[0][1]
    if len(W)>len(w):stats['inactive']+=1
    stats[t]+=1
    return h

def check(d=1,n=6,depth=8,cap=40000):
    stats=Counter()
    def test(y,left):
        if stats['rows']>=cap or len(y[1])>2048 or len(y[2])>32:return
        stats['rows']+=1
        h=inspect(y,d,stats)
        if y[0]==2*one:
            u=tuple(calls(3,*y[1:]))
            hs=[shape(z) for z in u]
            assert hs==children(h),(h,hs,children(h))
            assert fold(hs)==rank(*h),h
            if len(hs)>1:
                start=step((-d,1,(),y),1)[0]
                assert head(start)[0][0]=='G'
                assert V(rank(*hs[0]),head(start)+unit)==rank(*h)
            for z in u:assert cmp(rank(*shape(z)),rank(*h))<0
        else:
            size=n if h==Z else 3
            u=[t[-1] for t in step((-d,1,(),y),size)]
            for j,z in enumerate(u):
                assert shape(z)==child(h,j)
                assert cmp(rank(*shape(z)),rank(*h))<0
                if j:assert cmp(rank(*shape(u[j-1])),rank(*shape(z)))<0
        if left:
            for z in reversed(u):test(z,left-1)
    X=walk([d+1,1,3,1,1])
    K=X[-1][1][-1]
    assert len(K)==6 and not K[0][1] and [h for h,t in K]==list(range(6))
    assert [shape(t[-1]) for h,t in K[1:]]==[J(0),T(1),T(1),B(1),U]
    for _,t in K[1:]:test(t[-1],depth if shape(t[-1])==U else 2)
    print('wire patterns',d,n,depth,dict(stats))

if __name__=='__main__':
    for d in [1,2,5]:check(d)

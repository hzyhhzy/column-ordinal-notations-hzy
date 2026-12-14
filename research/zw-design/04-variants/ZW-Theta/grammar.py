"""Check the independent six-pattern evaluation against raw wires and compressed steps."""
from collections import Counter
from tiers import active,shape,rank,group
from zw_theta import calls,step,one
from support import walk

T=lambda i:('T',i,0)
B=lambda i:('B',i,0)
C=lambda i:('C',i,0)
D=lambda i,k:('D',i,k)
J=lambda k:('J',0,k)
Z='Z',0,0

def wires(t,i,k):
    if t=='J':return [(3,J(k-1))] if k else []
    if t=='B':return [(3,T(1))]+([(1,C(i-1))] if i>1 else [])
    if t=='C':return [(2,B(1))]+([(3,C(i-1))] if i>1 else [])
    if t=='D':return [(1,C(i))]+([(3,D(i,k-1))] if k else [])
    if t=='T':return [(1,C(i-1))] if i>1 else []
    if t=='Z':return [(2,B(1))]
    raise AssertionError(t)

def child(x,j):
    t,i,k=x
    if t=='J':return [J(k-1)] if k else []
    if t=='B':return ([C(i-1)] if i>1 else [])+[T(i)]
    if t=='C':return ([C(i-1)] if i>1 else [])+[B(i)]
    if t=='D':return ([D(i,k-1)] if k else [])+[C(i)]
    if t=='T':
        if i==1:return [J(j)]
        if not j:return [D(i-1,0)]
        return [D(i-1,j-1)]+([C(i-2)]*2 if i>2 else [])+[T(i-1)]
    return [C(j),C(j),T(j+1)] if j else [C(1)]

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
            assert [shape(z) for z in u]==child(h,0)
            assert group(u)+(0,)==rank(h)
            families=[u]
        else:
            size=n if h==Z else 2
            families=step((d,1,(),(((y,),),)),size)[-1][-1][-1]
            for j,f in enumerate(families):
                assert [shape(z) for z in f]==child(h,j)
                if j:
                    assert group(families[j-1])<group(f)<rank(h)
        if left:
            for f in reversed(families):
                for z in reversed(f):test(z,left-1)
    X=walk([d+1,1,3,1,1])
    M=X[-1][1][-1][-1]
    assert [[shape(y) for y in S] for S in M]==[[],[J(0)],[T(1)],[T(1)],[B(1)],[B(1),Z]]
    for S in M:
        for y in S:test(y,depth if shape(y)==Z else 2)
    print('wire patterns',d,n,depth,dict(stats))

if __name__=='__main__':
    for d in [1,2,5]:check(d)

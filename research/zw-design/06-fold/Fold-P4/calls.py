"""Exercise the full position tree from strength.md and ../Fold-P/finite.md. No search or proof checker.
Each request manually selects an allowed child, even when the public NER takes
a different cofinal subsequence. Positions and record indices are zero-based.
"""
from fold_p4 import save,gate


class State:
    def __init__(self,h):
        self.h=h
        self.P=()
        self.A=()
        self.calls=0
        self.bounded=0
        self.steps=0
        self.max_slots=0
        self.max_records=0

    def set(self,g,B):
        self.h=g
        self.P,self.A=B
        self.max_slots=max(self.max_slots,len(self.P))
        self.max_records=max(self.max_records,len(self.A))

    def grow(self,g,n):
        assert 0<=g<self.h and n>=0
        p,a=len(self.P),len(self.A)
        self.steps+=self.h-g
        B=self.P,self.A
        for _ in range(n):B=save(g,B)
        self.set(g,B)
        return p,a

    def call(self,t,i):
        """Drop to zero, choose the named record at i, return offsets and map."""
        g,(Q,F),f,b=self.A[t]
        assert i<b
        if not g:
            assert b==gate(Q,F)[0]
            self.bounded+=1
        assert f[i]==i and self.P[i]==Q[i]>0
        assert self.P[:i+1]==Q[:i+1]
        inv={x:y for y,x in enumerate(f) if abs(Q[y])<Q[i]}
        W=list(Q)
        u=[]
        for x,p in enumerate(self.P):
            if x<i: u.append(x)
            elif x in inv: u.append(inv[x])
            else:
                u.append(len(W))
                W.append(-abs(p))
        assert len(u)==len(set(u))
        assert all(W[y]==self.P[y] for y in range(i))
        assert all(u[f[y]]==y for y,b in enumerate(Q) if abs(b)<Q[i])
        B=tuple(W),F+tuple((a,U,tuple(u[x] for x in m),z) for a,U,m,z in self.A)
        self.steps+=self.h+1
        self.calls+=1
        self.set(g,B)
        return len(F),u

    def maps(self,record,x):
        return self.A[record][2][x]


def test(K,r,extra):
    assert K>=2 and r>=1
    R=r+3
    j=R+3
    L=R+2
    e=State(K+2)
    e.grow(K+1,j)
    # The first five logical entries suffice for this test. Other entrances
    # have no effect on the number of first-batch positions.
    e.grow(K,6+extra)
    def entry(k):
        return e.call(j+k+1,j+k)

    def declare(old):
        assert e.h==K
        _,J=e.grow(K-1,1)
        w,u=e.call(L,R+1)
        assert e.h==K+1 and e.maps(w+J,R)==R
        assert all(e.maps(w+J,x)==u[x] for x in old)
        p,s=e.grow(K,6)
        pack,op=s+2,s+3
        assert all(u[x]<p for x in old)
        v,z=e.call(w+J,R)
        assert all(z[u[x]]==x for x in old)
        assert e.P[z[p]]==-K
        for rec in (v+pack,v+op):
            assert e.maps(rec,p)==z[p]
            assert all(e.maps(rec,u[x])==x for x in old)
            assert all(e.maps(rec,i)==i for i in range(R))
        return p,z[p],v+pack,v+op,[u[x] for x in old]

    for i in reversed(range(5,5+extra)): entry(i)
    entry(4)
    _,x,_,_,_=declare([])
    _,u=entry(3)
    x=u[x]
    # F mentions the older K-type X. The older name is already in the
    # captured prefix before F receives its own private position.
    p,f,pack,op,(xp,)=declare([x])
    assert xp<p
    w,u=entry(2)
    x,f,pack,op=u[x],u[f],w+pack,w+op
    # A genuinely later actual argument H has type K-1.
    H,_=e.grow(K-1,3)
    for k in [1,0]:
        w,u=entry(k)
        x,f,H,pack,op=u[x],u[f],u[H],w+pack,w+op
        assert e.maps(pack,p)==f and e.maps(op,xp)==x

    _,q=e.grow(K-1,3)
    handler,receiver=q+1,q+2
    w,u=e.call(pack,R-1)
    y=u[H]
    assert u[f]==p and u[x]==xp and y>p and e.P[y]==-(K-1)
    assert e.maps(w+q,x)==xp and e.maps(w+q,H)==y
    _,payload=e.grow(K-1,1)
    v,z=e.call(w+receiver,0)
    packet=v+payload
    assert z[p]==f and z[xp]==x and z[y]==H
    assert e.maps(packet,p)==f and e.maps(packet,y)==H

    b,d=e.call(op,R-2)
    assert d[x]==xp and d[f]==p
    assert e.maps(b+packet,p)==p and e.maps(b+packet,y)==d[H]
    # Without the inverse clause, H would get a fresh ghost outside Q.
    assert d[H]>p and len(e.A[b+packet][1][0])>y
    a,l=e.call(b+packet,p)
    assert l[xp]==xp and l[d[H]]==y
    h=a+b+handler
    assert e.maps(h,x)==xp and e.maps(h,H)==y
    # Delivery to the originally packed command and then to a handler
    # supplied only at open time. The hidden private name is not an input.
    c,v=e.call(w+q,R-2)
    assert v[xp]==x and v[y]==H
    assert e.maps(c+h,H)==H and e.maps(c+h,x)==x
    e.call(c+h,1)
    print(dict(K=K,r=r,item=j+1,entries=5+extra,edge_count=e.steps,
               calls=e.calls,slots=e.max_slots,records=e.max_records,
               path_H=[H,y,H,d[H],y,H]))


def low(K,r,k,priv):
    # A level-1 object sealed at height 0 must have a usable later marker.
    # Leave enough level-1 slots to the right of BOTH private cuts first.
    R=r+3
    e=State(K+2)
    e.grow(K+1,R+3)
    if K>1:
        e.grow(K,7)
        e.call(R+9,R+8)
    else:
        e.call(R+2,R+1)
    p,a=e.grow(1,6)
    # p,p+1 private; p+2 a spare; public records in slots a+3 and later
    p+=priv
    op=a+4
    _,t=e.grow(0,2)
    # Use the saved 'op' to restore the name before delivering the proof.
    d,u=e.call(op,R-1)
    assert u[p]==p
    assert e.A[d+t][3]>p
    z,_=e.call(d+t,p)
    assert e.h==0 and e.bounded==1
    assert gate(e.P,e.A)[0]>p
    # The second command may still use its earlier cut.
    e.call(z+d+t+1,0)
    assert e.h==0 and e.bounded==2
    # Re-run a longer allocation at the ordinary public cuts.
    e=State(K+2)
    e.grow(K+1,R+3)
    e.grow(1,k+3)
    _,q=e.grow(0,2)
    off,_=e.call(q+1,2)
    assert e.bounded==1
    e.call(off+q,0)
    assert e.bounded==2
    return 4

if __name__=="__main__":
    for args in [(2,1,0),(2,1,18),(2,2,3),(3,1,3),(4,3,1)]:
        test(*args)

    print('restricted calls',sum(low(K,r,k,p) for K in (1,2,3,4) for r in (1,2,4) for k in (1,3,9,27) for p in (0,1)))

"""Embed individual projected ZW-r child paths after an extra initial row.
Neither accumulated rank nor a Veblen name is computed here.
"""
from check_delta import ordinary
import random,time
from collections import Counter
from dataclasses import dataclass

def marks(z):return [i for i,e in enumerate(z[1]) if len(e[2])==i]
def live(e):return e[1]>=0 and e[2][e[1]]==e[1]
def lower(z,h):return (h,z[1])
def back(z,j):return ordinary([lower(z,2)],1)[1+j]
@dataclass
class Pair:
    a:tuple
    b:tuple
    m:list
    actions:list
    sources:list
    def verify(self):
        X,Y=self.a[1],self.b[1]
        assert self.a[0]==self.b[0]
        assert len(self.m)==len(self.actions)==len(self.sources)==len(X)
        assert self.m==sorted(set(self.m))
        assert all(self.actions[i]<=q and (not i or self.m[i-1]<self.actions[i])
                   for i,q in enumerate(self.m))
        assert Y
        assert all(self.m[x] in marks(self.b) for x in marks(self.a))
        assert all((x in marks(self.a))==(k in marks(self.b)) for x,k in enumerate(self.m))
        image=set(self.m)
        for j,(x,i,f) in enumerate(X):
            y,r,g=Y[self.actions[j]]
            s=self.sources[j]
            assert x is s.a and y is s.b
            assert Y[self.m[j]][0][0]==x[0]
            if i>=0:
                assert r==s.m[i]
                assert live(X[j])==live(Y[self.actions[j]])
            else:assert r<0
            assert all(g[s.m[h]]==self.m[v] for h,v in enumerate(f))
            cols=set(s.m)
            assert all((h in cols)==(v in image) for h,v in enumerate(g))
            if len(f)==j:
                assert s.m==self.m[:j]
                assert self.actions[j]==len(g)
        stats['checked']+=1
        stats['max_table']=max(stats['max_table'],len(Y))

def grow(v,k):
    assert v.a[0]>2 and v.b[1]
    ma,mb=marks(v.a),marks(v.b)
    r,s=len(ma),len(mb)
    def pos(j):
        if j==0:return 0
        if j>r:return s+j-r
        return mb.index(v.m[ma[j-1]])+1
    u=ordinary([v.a],k+1)
    # The modified branch is only used at empty tables, so not here.
    b=ordinary([v.b],pos(k)+1)
    m=v.m[:]
    actions=v.actions[:]
    src=v.sources[:]
    stats['growth']+=1
    for j in range(k+1):
        q=Pair(u[j],b[pos(j)],m[:],actions[:],src[:])
        q.verify()
        x=len(v.b[1])
        m.append(x+pos(j+1)-1)
        actions.append(x+pos(j))
        if m[-1]!=actions[-1]:stats['split']+=1
        src.append(q)
    return q

def move(v,j):
    assert v.a[0]==2
    src=v.sources[j]
    k=v.actions[j]
    A=back(v.a,j)
    B=back(v.b,k)
    if not live(v.a[1][j]):
        assert not live(v.b[1][k])
        assert A[0]==src.a[0] and B[0]==src.b[0]
        assert A[1] is src.a[1] and B[1] is src.b[1]
        return src
    stats['active']+=1
    q=Pair(A,B,src.m+[len(src.b[1])+x for x in v.m],
           src.actions+[len(src.b[1])+x for x in v.actions],src.sources+v.sources)
    q.verify()
    return q

if __name__=='__main__':
    rng=random.Random(6)
    start=time.monotonic()
    stats=Counter()
    for _ in range(1800):
        h=rng.randint(3,8)
        # The second child of an empty seed has just one dummy row, with no cut.
        v=Pair((h,[]),ordinary([(h+1,[])],2)[1],[],[],[])
        v.verify()
        for j in range(rng.randrange(3,26)):
            if len(v.b[1])>75:break
            if v.a[0]>2:v=grow(v,rng.choice([0,0,1,1,2,3,4,5]))
            elif v.a[1]:v=move(v,rng.randrange(len(v.a[1])))
            else:break
        assert time.monotonic()-start<120
    print('padded controls OK',dict(stats))

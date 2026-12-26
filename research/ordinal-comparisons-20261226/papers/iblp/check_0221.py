"""Native tests for the lower bound at 0221. Python >=3.9.
Only the tracked rows are predicted; unselected subtrees use native expansion.
"""
from check_sheet import pattern, ib, chain, face
from collections import Counter
import sys, random

ST=Counter()
def top(a): return len(a.rows)-1
def turn(a,m):
    b,t=ib._apply_number(a,m,True)
    assert t==m,(t,m,top(a),a.rows[-1])
    ST['steps']+=1
    ST['longest']=max(ST['longest'],top(b))
    return b
def trim(a,u):
    assert 0<=u<=top(a)
    ST['steps']+=top(a)-u
    while top(a)>u:a.cut()
def expose(a,h):
    k=0
    while a.rows[-1]!=[h,top(a)]:
        k+=1
        assert k<50000 and a.rows[-1][-2]>=h,(top(a),h,a.rows[-1])
        a=turn(a,1)
    ST['exposed']+=1
    return a
def dim(a,v):return len(a.rows[v])-a.rows[0][v-1]-1

def graft(a,v,k):
    # k consecutive rows strictly right of v, with origin shifted down to h+1.
    def grab(i):
        return tuple(x-v for x in a.rows[i]),a.rows[0][i-1],tuple(sorted(x-v for x in a.mask[i]))
    return tuple(grab(i) for i in range(v+1,v+k+1))

def cargo(a,h,j,n):
    # h is followed by the closed chain, then n rows rooted at y1.
    def f(x):
        assert x==h+1 or x>h+j+1
        return 0 if x==h+1 else x-h-j-1
    return tuple((tuple(f(x) for x in a.rows[i]),a.rows[0][i-1],tuple(sorted(f(x) for x in a.mask[i])))
                 for i in range(h+j+2,h+j+2+n))
def load(a,h,j,n,word=()):
    # In this copy take n leading cargo rows before executing an independent path.
    assert n>=1
    trim(a,h+j+1+n)
    for k in word:
        assert a.rows[-1][-1-a.rows[0][-1]]>h+1 or k==0
        a=turn(a,k)
    assert top(a)>h+j+1
    new=cargo(a,h,j,top(a)-h-j-2)
    a=expose(a,h+1)
    u=top(a)
    a=turn(a,2)
    trim(a,u+j)
    assert a.rows[-1][j+2:]==[h]+list(range(u,u+j+1)),(a.rows[-1],h,j)
    return a,new

def seed(n=1,word=(),m=2):
    a=turn(pattern('0221'),n+1)
    assert top(a)==7*(n+1)
    base=turn(pattern('0221'),n) if n>1 else pattern('0220')
    assert cargo(a,4,2,n*7)==graft(base,0,n*7)
    a,r=load(a,4,2,n*7,word)
    u=top(a)
    delta=u-3
    a=turn(a,m+1)
    ends=[u+i*delta for i in range(1,m)]+[6+m*delta]
    trim(a,ends[-1])
    return Test(a,[r],ends,[[i-1,i-1] for i in range(m-1)]+[[m-2]])

def activate(a,pts):
    # Lift old representatives to the first row of their respective families.
    p=top(a);b=a.rows[-1][-2]
    B=ib._copy_full(a)
    B.cut()
    rec={}
    q=p
    M={}
    while q<=top(B):
        M[b+len(M)]=q
        ib._mark_completion(B,q,rec)
        s=ib._native_completion(B,q,rec)
        q+=s+1
    ac=turn(a,2)
    assert ib._pattern_equal(B,ac)
    return ac,[M[x] for x in pts]

class Test:
    def __init__(self,a,payload,ends,requirements):
        self.a,self.pay,self.e,self.req=a,payload,ends,requirements
        self.K=1+len(payload)
        self.check()

    def check(self,spent=False):
        a=self.a;K=self.K
        assert self.e[-1]==top(a)
        assert len(self.req)==len(self.e)
        F=[chain(a,e,len(row)+1-int(spent and i==len(self.e)-1))
           for i,(e,row) in enumerate(zip(self.e,self.req))]
        # Every row points to an exact earlier column, the very first to the scaffold.
        W=a.rows[F[0][K]][:K+2]
        assert len(W)==K+2 and chain(a,W[-1],K+1)==W
        H={}
        for j in range(K,1,-1):
            h=W[0]
            H[j]=h
            assert dim(a,W[-1])==1,(j,W,a.rows[W[-1]])
            S=a.rows[W[j]][:j+2]
            assert chain(a,S[-1],j+1)==S
            assert dim(a,S[-1])==1
            assert a.rows[h]==S[-2:]+[h] and a.rows[0][h-1]==1
            P=list(range(h,h+j+2))
            for t in range(1,j+1):
                face(a,S,W,t)
                face(a,S,P,t)
            assert a.rows[h+j+1]==S+P and a.rows[0][h+j]==j+2
            pay=self.pay[j-2]
            assert W[1]==h+j+2+len(pay),(j,h,W[1],len(pay))
            assert cargo(a,h,j,len(pay))==pay,(h,j,'payload')
            W=S[:-1]
        W=a.rows[F[0][K]][:K+2]
        for i,row in enumerate(self.req):
            if i<len(F)-1:
                assert len(row)==K
                assert dim(a,F[i][-1])==1,(i,F[i],a.rows[F[i][-1]])
            assert (W if not i else F[i-1])[-1]<F[i][0]
            for t,y in enumerate(row,1):
                assert -1<=y<i
                face(a,W if y==-1 else F[y],F[i],t)
        ST['checks']+=1
        self.h=H;self.F=F

    def split(self,j,n=None,word=()):
        # Use up the terminal guard, insert one slot before j.
        assert 2<=j<=len(self.req[-1])+1
        h=self.h[j]; v=self.pay[j-2]
        if n is None:n=len(v)
        assert 1<=n<=len(v)
        a=expose(self.a,h)
        u=top(a)
        b=a.rows[h][-2]
        a=turn(a,2)
        a,r=load(a,u,j,n,word)
        d=top(a)-b
        a=turn(a,2)
        trim(a,u+d)
        assert a.rows[-1][-2]==b+d
        ends=self.e[:-1]+[self.F[-1][-2]]
        a,X=activate(a,[x+d for x in ends])
        if j==len(self.req[-1])+1:
            X[-1]+=1
        self.a=a
        self.pay.insert(j-2,r)
        self.K+=1
        for row in self.req:row.insert(j-1,row[j-2])
        ST['splits']+=1
        ST['interior']+=int(2<j<self.K-1)
        self.e=X
        assert top(a)==X[-1],(top(a),X)
        # Last row has been used as a guard; its image is no longer present.
        self.check(True)

    def truncate(self,t,spent=True):
        # Retain exactly the first t slots of the terminal (t>=1).
        assert 1<=t<len(self.req[-1])
        v=self.e[-1]
        for i in range(len(self.req[-1])-t-int(spent)):v=self.a.rows[v][-2]
        trim(self.a,v)
        self.e[-1]=v
        del self.req[-1][t:]
        self.check()
        ST['trims']+=1

    def ordinary(self,t,m=1,split=False):
        # t in [1,K), all upper edges inherited from c.
        old=self.req[-1]
        c=old[t-1]; assert c>=0 and m>=1
        a=self.a
        u=self.e[-1]
        for i in range(len(old)-t+int(not split)):u=a.rows[u][-2]
        trim(a,u)
        p=a.rows[u][-a.rows[0][-1]-1]
        assert p==self.F[c][t]
        delta=u-p
        a=turn(a,m+1)
        x=len(self.e)-1
        E=self.e[:-1]
        R=self.req[:-1]
        for i in range(1,m+1):
            for y in range(c,x):
                E.append(self.e[y]+delta*i)
                L=[]
                for r,q in enumerate(self.req[y],1):
                    if y==c and r<t:q=old[r-1];b=i-1
                    else:b=i
                    L.append(q+(x-c)*b if q>=c else q)
                R.append(L)
        E[-1]=a.rows[E[-1]][-2]
        R[-1]=R[-1][:-1]
        trim(a,E[-1])
        self.a,self.e,self.req=a,E,R
        self.check()
        ST['copies']+=m
    def delete(self):
        self.e.pop();self.req.pop()
        if len(self.e)>1:
            self.e[-1]=self.a.rows[self.e[-1]][-2]
            self.req[-1]=self.req[-1][:-1]
        trim(self.a,self.e[-1])
        self.check()
        ST['deletes']+=1

def main():
    rng=random.Random(257)
    for n,w in [(1,()),(1,(2,)),(1,(1,1)),(2,(1,2))]:
        s=seed(n,w,m=5)
        for i in [2,3,3]:
            s.split(i);s.ordinary(i,1,True)
        s.truncate(2,False)
        s.ordinary(1,2)
        s.delete()
        s=seed(n,w)
        for i in [2,2,2]:
            s.split(i);s.truncate(i-1)
    for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 12):
        s=seed(1,m=rng.randint(2,6))
        for k in range(6):
            if top(s.a)>550:break
            avail=[i for i in range(2,len(s.req[-1])+2)
                   if s.req[-1][i-2]>=0 and len(s.pay[i-2])>0]
            if not avail:break
            j=rng.choice(avail)
            if k and rng.random()<0.3:
                s.ordinary(j-1,rng.randint(1,3))
                continue
            s.split(j,rng.randint(1,len(s.pay[j-2])))
            if rng.random()<0.3:s.truncate(j-1)
            else:s.ordinary(j,rng.randint(1,2),True)
    print(dict(ST))
if __name__=='__main__':main()

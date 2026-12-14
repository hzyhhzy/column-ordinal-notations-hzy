"""Verify the ordinary two-row witnesses for WBM-C (1,4)[3][m].
Proof uses arbitrarily many finite steps. This check is bounded in every
dimension and exercises actual calls to wbm_c.expand. Arguments as in
a3_oracle.py. Run with Python 3.10 or newer, with assertions enabled.
"""
from dataclasses import dataclass
from time import monotonic
from collections import Counter, deque
from random import Random
from a3_oracle import concrete as C
from a3_control import stats

HEIGHT=[0,5,22,72,210,580,1559]
WIDTH=3400
MAX_STEPS=16000
MAX_CHECKED=1800000
OUT=Counter()


def contracted(A):
    assert not A[0].d and A[1].p==(0,)
    assert all(c.d==2 for c in A[1:])
    return tuple(() if c.p==(0,) else tuple(j-1 for j in c.p) for c in A[1:])


def cut(X,n):
    if not n or not X[-1]:return X[:-1]
    x=len(X)-1
    r,p=len(X[-1])-1,X[-1][-1]
    width=x-p
    if x+n*width>WIDTH:raise OverflowError
    def move(i,j):return i+j*width if i>=p else i
    out=list(X[:-1])
    for j in range(1,n+1):
        out.append(tuple(move(i,j-1) for i in X[-1][:r])+X[p][r:])
        for col in X[p+1:-1]:
            out.append(tuple(move(i,j) for i in col))
    return tuple(out)


def on_chain(T,x,r,p):
    while x>p:
        if len(T[x])<=r:return False
        x=T[x][r]
    return x==p


def peel(T,r,p):
    strict=0
    col=T[-1]
    while len(col)!=r+1 or col[-1]!=p:
        assert len(col)>r and strict<=(len(T)+1)**2,(len(T),strict,col,r,p)
        z=col[-1]
        a=len(col)-1
        col=col[:a]+T[z][a:]
        strict+=1
    OUT['seam reductions']+=strict
    return T[:-1]+(col,)


@dataclass
class State:
    A: tuple                 # published WBM-C columns, incl. outer root
    T: tuple                 # ordinary BMS target (no outer root)
    f: tuple                 # injection on contracted source
    active: int              # last unchanged original column
    tags: dict               # i -> (donor in T, remaining credit, or -1)

    def verify(self):
        B=contracted(self.A)
        T,f=self.T,self.f
        OUT['positions']+=len(T)
        assert len(f)==len(B) and f[-1]==len(T)-1
        assert all(a<b for a,b in zip(f,f[1:]))
        assert all(f[i]==i for i in range(self.active+1))
        for i,col in enumerate(B):
            if i in self.tags:
                d,h=self.tags[i]
                assert len(col)==2 and col[0]==col[1] and d<f[i]
                assert on_chain(T,f[i],0,d)
                assert on_chain(T,d,1,f[col[1]]) and on_chain(T,d,0,f[col[0]])
                if h>=0:
                    assert d==self.active+h and self.A[i+1].q==2
                    assert col[0]<self.active
                    if h:
                        assert T[d]==(d-1,self.active-1)
                else:
                    assert self.A[i+1].q<=1
            else:
                assert self.A[i+1].q<=1 or i<=self.active
                for r,p in enumerate(col):
                    assert p not in self.tags and on_chain(T,f[i],r,f[p])
        return self

    def trim(self,i):
        assert 0<=i<len(self.f)
        return State(self.A[:i+2], self.T[:self.f[i]+1], self.f[:i+1],
                     min(i,self.active), {z:c for z,c in self.tags.items() if z<=i})

    def advance(self,n):
        A,T,f=self.A,self.T,self.f
        B=contracted(A)
        x=len(B)-1
        assert x>0
        if n==0 or not B[-1]:
            OUT['deletion']+=1
            return self.trim(x-1).verify()
        p=B[x][-1]
        R=len(list(C.returns(A)))
        if x+n*(x-p+R)+1>WIDTH:raise OverflowError
        AA=C.expand(A,n)
        tags={i:v for i,v in self.tags.items() if i<x}
        if x==self.active:
            assert x>=1 and p==x-1 and B[x]==(p,p)
            h=max(0,HEIGHT[x-1]-1)
            N=h+n*(R+1)
            TT=cut(T,N)
            ff=f[:-1]+tuple(range(x+h,x+N))
            for i in range(x,len(ff)):
                if (i-x)%(R+1):
                    tags[i]=(p+h,h)
            OUT['original']+=1
            return State(AA,TT,ff,x-1,tags).verify()
        q=-1
        if x in self.tags:
            d,q=self.tags[x]
            T=peel(T,0,d)
            T=T[:-1]+(T[d],)
            OUT['restore']+=1
            if q<0:OUT['dormant restore']+=1
            if R:
                assert q>=1
                OUT['nonempty returns']+=1
                if any(t-2>p for t,_,_ in C.returns(A)):
                    OUT['later pivot']+=1
        else:
            OUT['ordinary copy']+=1
        assert not R or q>0
        T=peel(T,len(B[x])-1,f[p])
        k=f[x]-f[p]
        TT=cut(T,n*(R+1))
        ff=list(f[:-1])
        for j in range(n):
            slot=1+j*(R+1)
            for i in range(p,x):
                if i in self.tags:
                    d,_=self.tags[i]
                    tags[len(ff)]=(d+slot*k if d>=f[p] else d,-1)
                ff.append(f[i]+slot*k)
            for y in range(R):
                tags[len(ff)]=(self.active+q-1,q-1)
                ff.append(f[p]+(slot+y+1)*k)
        TT=TT[:ff[-1]+1]
        return State(AA,TT,tuple(ff),self.active,tags).verify()

def start(m):
    A=C.expand(C.from_counts((1,3,4,8)),m)
    return State(A,contracted(A),tuple(range(m+2)),m+1,{}).verify()


def run(seconds=18):
    deadline=monotonic()+seconds
    rng=Random(1348)
    trials=0
    for turn in range(600):
        for m in range(7):
            S=start(m)
            for j in range(15):
                if trials>=MAX_STEPS or OUT['positions']>=MAX_CHECKED or monotonic()>deadline:
                    return trials
                trials+=1
                if len(S.f)<2:break
                if j and S.tags and rng.randrange(4):
                    live=[i for i,(_,h) in S.tags.items() if h>=0]
                    choices=live if live and rng.randrange(2) else list(S.tags)
                    i=rng.choice(choices)
                    S=S.trim(i).verify()
                elif j and rng.randrange(3)==0:
                    i=rng.randrange(1,len(S.f))
                    S=S.trim(i).verify()
                try:
                    S=S.advance(rng.randrange(1,4) if not j else rng.choice((0,1,1,1,2)))
                except OverflowError:
                    OUT['skipped at width cap']+=1
                    break
    return trials

if __name__=='__main__':
    print(run(),dict(OUT))

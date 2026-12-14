"""Widths at lambda_t = omega^(omega^(omega*t)) below S5 of ZW-Delta.
The high-action calculation is followed by actual core fs calls and
a fresh projection of the reached tables. Run with argument 505 to print
this particular counting word. No dependence on any external files.
"""
from zw_delta import fs, key
from check_s5 import state,back,grow,exponent
import sys, time

class WireState:
    __slots__=('h','p','L','a','r','d')
    def __init__(self,h,p,L,a):
        self.h,self.p,self.L=h,p,L
        dct={}
        for j,i,t in a:
            dct.setdefault((i,t.r),(j,i,t))
        self.a=list(dct.values())
        self.r=state(h,p,dct)
        self.d=exponent(self.r)[0]
    def pick(self,t):
        if self.h==3:
            a=self.a.copy()
            for k in range(self.p+2):
                y=WireState(2,self.p,self.L+k,a)
                if y.d>=t:return ('g',k,y)
                if k:a.append((self.L+k,k-1,y))
        else:
            for j,i,v in self.a:
                if exponent(back(self.r,i,v.r))[0]>=t:
                    n=WireState(v.h,v.p,v.L+self.L,
                      v.a+[(v.L+j1,i1,v1) for j1,i1,v1 in self.a if i1<i])
                    return ('a',j+1,n)
        assert False
def start(n):
    a=[]
    for p in range(n+1):
        a.append(WireState(3,p,p,((j+1,j,a[j+1]) for j in range(p-1))))
    return a
S=start(5)
def path(t):
    p=next(j for j in range(2,6) if S[j].d>=t)
    assert S[p-1].d<t<=S[p].d
    v=S[p]
    w=5+p
    trace=[]
    while v.h==2 or v.d>t:
        op,k,v=v.pick(t)
        w+=k
        assert v.L<=w
        trace.append((op,k,v.d,v.L))
        assert len(trace)<5000
    assert v.h==3 and v.d==t
    return w,trace

def inspect(a):
    """Read the actual high commands from the indexed reference rule."""
    cols={}
    def read(x):
        if x in cols:return cols[x]
        h,W,_=a[x]
        assert 2<=h<=4
        A=set()
        p=0
        for j,(src,i,f) in enumerate(W):
            if j==len(f) and a[src][0]==4:
                assert j==p
                p+=1
            if i>=0 and f[i]==i:
                # The paths to the specified principal terms only use high cuts.
                assert a[W[i][0]][0]==4 and i<p
                A.add((i,read(src)))
        cols[x]=state(max(2,h-1),p,A)
        return cols[x]
    return read(len(a)-1)

def replay(t,show=False):
    width,trace=path(t)
    p=next(i for i in range(2,6) if S[i].d>=t)
    a=fs(fs(None,5),p+1)
    assert inspect(a)==S[p].r
    line=['S5['+str(p+1)+']']
    for op,k,d,L in trace:
        i=len(a)-1
        if op=='g':
            assert a[-1][0]==4
            a=fs(a,k+1)
            line.append('['+str(k+1)+']')
            for b in range(i,i+k):
                assert exponent(inspect(a[:b+1]))[0]<t
        else:
            assert a[-1][0]==3
            a=fs(a,1)
            assert a[-1][0]==2
            q=inspect(a)
            assert exponent(q)[0]>=t
            for j,(u,r,f) in enumerate(a[-1][1][:k]):
                if r>=0 and f[r]==r:
                    val=exponent(back(q,r,inspect(a[:u+1])))[0]
                    assert (val>=t)==(j==k-1)
                else:assert j!=k-1
            a=fs(a,1)
            off=len(a)-i-k-1
            assert off>=0
            line.append('[1][1]' + ('[0]^'+str(off) if off else ''))
            for _ in range(off):a=fs(a,0)
        assert len(a)==i+1+k and len(a[-1][1])==L
        assert exponent(inspect(a))[0]==d
    assert a[-1][0]==4 and exponent(inspect(a))==(t,0)
    assert len(a)==width
    if show:
        print('t',t,'width',width,'steps',len(trace))
        print(' '.join(line))
        print(','.join(map(str,key(a)[1])))
    return width

def main():
    if len(sys.argv)>1:
        t=int(sys.argv[1])
        assert 2<=t<=516
        replay(t,True)
        return
    start=time.monotonic()
    counts=[]
    for t in range(2,517):
        w,trace=path(t)
        counts.append((w,t))
        assert time.monotonic()-start<100
    assert max(counts)==(523,505)
    print('maximum',max(counts),'among',len(counts))
    for t in range(2,517):
        w=replay(t)
        if t in (2,3,4,5,9,12,13,20,31,100,256,257,258,500,505,506,515,516):
            print(t,w,flush=True)
        assert time.monotonic()-start<180
    for y in S:
        print('seed',y.p,y.d,'growth d',[exponent(g)[0] for g in grow(y.r)])
    print('raw replay passed')
if __name__=='__main__':main()

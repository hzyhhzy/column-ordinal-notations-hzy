"""Exact count words for f^a(epsilon^b(x)), 0 < x <= eps_0."""
from support import counts,read,fs,one,walk,words,records,view
from path import path
from veblen import value,V,f,fmt

eps0=read((1,3))
zeta=read((1,3,5))
g0=read((1,3,6,8))

def base(a,b):
    if a<0 or b<0 or type(a)!=int or type(b)!=int:raise ValueError
    if not a:return fs(zeta,b) if b else eps0
    if not b:return fs(g0,a-1) if a>1 else read((1,3,6))
    return walk([a]+[1]*(a+1)+[0,b],g0)

def push(a,b,C,trace=None):
    if not C or counts(C)>(1,3):raise ValueError('0 < x <= epsilon_0 required')
    X=base(a,b)
    for i in path(eps0,C):
        seq=[i] if i else [1]*(a+b)+[0]
        if trace is not None:trace.extend(seq)
        X=walk(seq,X)
    return X

def check(w=5,j=4):
    cnt=edges=tops=maxlen=0
    for a in range(j+1):
        for b in range(j+1):
            if a+b>j:continue
            start=base(a,b)
            m=2 if not a+b else 4+2*a+b if a*b else 3+a+b if b or a>1 else 3
            assert len(start)==m,(a,b,len(start),m)
            tops+=1
            for C in words(w,1):
                p=list(path(eps0,C))
                seq=[]
                X=push(a,b,C,seq)
                t=value(C)
                for _ in range(b):t=V((),t)
                for _ in range(a):t=f(t)
                assert t==value(X),(a,b,view(C),view(X),fmt(t),fmt(value(X)))
                assert records(read(counts(X)))==records(X)
                if a+b:
                    assert len(X)==m+sum(p)+(a+b-1)*p.count(0),(a,b,view(C),seq,len(X))
                cnt+=1
                maxlen=max(maxlen,len(X))
                if C[-1]!=one[0]:
                    for n in (1,2,5):
                        assert counts(fs(X,n))==counts(push(a,b,fs(C,n))),(a,b,view(C),n)
                        edges+=1
    print('depth',j,'width',w,'pairs',tops,'words',cnt,'edges',edges,'longest',maxlen)

if __name__=='__main__':
    import sys
    if len(sys.argv)==4:
        a,b=map(int,sys.argv[1:3])
        C=read(tuple(map(int,sys.argv[3].split(','))))
        P=[]
        X=push(a,b,C,P)
        print(view(base(a,b)),P,'->',view(X))
        print(fmt(value(X)))
    else:check(*map(int,sys.argv[1:]))

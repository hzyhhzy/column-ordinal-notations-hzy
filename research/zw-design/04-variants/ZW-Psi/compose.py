"""Compile finite compositions of Veblen functions with arbitrary indices below epsilon_0."""
from stack import base,eps0
from support import read,view,one,walk,counts,fs,records,words
from path import path
from veblen import value,V,f,fmt

def indices(a,levels,C):
    if type(a)!=int or a<0 or not C or counts(C)>(1,3):raise ValueError
    if not a and not levels:
        yield from path(eps0,C)
        return
    K=eps0 if levels else ()
    h=a
    for L,b in levels:
        if type(b)!=int or b<1 or L is None or counts(L+one)>counts(K):raise ValueError
        for n in path(K,L+one):
            if n:yield n
            else:
                yield from [1]*(h+1)
                yield 0
        yield b
        K=L
        h+=b
    if C==one:
        yield from [1]*h
        yield 0
        return
    for n in path(K,()):
        assert not n
        yield from [1]*(h+1)
        yield 0
    for n in path(eps0,C):
        if n:yield n
        else:
            yield from [1]*h
            yield 0

def build(a,levels,C):
    return walk(indices(a,levels,C),base(a+int(bool(levels)),0))

def test(a,levels,C,edges=True):
    s=list(indices(a,levels,C))
    start=base(a+int(bool(levels)),0)
    x=walk(s,start)
    v=value(C)
    for L,b in reversed(levels):
        for _ in range(b):v=V(value(L),v)
    for _ in range(a):v=f(v)
    assert value(x)==v,(a,[(view(K),b) for K,b in levels],view(C),s,view(x),fmt(value(x)),fmt(v))
    if a or levels:assert len(x)==len(start)+sum(s)-s.count(0),(s,view(x))
    assert records(x)==records(read(counts(x)))
    if edges and C[-1]!=one[0]:
        for n in (1,2,5):assert counts(fs(x,n))==counts(build(a,levels,fs(C,n))),(a,s,n)
    return len(x)

def check(w=4):
    t=m=e=0
    H=[(),one,one*2,read((1,2)),read((1,2,2)),read((1,2,3))]
    for a in (0,1,2):
        for C in words(w,1):
            m=max(m,test(a,[],C))
            t+=1
            if C[-1]!=one[0]:e+=3
    for i,j in enumerate(H):
        for a in (0,1,2):
            for levels in [[(j,1)],[(j,2)]]+([[(j,2),(H[i-1],1)]] if i else []):
                for C in words(w,1):
                    m=max(m,test(a,levels,C))
                    t+=1
                    if C[-1]!=one[0]:e+=3
    print('V compositions',t,'edges',e,'max length',m)

if __name__=='__main__':
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 4)

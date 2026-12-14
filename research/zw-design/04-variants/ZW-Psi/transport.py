"""Transport into V arguments, zero-argument indices, or through several levels.
For the numerical meaning the fixed left terms must be below the target, see lift.zh-CN.md.
"""
from support import read,counts,records,one,omega,fs,view,words,walk
from verify import EE
from path import path
from zpsi import T
from veblen import value,V,f

def inside(X,op):
    if op=='Q':
        t=X[-1][1]
        if not t:return one
        if t[0]<0 and not t[-1][2]:return t[-1][0]
        raise ValueError('Need an empty-environment row')
    d,r,B,K=X[-1][1]
    if d<=0:raise ValueError('Expected a V marker')
    if op=='B':return B
    if op=='I' and not B:return K
    if op=='F' and not B and K:
        h,t=K[-1]
        if not t:return one
        if t[0]==-d and t[1]==r and not t[-1][2]:return t[-1][0]
    raise ValueError('Expected V argument B, V index I at argument 0 or empty-environment F control')

def move(X,U,Y,ops,report=False):
    if not Y or not U or not ops:raise ValueError('Need nonempty words and a slot')
    layers=[]
    A=X
    for op in ops.replace('F','IQ'):
        layers.append((A,op))
        A=inside(A,op)
    if A[-len(U):]!=U:raise ValueError('Wrong suffix')
    steps=list(path(U,Y))
    goal=A[:-len(U)]+Y
    for Z,op in reversed(layers):
        trace=[]
        for i in steps:
            m=len(Z)
            Z=fs(Z,i or 1)
            trace.append(i or 1)
            if not i:
                cut=m
                trace.extend([0]*(len(Z)-cut))
                Z=Z[:cut]
        assert records(inside(Z,op))==records(goal)
        steps,goal=trace,Z
    return (goal,steps) if report else goal

def check(w=6):
    start=read(EE)
    low=read((1,3))
    double=read((1,3,6,7,9,10,13))
    single=read((1,3,4,7))
    more=read((1,3,4,7,8))
    nV=nF=nI=nE=0
    for C in words(w,1):
        seq=list(path(low,C))
        for begin,ops,tag in [(single,'B','one'),(double,'IB','two'),(more,'BB','two')]+(
                [(start,'B','lambda')] if C!=one else []):
            Z,trace=move(begin,low,C,ops,True)
            assert records(Z)==records(read(counts(Z)))
            assert counts(walk(trace,begin))==counts(Z)
            assert len(Z)==len(begin)+sum(seq)+(len(ops)-1)*seq.count(0)
            if tag!='lambda':
                a=V((),value(C))
                target=f(a) if ops=='IB' else V((),a) if ops=='BB' else a
                assert value(Z)==target
            if C[-1]!=one[0]:
                for n in (1,2,5):
                    assert counts(move(begin,low,fs(C,n),ops))==counts(fs(Z,n))
                    nE+=1
            if len(ops)>1:nI+=1
            else:nV+=1
    for d,r in ((1,1),(2,2),(3,1)):
        U=read((1,7))
        X=((0,T(d,r,U)),)
        for C in words(min(w,5),3):
            Z=move(X,U,C,'F')
            if C[-1]!=one[0]:
                for n in (1,2,5):
                    B=fs(Z,n)
                    assert inside(B,'F')==fs(C,n)
                    assert records(move(X,U,fs(C,n),'F'))==records(B)
            nF+=1
    for d in (1,2,4):
        X=read((1,2*d+2))
        for n in range(1,14):
            Y=move(X,omega,one*n,'F')
            assert records(Y)==records(read(counts(Y)))
            if n>1:assert counts(Y)==counts(fs(X,n-1))
    print('V arguments',nV,'nested',nI,'positive edges',nE,'auxiliary controls',nF,'standard controls',39)

if __name__=='__main__':
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 6)

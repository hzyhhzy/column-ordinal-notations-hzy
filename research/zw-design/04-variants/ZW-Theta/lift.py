"""All 1 <= xi <= eps_0. Lift the actual standard word for xi to eps_(lambda + xi)."""
from support import counts,fs,read,view,records,one
from verify import EE

BASE=read(EE)
ANCHOR=BASE[-1][1][2][:1]
SMALL=read((1,3))

def lift(C,trace=None):
    if not C or counts(C)>(1,3): raise ValueError('Need a standard word in [1,eps_0].')
    if C==one:return BASE[:23]
    U=SMALL
    X=BASE
    goal=counts(C)
    while counts(U)!=goal:
        if counts(U[:-1])>=goal:
            X=fs(X,1)[:len(X)]
            U=U[:-1]
            if trace is not None:trace.append(0)
        else:
            # The target extends U[:-1]. An overlong last copy may need trimming.
            assert U[-1]!=one[0]
            b=len(fs(U,1))-len(U)+1
            n=1+(len(C)-len(U))//b
            # Instead of relying on length for the last copy, locate the first full prefix >= C.
            lo,hi=1,max(1,n)
            while lo<hi:
                mid=(lo+hi)//2
                if counts(fs(U,mid))>=goal:hi=mid
                else:lo=mid+1
            n=lo
            U=fs(U,n)
            X=fs(X,n)
            if trace is not None:trace.append(n)
        assert counts(U)>=goal and X[-1][1][2]==ANCHOR+U
    assert len(X)<=34+2*len(C)-goal[-1]
    return X

def unlift(X):
    if counts(X)==EE[:23]:return one
    if not X or not X[-1][1]:raise ValueError('Not a lifted word')
    d,r,B,K=X[-1][1]
    if (d,r)!=(1,1) or K or B[:1]!=ANCHOR or not B[1:]:raise ValueError('No anchor')
    C=read(counts(B[1:]))
    if C!=B[1:] or counts(lift(C))!=counts(X):raise ValueError('Not a lifted word')
    return C

def check(w=7):
    from veblen import gen
    count=edges=tight=0
    top=(0,())
    for U in gen(w,(1,3)):
        trace=[]
        X=lift(U,trace)
        assert unlift(X)==U
        assert records(read(counts(X)))==records(X)
        if len(U)>1:
            assert sum(trace)+35==len(X)
            assert sum(k>0 for k in trace)<=len(U)+1-counts(U)[-1]
            assert sum(max(0,k-1) for k in trace)<=len(U)-2
            if len(X)==34+2*len(U)-counts(U)[-1]:tight+=1
        if U[-1]!=one[0]:
            for n in (1,2,3,5):
                assert counts(fs(X,n))==counts(lift(fs(U,n))),(view(U),n)
                edges+=1
        count+=1
        top=max(top,(len(X),counts(U)))
    print('lift',w,'words',count,'positive edges',edges,'tight',tight,'longest',top)

if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and ',' in sys.argv[1]:
        A=read(tuple(map(int,sys.argv[1].split(','))))
        trace=[]
        Y=lift(A,trace)
        print(view(A),'->',view(Y),'columns',len(Y),'lift steps',trace)
        print('inverse',view(unlift(Y)))
    else: check(int(sys.argv[1]) if len(sys.argv)>1 else 7)

"""Transport finite standard descent paths into a V argument or an empty-environment F control.
The interpretation as a value also needs the lower-barrier hypothesis in lift.zh-CN.md.
"""
from support import read,counts,records,one,omega,fs,view,words
from verify import EE
from path import path
from zw_theta import T

def argument(X,op):
    d,r,B,K=X[-1][1]
    if op=='V':return B
    S=K[-1][-1] if K and K[-1] else None
    if op!='F' or B or S is None or len(S)>1 or (S and S[0][2]):
        raise ValueError('Need an empty-environment control and zero V argument.')
    return S[0][0] if S else one

def move(X,U,Y,op):
    A=argument(X,op)
    if not Y or not U or A[-len(U):]!=U: raise ValueError('Wrong suffix or empty target.')
    R=A[:-len(U)]
    for n in path(U,Y):
        U=fs(U,n)
        m=len(X)
        X=fs(X,max(n,1))[:m+n+(op=='F')]
        assert argument(X,op)==R+U
        if op=='F':
            # Each previously appended control is a strict prefix at the time it is passed.
            assert all(not Z for _,_,Z in X[-1][1][3][-1][-1])
    return X

def check(w=6):
    # The V example has lambda on the left. The F test also uses isolated roots,
    # so it can take many labels beyond the short low examples.
    start=read(EE)
    U=read((1,3))
    nV=nF=0
    for C in words(w,1):
        if C==one:continue
        Z=move(start,U,C,'V')
        assert records(Z)==records(read(counts(Z)))
        if C[-1]!=one[0]:
            for n in (1,2,5):assert counts(move(start,U,fs(C,n),'V'))==counts(fs(Z,n))
        nV+=1
    for d,r in ((1,1),(2,2),(3,1)):
        U=read((1,7))
        X=((0,T(d,r,omega+U)),)
        for C in words(min(w,5),3):
            Z=move(X,U,C,'F')
            if C[-1]!=one[0]:
                for n in (1,2,5):
                    B=fs(Z,n)
                    assert argument(B,'F')==omega+fs(C,n)
                    # These are auxiliary single roots. The greedy lift also recovers this exact chain.
                    assert records(move(X,U,fs(C,n),'F'))==records(B)
            nF+=1
    for d in (1,2,4):
        # Standard example F_(d,1)(omega).
        X=read((1,2*d+2))
        for n in range(1,14):
            C=one*n
            Y=move(X,omega,C,'F')
            assert records(Y)==records(read(counts(Y)))
            if n>1:assert counts(Y)==counts(fs(X,n-1))
    print('V intervals',nV,'F isolated controls',nF,'F standard controls',39)

if __name__=='__main__':
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 6)

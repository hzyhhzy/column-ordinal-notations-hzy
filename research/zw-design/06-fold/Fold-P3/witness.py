"""Trace the actual eight-digit term in all three reference implementations."""
import sys
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
import fold_p3 as R
from reader import counts,decode,same
BASE=Path(__file__).resolve().parent.parent
def module(file):
    spec=spec_from_file_location(file.stem,file)
    mod=module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod
def old(core):
    A=None
    for n in (5,2,3,2,1,1,1):
        A=core.fs(A,n)
    _,_,h,E=A[-1][0]
    while not h: h,E=next(core.joins(E))
    i,D=R.gate(*E)
    J=[j for j,r in enumerate(E[1]) if any(r is t for t in D)]
    assert h==1 and i==0 and J==[1,3,4,6]
    assert [E[1][k][2] for k in J]==[(0,),(0,),(0,2),(0,)]
    print(core.__name__,len(E[1]),'cut',i,J)
    for n in (1,2,3,4):
        B=core.fs(A,n)
        for _ in range(2): B=core.fs(B,1)
        assert B[-2]==() and len(B[-1][0])==2 and len(B)==8+n-1+3
def gates(E):
    P,A=E
    return [[j for j,(_,B,f) in enumerate(A) if i<len(f) and f[i]==i and B[0][i]>0] for i,x in enumerate(P) if x>0]
def audit():
    for v in ('P','P2'):
        old(module(BASE/('Fold-'+v)/('fold_'+v.lower()+'.py')))
    A=None
    for n in (5,2,3,2): A=R.fs(A,n)
    for j,sizes in enumerate(([12],[23,14],[25,25,16],[30,27,17])):
        D,Z=A[-1][0][2]
        H=[s for h,E in D for s in R.focus(h,*E)]
        assert all(h==1 for h,E in H)
        assert [len(E[1]) for h,E in H]==sizes
        print('P3',j,counts(A),sizes,[gates(E) for h,E in H])
        if j<3:A=R.fs(A,1)
    assert counts(A)==(4,3,3,2,1,1,1,2)
    assert same(A,decode(counts(A)))
    assert [gates(E) for h,E in H][0]==[[1,3,4,6],[]]
    for n in (1,2,3,4,5,8,9,20):
        B=R.fs(A,n)
        assert same(B,decode(counts(B)))
        assert counts(B)==(4,3,3,2,1,1,1,1)+(2,)*n
        F=R.fs(R.fs(B,1),1)
        assert counts(F)==counts(B)[:-1]+(1,1,2)
    print('ok')
if __name__=='__main__': audit()

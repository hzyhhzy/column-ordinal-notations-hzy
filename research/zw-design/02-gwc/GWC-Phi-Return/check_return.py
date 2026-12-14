"""Targeted checks for the return rule, growth proof and affine index maps."""
from dataclasses import replace
from pathlib import Path
from time import monotonic
import importlib.util
from gwc_phi import expand, via, counts, stride
from phi_index import diagonal
from check_lift import equal

spec=importlib.util.spec_from_file_location('old',Path(__file__).parent/'参考/原版/gwc_phi.py')
old=importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
deadline=monotonic()+60

def trace(k,d=2,r=1):
    return (d+2,r+1,3,2,2,2,1,k)+(1,)*(3*(k-1))

def family():
    tests=0
    for d,r in ((2,1),(3,1),(2,4),(5,3)):
        for k in range(1,21):
            assert monotonic()<deadline
            steps=trace(k,d,r)
            A=via(*steps)
            U=old.via(*steps)
            assert old.counts(U)==counts(A)
            assert stride(A,A[-1])==k
            assert not A[-1].wires and counts(A[-1].a)==(1,2)
            for j in range(1,10):
                Y=expand(A,j)
                assert counts(Y[-1].a)==(1,)*(1+k*(j-1))
                assert counts(Y)[-1]==counts(A)[-1]-1+2*(j-1)+k*j*(j-1)//2
                assert counts(Y)[:-1]==counts(expand(A,j-1))
                assert counts(Y)[-1]-old.counts(old.expand(U,j))[-1]==(k-1)*j*(j-1)//2
                tests+=1
    print('families',tests)

def dummy():
    # D = (1,2) plus k ordinary roots. Each dummy allocates a binary
    # pair, discards its dynamic control, calls the first, restores D-1.
    steps=0
    for k in range(1,36):
        A=via(4,2,3,2,2,2,k)
        for p in range(1,k+1):
            assert monotonic()<deadline
            assert stride(A,A[-1])==p
            assert counts(A[-1].a)==(1,2)+(1,)*(k+1-p)
            A=expand(A,2)
            frozen=A[-2].a
            assert len(A[-1].wires)==1
            while A[-1].a:
                A=expand(A,1)
            A=expand(A,1)
            assert A[-1].a is frozen and not A[-1].wires
            assert stride(A,A[-1])==p+1
            steps+=1
        assert len(expand(A,2)[-1].a)==k+2
    print('binary calls',steps)

def margins():
    for n in range(2,9):
        A=via(4,2,n+1)
        D=diagonal(n-1)
        for j in range(2**(n-1)-1):
            assert monotonic()<deadline
            E=A[-1].a
            assert E[-1].a and len(E)==n+j
            assert equal(E[:n-1],D) is not False
            A=expand(A,2)
        assert len(A[-1].a)==n+2**(n-1)-1
    for h in range(1,13):
        E=expand(diagonal(2),h)
        while E[-1].rows and len(E)<2**h:
            assert monotonic()<deadline
            E=expand(E,1)
        assert len(E)>=2**h
    print('initial margins n=2..8, chain h=1..12')

def nesting():
    # A standard outer boundary can have a controller with p>1.
    # Compare with the analogous local step and the one-level formula.
    from phi_index import boundaries,enclosing
    for k in range(2,11):
        F=via(*trace(k))[2:]
        F=tuple(replace(x,rows=tuple(t-2 for t in x.rows) if i else (),
                        wires=tuple((t-2,s,f) for t,s,f in x.wires)) for i,x in enumerate(F))
        W=enclosing(F,boundaries(F),2,1)
        for j in range(1,6):
            assert monotonic()<deadline
            T=expand(W,j)[-1].a
            assert counts(T)==counts(expand(F,j))
            assert len(T[-1].a)==1+(j-1)*k
    print('nested tests',45)

if __name__=='__main__':
    family()
    dummy()
    margins()
    nesting()

"""Reproduce the actual SRD paths and the finite graph simulation in SRD.md.
Use Python 3.10+. Optionally give a path to the original srpd.py as argv[1].
"""
from itertools import combinations
from random import Random
import sys

def original(g,n):
    if not n or not g or not g[-1]:
        return g[:-1]
    w=[[]]+g[:]
    for _ in range(n):
        q=w[-1]
        c=q[-1]
        d=len(w)-1-c
        nxt=[]
        for a in w[c+1:]:
            b=[p+d*(p>=c) for p in a]
            nxt.append(b[:c]+b[c:c+1]*d+b[c:])
        w[-1:]=[q[:-1]+w[c][len(q)-1:]]+nxt
    return w[1:-1]

def display(g):
    t=[[0]]
    for a in g:
        m=[0]*(len(a)+1)
        for j in reversed(range(len(a))):
            z=t[a[j]]
            m[j]=m[j+1]+1+(z[j] if j<len(z) else 0)
        t.append(m)
    return [1+u[0] for u in t[1:]]

native=None
if len(sys.argv)>1:
    from importlib.util import module_from_spec, spec_from_file_location
    spec=spec_from_file_location("external_srpd",sys.argv[1])
    native=module_from_spec(spec)
    spec.loader.exec_module(native)

steps=0
def fs(g,n):
    global steps
    steps+=1
    z=original(g,n)
    if native is not None:
        assert z==native.expand(g,n)
    return z

def trim(g,N):
    while len(g)>N:
        g=fs(g,0)
    assert len(g)==N
    return g

def pop(g):
    return trim(fs(g,1),len(g))

def expose(g,h,p):
    while len(g[-1])>h or g[-1][-1]!=p:
        assert len(g[-1])>=h and g[-1][h-1]>=p
        g=pop(g)
    return g

def cap(g,a,b):
    n=0
    for j in range(len(g[b-1])):
        x=b
        while x>a and len(g[x-1])>j:
            x=g[x-1][j]
        if x!=a:break
        n+=1
    return n

def validate(g,F,E,z):
    assert sorted(set(F))==F and F[-1]<z<=len(g)
    assert all(cap(g,a,b)>=1 for a,b in combinations(F,2))
    assert all(cap(g,F[a],F[b])>=F[x]+1 for x,a,b in E)
    assert cap(g,F[-1],z)>0

def reflect(g,F,E,z,edge):
    r,c,t=edge
    a,H=F[c],F[r]+1
    X=len(g)
    assert X>z
    g=pop(expose(g,1,F[t]))
    g=expose(g,H,a)
    d=X-a
    g=trim(fs(g,1),d+X-1)
    m=t-c
    def old(i):return i+m*(i>=c)
    D={(old(p),old(i),old(j)) for p,i,j in E}
    D.update((p,i,j) for p,i,j in E if j<t)
    D.update((p,i,old(c)) for p,i,j in E if j==t and p<r)
    D={(x,i,j) for p,i,j in D for x in range(p+1)}
    F=F[:t]+[u+d for u in F[c:]]
    validate(g,F,D,z+d)
    return g,F,D,z+d

def witness(h,N):
    g=fs([[0]],h)
    if h==5:g=fs(g,2)
    for _ in range(N):
        g=pop(g)
    assert g[-1]==[5,2]
    assert display(g)==[1,2,4,8,10+h,12+h]
    if native is not None: assert display(g)==native.counts(g)
    F=list(range(1,6))
    E={(p,i,j) for p,i,j in combinations(range(5),3) if cap(g,F[i],F[j])>F[p]}
    assert {(0,1,3),(1,2,3),(0,1,4),(1,3,4)}<=E
    if h==6:assert E==set(combinations(range(5),3))
    validate(g,F,E,len(g))
    print('S',h,' → ',display(g),g)
    return g,F,E

def test():
    rng=Random(21)
    tests=0
    for g0,F0,E0 in (witness(5,9),witness(6,14)):
        for trial in range(48):
            l=1+trial%3
            k=trial%2
            z=len(g0)
            x0=z-g0[-1][-1]
            g=trim(fs(g0,1+l+k),z+(l+k)*x0)
            F,E=F0,E0
            validate(g,F,E,z)
            for i in range(l):
                q=rng.choice(sorted(E))
                x=len(g)
                g,F,E,z=reflect(g,F,E,z,q)
                if i+1<l:
                    # The remaining seam addresses still have the prepared spacing.
                    g=trim(g,z+(l+k-i-1)*x0)
                tests+=1
            g=trim(g,z)
            g=pop(expose(g,1,F[-1]))
            assert len(g[-1])>=2
            validate(g,F[:-1],{e for e in E if e[-1]<len(F)-1},z)
    for n in range(1,35):
        g=fs(fs([[0]],5),n)
        assert len(g)==4+n
        for j in range(4,len(g)):
            assert cap(g,2,j)>=2 and cap(g,j-1,j)>=3
    print('Requests',tests,'FS calls',steps,'external check',native is not None)

if __name__=='__main__':
    test()

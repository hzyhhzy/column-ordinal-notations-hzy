"""Run with python -B -S check_zwr_comparison.py [directory containing zwr.py]."""
import sys, random
from pathlib import Path
from time import monotonic
from collections import Counter
sys.path.insert(0, str(Path(sys.argv[1]) if len(sys.argv)>1 else (Path(__file__).resolve().parents[1]/'03-compact'/'ZW-h'/'regular')))
from zwr import fs

def via(*steps):
    x=None
    for n in steps: x=fs(x,n)
    return x

def check_jump(n,k):
    A=via(4,n,k,1,1)
    for _ in range(k-1): A=fs(A,0)
    assert A[-1][0]==3 and len(A)==4*n+3*k-4
    B=fs(fs(A,1),1)
    assert len(B)-len(A)+1==(3*n+2*k-6 if n<k else n-1)

def originals(w):
    return [j for j,(_,_,f) in enumerate(w) if j==len(f)]
def live(row):
    _,i,f=row
    return i>=0 and f[i]==i
def back(X,j):
    assert X[0]==2
    return fs([X],1)[j+1]

rng=random.Random(1489)
stats=Counter()
def walk():
    # A source occurrence has an immutable frozen table. Keep both objects
    # alive for as long as the injection into the large table is needed.
    x=(5,[])
    y=via(6,2)[-1]
    ids={}
    m=[]
    for _ in range(35):
        h,W=x
        t,U=y
        assert t==h and len(m)==len(W) and m==sorted(set(m))
        assert U[0][0]==(5,[]) and U[0][1]==-1
        ow,ou=originals(W),originals(U)
        assert not ow or m[ow[-1]]==ou[-1]
        M=set(m)
        for j,(S,i,f) in enumerate(W):
            T,l,g=U[m[j]]
            u,v,p=ids[id(S[1])]
            assert u is S[1] and v is T[1] and S[0]==T[0]
            assert (j in ow)==(m[j] in ou)
            assert i<0 or l==p[i]
            assert all(g[p[a]]==m[b] for a,b in enumerate(f))
            assert all(g[a] not in M for a in set(range(len(g)))-set(p))
        stats['states']+=1
        if len(U)>25: break
        if h>2:
            def phi(j):
                if j==0: return 0 if ow else len(ou)
                if j<=len(ow):return ou.index(m[ow[j-1]])+1
                return j+len(ou)-len(ow)
            n=rng.randrange(7)
            xs=fs([x],n+1)
            ys=fs([y],phi(n)+1)
            for j in range(n):
                ids[id(xs[j][1])]=(xs[j][1],ys[phi(j)][1],m[:])
                m=m+[len(U)+phi(j)]
            x,y=xs[n],ys[phi(n)]
            stats['grow']+=1
        elif not W: break
        else:
            j=rng.randrange(len(W))
            S,i,f=W[j]
            T,l,g=U[m[j]]
            p=ids[id(S[1])][2]
            x,y=back(x,j),back(y,m[j])
            if live(W[j]):
                assert live(U[m[j]])
                stats['active']+=1
                m=p+[len(T[1])+z for z in m]
            else:
                if live(U[m[j]]):
                    assert i==-1
                    while y[0]>2: y=fs([y],1)[0]
                    y=back(y,len(T[1])+m[j])
                    assert y[1] is T[1]
                    stats['twice']+=1
                m=p[:]
                stats['inactive']+=1

if __name__=="__main__":
    stop=monotonic()+50
    for k in list(range(4,16))+[24,40]:
        for n in (range(3,k+4) if k<20 else [k-1,k,k+1]):
            assert monotonic()<stop
            check_jump(n,k)
            stats['jump']+=1
    for _ in range(300):
        assert monotonic()<stop
        walk()
    assert stats['active'] and stats['twice']
    print(dict(stats))

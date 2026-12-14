"""Run with python -B -S check_zwr_comparison.py [directory containing zwr.py]."""
import sys
from pathlib import Path
from time import monotonic
from itertools import groupby
sys.path.insert(0, str(Path(sys.argv[1]) if len(sys.argv)>1 else (Path(__file__).resolve().parent/'ZW-h'/'regular')))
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

def runs(X):
    return " ".join(str(k)+"^"+str(len(list(g))) for k,g in groupby(x for x,_ in X))

def inspect(n,k):
    x=via(4,n,k)
    (_,V),i,f=x[-1][1][-1]
    assert i==(k-3 if n>=k-1 else n+k-4)
    y=fs(x,1)
    W=y[-1][1]
    assert len(W)==2*n+2*k-5
    (_,U),j,g=W[len(V)+n-2]
    assert j==n-3 and len(U)==n-2
    assert g[j]==(j if n<k else len(V)+j)
    z=fs(y,1)[:1-k]
    assert z[-1][0]==3 and len(z)==4*n+3*k-4
    assert len(z[-1][1])==len(U)+(len(W) if n<k else 0)
    q=fs(z,1)
    out=fs(q,1)
    block=out[len(q)-1:]
    assert [h for h,w in block]==[1]+[3]*(n-2)+([3]*(n-1)+[2]*(k-2)+[3]*(n-1)+[2]*(k-1) if n<k else [])
    return n,k,i,j,g[j],runs(block),len(block),len(out)

def test_anchors():
    for h in range(5,11):
        x=via(h+1,2)[-1]
        assert x==(h,[((h,[]),-1,range(0))])
        for j in range(2,h):
            a=via(h+1,2,*([1]*(h-j)))
            assert a[-1]==(j,x[1])
        for s in range(2,16):
            b=fs([x],s+2)[-1][1]
            for k in range(2,s+1):
                (g,v),cut,f=b[k+1]
                assert g==h-1 and cut==k and f[cut]==cut and len(v)==k+1
                assert v[0][0]==(h,[]) and v[0][1]==-1
    print("checked initial reserved positions for heights 5..10")

if __name__=="__main__":
    stop=monotonic()+50
    cases=0
    print("n k pivot cut image block width total")
    for k in list(range(4,16))+[24,40]:
        for n in (range(3,k+4) if k<20 else [k-1,k,k+1]):
            assert monotonic()<stop
            check_jump(n,k)
            row=inspect(n,k)
            if k==9: print(*row)
            cases+=1
    print("jump cases",cases)
    test_anchors()

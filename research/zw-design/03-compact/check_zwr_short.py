"""Single-threaded ZW-r cutoff checks. Optional argument is the ZW-r directory."""
import sys, random, time
from pathlib import Path
sys.path.insert(0,str(Path(sys.argv[1]) if len(sys.argv)>1 else (Path(__file__).resolve().parent/'ZW-h'/'regular')))
from zwr import fs
from probe import probe

end=time.monotonic()+45

def exhaust(cap):
    A=fs(None,cap)
    words=active=latest=0
    while A:
        if not words%2048: assert time.monotonic()<end
        h,W=A[-1]
        w=len(A)
        words+=1
        if W and h>=3:
            r=sum(j==len(f) for j,(_,_,f) in enumerate(W))
            assert 1<=r<=len(W)<=w-h-1
            B=fs(A,r+4)
            assert B[-3][1][-1][1]<len(W)
            assert B[-2][1][-1][1]==len(W)+r
            assert B[-1][1][-1][1]==len(W)+r+1
            active+=1
            latest=max(latest,r+3)
        A=fs(A,cap-w+1)[:cap]
    print(dict(cap=cap,words=words,active=active,latest=latest))
    assert latest==cap-1

def trace(init,n,path):
    A=probe(*init,n)
    out=[]
    for val in path:
        h,W=A.at(-1)
        bit=-1
        if h==2 and W.size and val:
            bit=int(W.lookup(W.size-1)[2] is not None)
        A.step(val)
        out.append((h,bit,A.width))
    return out

def mixed(count):
    rng=random.Random(714)
    tested=returns=0
    while tested<count:
        assert time.monotonic()<end
        init=[rng.randint(3,8)]
        init+=[rng.randint(0,5) for _ in range(rng.randint(0,7))]
        A=probe(*init)
        if not A.width or A.width>90:continue
        h,W=A.at(-1)
        if h<2:continue
        r=0;pos=0
        for g,l,p in W.parts:
            if pos==g.base.size:r+=l
            pos+=l
        path=[rng.choice([0,0,1,1,1,2,3,4,6]) for _ in range(rng.randint(1,11))]
        b=1+len(path)
        n0=b+max(1+r,max(path)) if h>2 else b
        u=trace(init,n0,path)
        v=trace(init,n0+1,path)
        for delta in (2,7,10**24):
            y=trace(init,n0+delta,path)
            for i,(U,V,Y) in enumerate(zip(u,v,y)):
                assert U[:2]==V[:2]==Y[:2],(init,path,n0,i)
                assert Y[2]==U[2]+delta*(V[2]-U[2]),(init,path,n0,i)
        returns+=sum(a[1]>=0 for a in u)
        tested+=1
    print(dict(paths=tested,returns=returns))
if __name__=='__main__':
    exhaust(13)
    exhaust(15)
    mixed(5000)

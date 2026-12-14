"""Check the explicitly described noncommuting families and their repeated use."""
import time
from mcs import fs, seed


def letter(u,v,r,d):
    return (0,tuple((u+i,v+i) for i in range(d))+((v,v+r*d),))


def setup(d):
    u,v=d,2*d
    a=fs(seed(d),2)
    if d==2:
        for n in (1,1,1,1,0):
            a=fs(a,n)
    else:
        # Macro: lower the last letter to grade 1 and exhaust later letters.
        assert a[-1][-1] == (d,tuple((u+i,v+i) for i in range(d)))
        a=a[:-1]+(a[-1][:-1]+((1,a[-1][-1][1]),),)
        a=fs(fs(a,1),1)[:v+2*d+1]
        # Macro: retain the first two letters.
        a=a[:-1]+(a[-1][:2],)
    assert a[v+d] == ((u,((v,v+d),)),)*2 + (letter(u,v,1,d),)
    assert a[-1] == ((u,((v+d,v+2*d),)),)*2
    return a


def family(a,u,v,k,d):
    for r in range(k):
        base=v+r*d
        for i in range(1,d):
            assert a[base+i][0]==(base+1,((base,base+i),))
        assert a[base+d][-1]==letter(u,v,r+1,d)
    if k>1:
        f=dict(a[v+d][-1][1])
        g=dict(a[v+k*d][-1][1])
        assert f[g[u]]!=g[f[u]]


def test():
    end=time.monotonic()+8
    cnt=0
    for d in range(2,10):
        for n in range(1,9):
            a=fs(setup(d),n)
            u,v,k=d,2*d,n+1
            a=a[:v+k*d+1]
            while k:
                assert time.monotonic()<end and len(a)<1500
                family(a,u,v,k,d)
                width=k*d
                out=fs(a,2)
                for b in (1,2):
                    start=v+b*width
                    family(out,start-width,start,k-1,d)
                    if k==1:
                        for i in range(1,d):
                            assert out[start+i][0] == (start+1,((start,start+i),))
                    cnt+=1
                u,v,k=v+width,v+2*width,k-1
                a=out[:v+k*d+1]
    print("Family copy checks:",cnt)


if __name__=="__main__":
    test()

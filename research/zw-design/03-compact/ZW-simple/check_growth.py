"""Bounded checks of the exact return count (7) and moving-index widths."""
from random import Random
from time import perf_counter
from zw import fs

rng = Random(27492)
start = perf_counter()


def cap():
    if perf_counter()-start > 70: raise TimeoutError("70 s cap")


def phi(x):
    return max(0,x-1)+max(0,x-2)


def duration(X, m):
    h, W = X
    assert len(m)==h-2 and min(m)>0
    b = m[-1]-1
    total = b + sum(len(f)==j and q in (-1,-2) for j,(_,q,f) in enumerate(W[:b]))
    L = len(W)
    for k in m[:-1]:
        total += min(2,L,k-1,max(0,b-L))
        L += k-1
    return total+max(0,phi(b)-phi(L))


def check_phase(X, m):
    expected = duration(X,m)
    assert m[-1]-1 <= expected <= 3*(m[-1]-1)
    a = [X]
    for index in m:
        a = fs(a,index)
    first = a[-m[-1]]
    matches = []
    for _ in range(expected):
        cap()
        assert a[-1][0]==2 and len(a[-1][1]) > len(first[1])
        assert len(a[-1][1]) <= 100 and len(a) < 2400
        a = fs(a,rng.randrange(1,4))
        matches.append(len(a[-1][1]))
    assert a[-1][0] == 2 and len(a[-1][1])==len(first[1])
    assert all(x is y for x,y in zip(a[-1][1],first[1]))
    return len(matches)


def variable_width(a,offsets):
    b=len(offsets)
    N=4*len(a)+4*max(map(abs,offsets))+b+6
    out, decisions = [], []
    for n in range(N,N+4):
        x, path = a,[]
        for d in offsets:
            cap()
            h,W = x[-1] if x else (0,[])
            if len(W)>65 or len(x)>50000: return 0
            if h==2 and W:
                (g,V),r,f=W[-1]
                i=-r-1
                active = r<0 and i==f[i]==len(V[i][2]) and -g<=V[i][1]<0
                path.append((h,g,max(0,r),active))
            else:
                path.append((h,))
            x=fs(x,n+d)
        out.append(len(x))
        decisions.append(path)
    assert all(v==decisions[0] for v in decisions)
    assert out[3]-3*out[2]+3*out[1]-out[0]==0
    return 1


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O.")
    phases = total = count = 0
    for _ in range(720):
        cap()
        a = fs(None,rng.randrange(3,10))
        for j in range(rng.randrange(6)):
            if a[-1][0] < 2 or len(a[-1][1])>12: break
            a=fs(a,rng.randrange(1,5) if a[-1][0]>2 else 1)
        h,W=a[-1]
        if h<3 or len(W)>14: continue
        m=[rng.randrange(1,7) for _ in range(h-2)]
        if len(W)+sum(j-1 for j in m)>32: continue
        total += check_phase(a[-1],m)
        phases += 1
        for C in [0,1,4,10]:
            N = len(W)+3*C+4
            shifts = [rng.randint(-C,C) for _ in m]
            for n in [N,N+11]:
                q = [n+d for d in shifts]
                assert duration(a[-1],[j+1 for j in q])-duration(a[-1],q)==(3 if h==3 else 1)
    for _ in range(90):
        seed = fs(None,rng.randrange(1,6))
        for i in range(rng.randrange(4)):
            if not seed: break
            seed = fs(seed,rng.randrange(1,4))
        shifts = [rng.randrange(-2,3) for _ in range(rng.randrange(1,5))]
        count += variable_width(seed,shifts)
    print("phases =",phases,"actual return steps =",total,"moving indices =",count)
    print("Verified in %.2fs" % (perf_counter()-start))

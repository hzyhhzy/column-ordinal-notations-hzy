"""Variable-width simulation of MCS by MCS. No changes to either kernel.
All bounds below are experiment budgets only. Column numbers start at zero.
"""
import time
from random import Random
import mcs


def opened(letter):
    h, f = letter
    return h == f[0][0]+1


def types(a):
    """0 at the start of a block, t at the t-th open column."""
    t = []
    for j,word in enumerate(a):
        o = bool(word and opened(word[0]))
        t.append(t[-1]+1 if o else 0)
        if o:
            base=j-t[j]
            assert word[0] == (base+1, ((base,j),))
        for h,f in word[int(o):]:
            assert h<=f[0][0] and f[-1][1]==j
            pairs=dict(f)
            for u,v in f:
                assert t[u]==t[v]
                for k in range(t[u]+1):
                    assert pairs[u-k]==v-k
    return t


def starts(a,r):
    pos=[0]
    for t in types(a):
        pos.append(pos[-1]+(1 if t else r+1))
    return pos


def encode(letter, pos):
    h, f=letter
    chart=[]
    for u,v in f[:-1]:
        assert pos[u+1]-pos[u]==pos[v+1]-pos[v]
        chart.extend((pos[u]+s,pos[v]+s) for s in range(pos[u+1]-pos[u]))
    u,v=f[-1]
    chart.append((pos[u],pos[v]))
    grade=pos[f[0][0]]+1 if opened(letter) else pos[h]
    return grade,tuple(chart)


def verify(a,x,r):
    pos=starts(a,r)
    assert len(x)==pos[-1]
    for j,w in enumerate(a):
        u=pos[j]
        assert x[u]==tuple(encode(t,pos) for t in w)
        for v in range(u+1,pos[j+1]):
            assert x[v][0]==(u+1,((u,v),))
    return pos


def prepare(a,x,r):
    pos=verify(a,x,r)
    start=pos[-2]
    if not a[-1]:
        return x[:start+1]
    h, f=a[-1][-1]
    k, big=x[start][-1]
    grade=pos[h-1]+1 if h else 0
    assert grade<=k
    return x[:start]+(x[start][:-1]+((grade,big),),)


def simulate(a,x,r,n):
    prepared=prepare(a,x,r)
    goal=mcs.fs(prepared,n)
    new=mcs.fs(a,n)
    verify(new,goal,r)
    return new,goal


def replay(x,prepared,budget=44):
    """Verify the preparation with actual basic steps if short enough."""
    width=len(prepared)
    while len(x)>width:
        x=mcs.fs(x,0)
    for k in range(budget+1):
        if x==prepared: return True
        if k==budget or sum(map(len,x))>350: break
        x=mcs.fs(x,1)
        while len(x)>width:
            x=mcs.fs(x,0)
    return False


def test():
    stats=dict(steps=0, multi=0, partial=0, opened=0, mixed=0,
               normalized=0,replays=0, successors=0)
    run=Random(372)
    end=time.monotonic()+14
    for it in range(280):
        m=1+(it%5)
        r=1+(it//5)%4
        a,x=mcs.seed(m),mcs.seed(m+r)
        for depth in range(39):
            if not a or len(a)>34 or len(x)>108 or sum(map(len,x))>440: break
            assert time.monotonic()<end
            pos=verify(a,x,r)
            if a[-1]:
                h,f=a[-1][-1]
                stats["multi"]+=len(f)>1
                stats["partial"]+=len(f)<f[-1][0]-f[0][0]+1
                stats["opened"]+=opened((h,f))
                stats["mixed"]+=any(pos[u+1]-pos[u]!=pos[f[0][0]+1]-pos[f[0][0]] for u,v in f)
            else:
                stats["successors"]+=1
                assert pos[-1]-pos[-2]==r+1
            prep=prepare(a,x,r)
            stats["normalized"]+=prep[-1]!=x[pos[-2]]
            if depth%11==0: stats["replays"]+=replay(x,prep)
            n=run.choice((1,1,1,1,2,2,3)) if not depth or run.random()>.17 else 0
            b,y=simulate(a,x,r,n)
            assert mcs.key(y)<mcs.key(x)
            stats["steps"]+=1
            a,x=b,y
    print(stats)
    assert min(stats.values())>0


if __name__=="__main__":
    test()

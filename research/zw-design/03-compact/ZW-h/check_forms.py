"""Check ZW-h without nested references (flat.py) and with signed histories."""
from collections import Counter
from random import Random
from time import perf_counter
from zwh import fs,key
from flat import fs as flat
from tape import fs as tape

rng=Random(137040)
start=perf_counter()
stats=Counter()

def projection(W):
    return [(t[0],tuple(m)) for t,k,m in W]


def test_windows(W):
    for j,(t,i,f) in enumerate(W):
        g,V=t
        assert len(f)==len(V)
        for (old,k,m),(new,r,p) in zip(V,W[j-len(V):j]):
            assert old is new and k==r
            assert tuple(f[x] for x in m)==tuple(p)
            stats['inside']+=1
        stats['windows']+=1


def unpack(q):
    # Use the original operations, also verifying that negative letters
    # always request active returns of the indicated row.
    W=[]
    h=None
    for c in q:
        if c>0:
            j=sum(len(m)==l and t[0]==c for l,(t,i,m) in enumerate(W))
            W=W+[((c,W),j-1,range(len(W)))]
            h=c
        else:
            t,i,m=W[~c]
            assert len(m)>i>=0 and m[i]==i==len(t[1][i][2])
            h,W=fs([(2,W)],1)[1 + (~c)]
            stats['replays']+=1
    return W


def look(a,table,serial,deep):
    assert len(a)==len(table)==len(serial)
    if not a: return
    i=rng.randrange(len(a))
    for p in {i,len(a)-1}:
        h,W=a[p]
        g,q=serial[p]
        assert h==g and len(q)<=len(W)<=p
        assert all(x!=0 and -len(W)<=x<=len(a) for x in q)
        assert (h,projection(W))==table[p]
        stats['columns']+=1
        stats['max_table']=max(stats['max_table'],len(W))
        stats['max_history']=max(stats['max_history'],len(q))
        if deep:
            test_windows(W)
            if len(W)<=28:
                assert projection(unpack(q))==table[p][1]


def paths():
    for _ in range(850):
        a=t=q=None
        for k in range(18):
            if perf_counter()-start>55: raise TimeoutError('bounded replay')
            if a is not None and (not a or len(a)>68): break
            if a is None: n=rng.randrange(2,11)
            elif a[-1][0]==1: n=rng.randrange(3)
            elif a[-1][0]>2: n=rng.randrange(1,7)
            else: n=rng.choice([0,1,1,1,2])
            a,t,q=fs(a,n),flat(t,n),tape(q,n)
            assert key(a)==key(t)==key(q)
            stats['steps']+=1
            look(a,t,q,k%4==0)
            if a and rng.randrange(3)==0:
                p=len(a)-rng.randrange(min(8,len(a)))
                a,t,q=a[:p],t[:p],q[:p]
                look(a,t,q,k%6==2)


def collision():
    def chain(a,*ns):
        for n in ns: a=fs(a,n)
        return a
    a=chain(None,5,2,3,4,1)
    x,y=[fs(a,1)[:len(a)+1+j] for j in (2,7)]
    def shape(a):
        return [(t[0],len(f),i) for t,i,f in a[-1][1]]
    assert shape(x)==shape(y) and len(shape(x))==13
    assert projection(x[-1][1])!=projection(y[-1][1])
    assert [len(shape(chain(v,1,1))) for v in (x,y)]==[5,18]
    assert [len(chain(v,1,1,1))-len(chain(v,1,1))+1 for v in (x,y)]==[6,19]
    print("Same origin heights, lengths and cuts; next block widths 6 and 19.")


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O.")
    collision()
    paths()
    print(dict(stats),"elapsed %.3f s"%(perf_counter()-start))

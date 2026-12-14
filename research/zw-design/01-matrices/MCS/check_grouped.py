"""Single-worker bounded audit, Python first and then the NER script.
Run: python -B check_grouped.py
"""
from time import monotonic
from random import Random
import json
import subprocess
from pathlib import Path
import mcs
import mcs_group as G
import mcs_pairs as pairs


def check(x):
    head=[]
    for j,w in enumerate(x):
        is_open=bool(w and w[0][0]==w[0][1][0][0]+1)
        a=head[-1] if is_open else j
        head.append(a)
        if is_open:
            assert w[0]==(a+1,((a,j),))
        for h,f in w[int(is_open):]:
            c=f[0][0]
            p,y=f[-1]
            assert 0<=h<=c<=p<j==y
            assert c==head[p] and j-a==p-c
            assert f==tuple((c+u,a+u) for u in range(j-a+1))
    return head


def witness():
    old=new=mcs.seed(2)
    for n in (2,1,2,0,1):
        old=mcs.fs(old,n)
        new=G.fs(new,n)
        check(new)
    assert old[9][-1]==(0,((2,6),(3,7),(6,8),(7,9)))
    assert old[8][-1]==(0,((4,6),(5,7),(6,8)))
    assert mcs.fs(old,1)[10]==((2,((8,10),)),)*2
    check(G.fs(new,1))
    print("Original loss and grouped route checked")
    # Column 2 of this example has a real arrow from 0. In the new body
    # the arrow is from 2, even though the last source of the control is 1.
    z=G.fs(G.fs(mcs.seed(2),1),1)
    assert z[-1]==((0,((2,4),)),)


def local(w,deadline):
    if not w: return 0
    v=1
    while w[-1]:
        assert monotonic()<deadline
        if v>=63: return None
        w=G.fs(w,1)[:len(w)]
        v+=1
    return v


def test():
    witness()
    end=monotonic()+15
    rng=Random(17)
    stats=dict(steps=0,active_multi=0,body_letters=0,other_group_body_positions=0)
    examples={}
    for trial in range(230):
        x=mcs.seed(trial%7+1)
        for depth in range(27):
            if not x or len(x)>42 or sum(len(f) for w in x for h,f in w)>550: break
            assert monotonic()<end
            head=check(x)
            t=len(x)-1
            if x[-1]:
                h,f=x[-1][-1]
                c,p=f[0][0],f[-1][0]
                stats['active_multi']+=len(f)>1
            elif depth>1 and not rng.randrange(4): break
            candidates=[G.fs(x,n) for n in range(4)]
            compressed=tuple(tuple((f[-1][0],h) for h,f in w) for w in x)
            assert pairs.tables(compressed)==x
            assert [pairs.tables(pairs.fs(compressed,n)) for n in range(4)]==candidates
            assert candidates[0]==x[:-1]
            for k,y in enumerate(candidates):
                check(y)
                assert mcs.key(y)<mcs.key(x)
                if k:
                    assert y[:len(candidates[k-1])]==candidates[k-1]
            if x[-1]:
                for b in range(1,4):
                    for i in range(p+1,t):
                        w=candidates[3][i+b*(t-p)]
                        assert len(w)==len(x[i])+b*int(h>0 and head[i]==c)
                        stats['body_letters']+=len(x[i])
                        stats['other_group_body_positions']+=bool(h and head[i]!=c)
                        for (k,f0),(l,g0) in zip(x[i],w):
                            def move(z): return z+b*(t-p) if z>=c else z
                            assert l==(move(k-1)+1 if k else 0)
                            assert tuple((move(u),move(v)) for u,v in f0)==g0
            if len(examples)<470 and len(x)<20 and x not in examples:
                examples[x]=[mcs.show(x),local(x,end),list(map(mcs.show,candidates))]
            stats['steps']+=1
            idx=rng.choice((1,1,2,2,3) if not depth else (0,1,1,1,2,3))
            x=candidates[idx]
    assert min(stats.values())>0
    print(stats)
    cmd=["node","--single-threaded","--v8-pool-size=1","--max-old-space-size=192",
         str(Path(__file__).with_name("check_grouped.cjs"))]
    payload=json.dumps([examples[x] for x in sorted(examples,key=mcs.key)])
    subprocess.run(cmd,input=payload,encoding="utf8",check=True,timeout=12)


if __name__=="__main__":
    test()

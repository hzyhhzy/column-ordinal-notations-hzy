"""Bounded cross-check. Only stdlib, no generated files. Run python -B check.py."""
import json
from pathlib import Path
from random import Random
from time import monotonic
import subprocess
import sys
import mcs_omega as M

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base.parent / "matched-columns-20261212"))
import mcs as old

end = monotonic() + 20
rng = Random(124565)
examples = {}
stats = dict(terms=0, edges=0, old=0, direct=0, multi=0, higher_multi=0, sparse=0, widened=0)


def check(a):
    assert monotonic() < end
    for j, w in enumerate(a):
        for h, f in w:
            assert h >= 0 and f and f[-1][1] == j
            assert all(0 <= u < v <= j for u, v in f)
            assert all(u < x and v < y for (u,v),(x,y) in zip(f, f[1:]))
            roots = dict(f)
            assert all(v >= f[-1][0] or v in roots for _,v in f)


def cost(a):
    res = []
    for j in range(len(a)):
        b = a[:j+1]
        for r in range(1, 90):
            if not b[-1]:
                res.append(str(r))
                break
            b = M.expand(b, 1)[:j+1]
        else:
            return None
    return ",".join(res) or "0"


def probe(a, legacy=False):
    check(a)
    stats["terms"] += 1
    if a and a[-1]:
        h,f = a[-1][-1]
        d = h > f[0][0]+1
        stats["direct"] += d
        stats["multi"] += len(f)>1
        stats["higher_multi"] += d and len(f)>1
        stats["sparse"] += len(f) < f[-1][0]-f[0][0]+1
    children = [M.expand(a, n) for n in range(4)]
    assert children[0]==a[:-1]
    for n,b in enumerate(children):
        check(b)
        assert not a or M.key(b)<M.key(a)
        if n:
            z=children[n-1]
            assert b[:len(z)]==z
            assert (b==z)==(not a or not a[-1])
        if legacy:
            assert b==old.fs(a,n)
            stats["old"]+=1
        stats["edges"]+=1
    if len(a)<23 and sum(len(f) for w in a for _,f in w)<65 and len(examples)<1160:
        if a not in examples:
            seq = cost(a) if len(examples)<720 else None
            examples[a] = (M.show(a),seq,[M.show(z) for z in children])
    return children


def family(t,m):
    return ((),)+tuple(((t,((0,i),)),) for i in range(1,m+1))


def verify_wide(a,x,r,t):
    offsets=[]
    pos=[0]
    for j,w in enumerate(a):
        flag = bool(w and w[0][0]-w[0][1][0][0]==t)
        offset = offsets[-1]+1 if flag else 0
        offsets.append(offset)
        if flag:
            u=j-offset
            assert w[0]==(u+t,((u,j),))
        for h,f in w[int(flag):]:
            assert h-f[0][0]<t
            pairs=dict(f)
            for u,v in f:
                assert offsets[u]==offsets[v]
                assert all(pairs[u-k]==v-k for k in range(offsets[u]+1))
        pos.append(pos[-1]+(1 if flag else r+1))
    assert len(x)==pos[-1]
    for j,w in enumerate(a):
        e=[]
        for h,f in w:
            c=f[0][0]
            z=pos[h] if h<=c else pos[c]+h-c
            g=[]
            for u,v in f[:-1]:
                g.extend((pos[u]+b,pos[v]+b) for b in range(pos[u+1]-pos[u]))
            g.append((pos[f[-1][0]],pos[j]))
            e.append((z,tuple(g)))
        assert tuple(e)==x[pos[j]]
        for l in range(pos[j]+1,pos[j+1]):
            assert x[l][0]==(pos[j]+t,((pos[j],l),))
    return pos


for n in range(2,19):
    a=M.seed(n)
    if n>2:
        assert M.expand(a,1)==M.seed(n-1)
    for i in range(9):
        if n>=4:
            assert M.expand(a,i)==family(n-3,i)
        if n==4:
            assert M.expand(a,i)==old.seed(i)
E=M.seed(3)
for n in (2,1,1):
    E=M.expand(E,n)
for n in range(15):
    assert M.expand(E,n)==((),((0,((0,1),)),))+tuple(((0,((i,i+1),)),)*i for i in range(1,n+1))
for n in range(2,11):
    a=M.seed(n)
    for i in (2,2,1,1):
        a=probe(a, n<4 or (n==4 and a!=M.seed(4)))[i]
for it in range(450):
    t=1+it%7
    m=rng.randint(1,5)
    r=rng.randint(1,3)
    a,x=family(t,m),family(t,m+r)
    for _ in range(21):
        if len(a)>42 or len(x)>94 or sum(len(f) for w in x for _,f in w)>530:
            break
        children=probe(a,t==1)
        if not a:break
        pos=verify_wide(a,x,r,t)
        n=rng.choice([0,0,1,1,2,3])
        if not n or not a[-1]:
            y=x[:pos[-2]]
        else:
            u=pos[-2]
            prep=x[:u+1]
            h,f=a[-1][-1]
            if 0<h<=f[0][0]:
                big=prep[-1][-1][1]
                prep=prep[:-1]+(prep[-1][:-1]+((pos[h-1]+1,big),),)
            y=M.expand(prep,n)
        a,x=children[n],y
        verify_wide(a,x,r,t)
        stats["widened"]+=1
print(stats, flush=True)
assert len(examples)>400 and stats["higher_multi"]>0
data=json.dumps([examples[a] for a in sorted(examples,key=M.key)],separators=(",",":"))
assert len(data)<12000000
subprocess.run(["node","--single-threaded","--v8-pool-size=1","--max-old-space-size=192",str(base/"check.cjs")],
               input=data.encode(),timeout=25,check=True)

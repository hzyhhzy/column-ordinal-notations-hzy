"""Small independent checks of the cuts, gaps, and countdown polynomials."""
from collections import Counter
import json
import random
import subprocess
import time

from mcs_omega import expand, key, seed
from scale import block_counts, gap_path, height, offsets, order, row, seam_cost, walk

deadline = time.monotonic() + 19
rng = random.Random(147957)
stats = Counter()


def guard():
    if time.monotonic() > deadline:
        raise RuntimeError("verification time cap")


def cuts(a):
    guard()
    shape = key(a)
    h = order(a)
    assert shape < key(seed(h+3))
    if h:
        w = max(offsets(a,h))
        assert key(row(h,w)) <= shape < key(row(h,w+1))
    stats["cuts"] += 1


def gaps(t,m,n):
    guard()
    v = gap_path(t,m,n)
    assert len(v)==t+3*m-2
    a = walk(row(t,m),v)
    x = m+(t-1)*(m-1)+2*m-1+(m-1)**2
    j = x+(n-1)*m
    assert len(a)==j+2
    assert max(offsets(a,t))==m-1
    h,f=a[-1][-1]
    assert h==0
    assert f == (tuple((z,z+2*m) for z in range((n-1)*m,n*m))
                 +tuple((z,z+m) for z in range((n+1)*m,j+2-m)))
    old = 0,tuple((z,z+m) for z in range(n*m,j-m+1))
    assert a[j].count(old)>=n-1
    assert len(expand(a,1)[-1])<=len(a[j])-(n-1)
    cuts(a)
    stats["gap"] += 1


def delayed(p):
    guard()
    a=expand(seed(3),p+1)
    a=a[:-1]+(a[-1][:1],)
    out=expand(a,p+2)
    for b in range(1,p+3):
        left=(p-1,((p+b-1,p+b),))
        right=(p-1,((p-1,p+b),))
        assert out[p+b]==(left,)*b+(right,)*max(p-b,0)
        stats["delay"]+=1


def block_family(t,m,n):
    counts=[1]+[t+2]*(m-1)
    for b in range(1,n+1):
        seam,body=block_counts(t,m,b)
        counts.append(seam)
        counts.extend([body]*(m-1))
        if t==1:
            u=seam-1
            v=seam_cost(m,b+1)
            assert (m+1)*u < v <= ((b-1)*m+2)*u+(b+1)*(b*m+1)
    return counts


def by_hand(t,m,n):
    counts=block_family(t,m,n)
    a=expand(row(t,m),n)
    assert len(a)==len(counts)
    for j,c in enumerate(counts):
        guard()
        if c>420:
            continue
        z=a[:j+1]
        for _ in range(c-1):
            assert z[-1]
            z=expand(z,1)[:j+1]
        assert not z[-1]
        stats["literal_ticks"]+=c
        stats["literal_columns"]+=1


def from_ner():
    cases=[]
    for t in (1,2,3,6,12,90):
        for m in (1,2,3,5,8):
            n=(120 if m==1 else 32) if t==1 else 8
            seq=block_family(t,m,n)
            cases.append([t,m,n,",".join(map(str,seq))])
    js="""
    const M=require('./MCS-omega.ne-rewritten.js');
    const C=M.display_equiv['计数序列'];
    for(const [t,m,n,seq] of JSON.parse(require('fs').readFileSync(0,'utf8'))){
      const a=[t+3,m,n].reduce((x,b)=>M.FS(x,b),null);
      require('node:assert/strict').equal(C.plain(a),seq);
      if (t===1) require('node:assert/strict').equal(M.compare(C.from_display(seq),a),0);
    }
    """
    subprocess.run(["node","--single-threaded","--v8-pool-size=1","--max-old-space-size=192",
                    "-e",js],input=json.dumps(cases).encode(),timeout=5,check=True)
    stats["NER_columns"]=sum(seq.count(",")+1 for _,_,_,seq in cases)


for _ in range(170):
    a=seed(rng.randrange(1,10))
    for depth in range(16):
        if not a or len(a)>80 or sum(len(f) for w in a for _,f in w)>550:
            break
        cuts(a)
        a=expand(a,rng.choice([0,1,1,1,2,3]))
for t in range(1,7):
    for m in range(2,10):
        for n in (2,3,5):
            gaps(t,m,n)
for p in (2,3,7,21,100,500):
    delayed(p)
for t in range(1,5):
    for m in range(1,5):
        by_hand(t,m,5)
from_ner()
guard()
print(dict(stats))

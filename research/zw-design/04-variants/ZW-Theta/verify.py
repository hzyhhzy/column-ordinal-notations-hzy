"""Exhaustive count and graph tests, example identities, optional JS comparison."""
import sys,os,json,subprocess,hashlib
from pathlib import Path
from collections import Counter
from support import fs,walk,words,counts,read,case,view,records,digit,raw_digit,one,omega
from parents import parents
from zw_theta import T

ROOT=Path(__file__).resolve().parent
EE=(1,5,6,7,8,9,10,11,10,12,13,14,15,16,17,18,19,20,21,22,23,24,26,27,28,29,30,31,32,31,33,34,35,37,39)
MIX=(1,3,5,7,9,10,12,13,15,17)
DEEP=(1,3,5,7,9,11,12,14,15,17,18,20,21,23)
PACKET=(1,3,5,7,9,10,12,13,15,16,18,19,21,23,24,25,27)
def probe(steps,d=1,r=1):
    X=walk([d+1,r,3])
    for i in steps:
        X=fs(X,max(1,i-1))[:len(X)+i]
    return X

def trim(X,k):
    m=len(X)
    while len(X[-1][1][2])>k:
        X=fs(X,1)[:m]
    return X

def examples():
    assert len([l for l in (ROOT/'zw_theta.py').read_text(encoding='utf-8').splitlines() if l.strip()])==60
    assert view(walk([3,1]))=='1,6'
    assert case(read(MIX)[-1])=='rise'
    assert case(read(DEEP)[-1])=='rise'
    assert case(read(PACKET)[-1])=='packet'
    for d in (1,2,3,4,8,15):
        for r in (1,2,3,4,7):
            Y=walk([d+1,r])
            assert counts(Y)==(1,)+tuple(2*d+2+3*j for j in range(r))
            assert Y[-1][1]==T(d,r,omega)
            for n in range(1,8):
                a,b,B,K=fs(Y,n)[-1][1]
                assert (a,b)==(d,r) and not B
                T0=((),)+tuple(((one*j,[],()),) for j in range(2,n+2))
                assert K==tuple(T0[:i] for i in range(1,n+2))
    for n in range(1,14):
        assert counts(fs(read((1,3,2)),n))==(1,3)*(n+1)
        assert counts(fs(read((1,3,4,4)),n))==(1,3,4)+(3,5)*n
        assert counts(fs(read((1,3,5)),n))==(1,3,4)+tuple(6+2*j for j in range(n))
        assert counts(fs(read((1,5,6,8)),n))==(1,5,6,7)+tuple(range(9,9+n))
        assert counts(fs(read((1,6,8)),n))==(1,6)+tuple(range(7,8+n))
    # Locate the lambda interval without assuming a precomputed table of counts.
    X=read((1,5,6,8))
    for _ in range(4): X=trim(fs(X,1),1)
    assert counts(X)==(1,5,6,7,8,9,10,12) and X[-1][1][2]==one
    X=fs(X,1)
    assert X[-1][1][3][0][0][0][0]==omega+((0,T(2,1)),)+one
    X=fs(X,1)
    for _ in range(8): X=fs(X,1)[:len(X)+1]
    assert counts(X)==EE[:18]+(22,) and X[-1][1][3][-1]==()
    X=fs(X,1)
    for _ in range(2): X=trim(fs(X,1),1)
    assert counts(X)==EE[:21]+(25,) and X[-1][1][2]==one
    Y=fs(X,1)
    assert counts(Y[:-2])==EE[:23]
    assert not Y[-3][1][3] and Y[-3][1][2][-1]==one[0]
    X=Y[:-1]
    for _ in range(2): X=fs(X,1)[:len(X)+2]
    assert X[-1][1][3]==((),)
    X=fs(fs(X,1),1)
    for _ in range(2):X=trim(fs(X,1),2)
    X=fs(X,1)
    assert counts(X)==EE[:-2]+(38,)
    X=trim(fs(X,1),3)
    assert counts(X)==EE and records(X)==records(read(EE))
    arg=X[-1][1][2]
    assert arg[1:]==read((1,3)) and arg[0][0]==0 and not X[-1][1][3]
    for n in range(1,17):
        Z=fs(X,n)
        assert Z[-1][1][2]==arg[:1]+fs(arg[1:],n)
        assert len(Z)==len(X)+n
        assert counts(Z)==EE[:-1]+tuple(range(38,40+2*n,2))
    assert counts(fs(fs(X,3),1)[-1][1][2])==(3,1,2,3,3)
    assert [(n,counts(w)) for n,w in parents(fs(X,2))]==[(2,EE)]
    edges=[counts(walk([2,1,3,1,1]+[1,0]*4+[k,1,0])) for k in (1,4,10)]
    edges.extend([counts(walk([2,1,3,1,1,1,1])),counts(walk([2,1,3,1,1,1,0,2,1,1,0]))])
    for path in [(2,2,2),(3,2,2,2)]:
        x=probe(path)
        edges.append(counts(x))
        last=x[-1][1][-1][-1][-1]
        assert any(s==0 for A,V,W in last for a,p,l,s,f in W)
    assert any(not s and any(w>0 and V[j]>0 for w,j in zip(p,f))
               for A,V,W in last for a,p,l,s,f in W)
    return edges+[EE,EE[:23],counts(fs(X,2)),counts(fs(fs(X,3),1)),MIX,DEEP,PACKET,
            (1,4,6,8,10,12,13,15,16,18,19,21),(1,5,7,9,11,12,14,15,17,18,20),(1,3,5,7,8,10,11,12,14,15,16,18)]

def census(width,d):
    n=0
    c=Counter()
    seen=set()
    h=hashlib.sha256()
    def record(X,extra=False):
        nonlocal n
        C=counts(X)
        if not extra:
            assert C not in seen
            seen.add(C)
            n+=1
        assert tuple(raw_digit(*x) for x in X)==C,C
        Y=read(C)
        assert records(Y)==records(X) and counts(Y)==C,C
        mode=case(X[-1])
        if not extra:c[mode]+=1
        lines=[counts(fs(X,k)) for k in (0,1,2,5)]
        a,b,z,y=lines
        assert a==C[:-1] and y<C
        if mode=='one':
            assert a==b==z==y
        else:
            assert a<b<z<y and b==y[:len(b)] and z==y[:len(z)]
            assert b[len(C)-1]+1==C[-1] and len(y)==len(b)+4*(len(z)-len(b))
        if extra:
            assert records(read(y))==records(fs(X,5))
            assert mode=='one' or (5,C) in [(k,counts(u)) for k,u in parents(fs(X,5))]
        lineage=[(counts(u),k) for k,u in parents(X)]
        assert len(lineage)<=1,C
        data=(C,mode,lines,records(Y),lineage)
        h.update((json.dumps(data,separators=(',',':'))+'\n').encode())
    for X in words(width,d):record(X)
    additional=examples()
    for C in additional: record(read(C),True)
    print('seeds through',d,'width',width,'nonempty',n,dict(c))
    return h.hexdigest(),additional

if __name__=='__main__':
    args=[int(x) for x in sys.argv[1:] if x.isdecimal()]
    width,d=(args+[3])[:2] if args else (6,3)
    sha,extra=census(width,d)
    print('python',sha,flush=True)
    if '--js' in sys.argv:
        env=dict(os.environ,UV_THREADPOOL_SIZE='1')
        out=subprocess.check_output(['node','--single-threaded','--v8-pool-size=1',
             '--max-old-space-size=280','check_ner.cjs',str(width),str(d)],
             input=json.dumps(extra),encoding='utf-8',cwd=ROOT,env=env)
        print(out.strip())
        assert out.strip().split()[-1]==sha,'cross-language mismatch'

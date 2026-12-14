"""Exhaustive count and graph tests, example identities, optional JS comparison."""
import sys,os,json,subprocess,hashlib
from pathlib import Path
from collections import Counter
from support import fs,walk,words,counts,read,case,view,records,digit,raw_digit,one,omega
from parents import parents
from zpsi import T

ROOT=Path(__file__).resolve().parent
EE=(1,5,6,7,6,8,9,10,11,12,15,17,17,18,20,20,21,20,22,23,24,25,26,28,29,31)
E1=EE[:11]
DEEP=(1,3,6,8,9,11,14)

def lambda_pair():
    # D(1), then the two index moves to phi_(lambda+1).
    def trim(X,k,which):
        m=len(X)
        while len(X[-1][1][which])>k:X=fs(X,1)[:m]
        return X
    x=read((1,5,6,8))
    assert x[-1][1][2]==one
    x=fs(fs(x,1),1)
    for _ in range(3):x=trim(fs(x,1),2,3)
    a=x[-1][1][3]
    assert a[1:]==one and a[0][1][-1][0]==omega+((2,T(2,1)),)
    x=trim(fs(x,1),1,2)
    x=fs(x,1)
    l=x[:-1]
    assert counts(l)==E1 and l[-1][1][2]==one+((1,(1,1,(),a[:1])),)+one
    x=fs(x,1)[:len(x)+1]
    x=fs(x,1)
    x=fs(x,1)[:len(x)+1]
    assert x[-1][1][3]==one
    x=fs(fs(x,1),1)
    for _ in range(4):x=trim(fs(x,1),3,2)
    x=fs(x,1)
    for _ in range(2):x=trim(fs(x,1),4,2)
    assert counts(x)==EE
    return l,x

def examples():
    assert sum(bool(x.strip()) for x in (ROOT/'zpsi.py').read_text(encoding='utf-8').splitlines())==60
    for d in (1,2,3,4,8,15):
        for r in (1,2,3,4,7):
            Y=walk([d+1,r])
            assert counts(Y)==(1,)+tuple(2*d+2+3*j for j in range(r))
            assert Y[-1][1]==T(d,r,omega)
            for n in range(1,8):
                a,b,B,K=fs(Y,n)[-1][1]
                assert (a,b)==(d,r) and not B
                assert K==one+tuple((i,(-d,r,(),(one*(i+1),[],()))) for i in range(1,n+1))
    for n in range(1,14):
        assert counts(fs(read((1,3,2)),n))==(1,3)*(n+1)
        assert counts(fs(read((1,3,5)),n))==(1,3,4)+tuple(range(7,n+7))
        assert counts(fs(read((1,3,6)),n))==(1,3,5)+tuple(7+2*j for j in range(n))
        assert counts(fs(read((1,5,7)),n))==(1,5,6)+tuple(range(9,9+n))
        assert counts(fs(read((1,6,8)),n))==(1,6)+tuple(range(7,8+n))
    l,X=lambda_pair()
    arg=X[-1][1][2]
    assert arg[2:]==read((1,3)) and arg[0]==one[0] and arg[1][0]==1 and not X[-1][1][3]
    for n in range(1,17):
        Z=fs(X,n)
        assert Z[-1][1][2]==arg[:2]+fs(arg[2:],n)
        assert len(Z)==len(X)+n
        assert counts(Z)==EE[:-1]+tuple(range(30,32+2*n,2))
    assert counts(fs(fs(X,3),1)[-1][1][2])[2:]==(1,2,3,3)
    assert [(n,counts(w)) for n,w in parents(fs(X,2))]==[(2,EE)]
    assert counts(walk([2,1,3,1,1]))==DEEP
    selected=[EE,E1,counts(fs(X,2)),counts(fs(fs(X,3),1)),DEEP]
    for p in [[2,1,2,5],[2,1,3,1,1],[2,1,3,1,2],[3,1,3,2,1],[4,2,4,1,2],[3,3,4,1,2,1],[5,1,3,1,2]]:
        for q in [[],[1],[1,1],[1,2,2],[1,0,1,1],[2,1,1,1,0]]:
            y=walk(p+q)
            assert records(read(counts(y)))==records(y)
            if case(y[-1])!='one':selected.append(counts(y))
    return list(dict.fromkeys(selected))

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

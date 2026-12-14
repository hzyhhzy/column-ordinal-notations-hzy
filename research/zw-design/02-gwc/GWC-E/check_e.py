"""Generate a bounded stream for the JS cross-check. Use a fresh file."""
import json
import sys
from random import Random
from time import monotonic
from check_product import pack, cap
from check_cuts import path, cases
from gwc_e import counts, expand, via


def as_list(A):
    if not A:
        return "0"
    chunks=[]
    for x,n in zip(pack(A),counts(A)):
        if not x.d:
            parts=(str(n)+'|'+str(x.h)+'/' if x.h else '')+','.join(map(str,x.rows))
        else:
            q=[x.h,x.d,x.r,x.m,x.p,x.b,x.z,x.f]
            while len(q)>4 and q[-1]==0:
                q.pop()
            parts=str(n)+'|'+','.join(map(str,q))
            if x.slots:
                parts+=';'+','.join(map(str,x.slots))
            for j,s,f in x.pending:
                parts+=f';{j}^{s}:'+ '.'.join(map(str,f))
        chunks.append('['+parts+']')
    return ''.join(chunks)


def dump(N,out):
    stop=monotonic()+135
    seen=set()
    rng=Random(59935)
    active=large=0
    def put(A,n,full=False):
        nonlocal active,large
        a=counts(A)
        if (a,n) in seen:
            return
        seen.add((a,n))
        B=expand(A,n)
        b=counts(B)
        st=full or len(seen)%6==0
        active+=int(A[-1].m>0)
        large+=int(max(a+b)>2**53)
        out.write(json.dumps([','.join(map(str,a)),n,','.join(map(str,b)) or '0',
                            as_list(A) if st else None,as_list(B) if st else None],
                            separators=(',',':'))+'\n')

    for d,r,m in cases():
        A=via(*path(d,r,m))
        for n in (1,2,4):
            put(A,n,True)
    for j in (52,53,64,80,110,172):
        for suffix in ([],[3],[4,1],[1,0,1]):
            A=via(3,j,*suffix)
            for n in (1,3,5):
                put(A,n)
    for _ in range(N):
        if len(seen)>=N or monotonic()>stop:
            break
        d=rng.choice((3,3,4,4,5,6,7,13))
        seq=[d]
        if d>3:
            seq.append(rng.randint(2,7))
            if rng.random()<.4:
                seq.append(1)
        seq.append(rng.randint(1,18))
        A=via(*seq)
        for _ in range(55):
            if len(seen)>=N or not cap(A,5):
                break
            n=rng.choice((0,0,1,1,1,2,2,2,3,3,4,5))
            put(A,n)
            A=expand(A,n)
            if len(A)>60 or len(A)>2 and rng.random()<.1:
                A=A[:rng.randint(1,len(A))]
    print(dict(records=len(seen),active=active,large=large))
    assert len(seen)==N


if __name__=='__main__':
    with open(sys.argv[1],'x',encoding='ascii',newline='\n') as f:
        dump(35000,f)

"""Cross-check the NER script with the Python definition. Python 3.10+, Node 18+."""
import json
import os
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile
from time import monotonic
from functools import partial
import gwc_phi as G
from gwc_phi import counts

expand=partial(G.expand,compact=True)
via=partial(G.via,compact=True)
from check_lift import cap, edges


def graph(A):
    """Number immutable controls in postorder. Compare every ordinary row and wire."""
    by_id={id(()):0}
    unique={}
    out=[]
    def visit(F):
        if id(F) not in by_id:
            sig=tuple((x.rows,x.d,x.r,visit(x.a),x.slots,x.wires) for x in F)
            if sig not in unique:
                out.append(sig)
                unique[sig]=len(out)
            by_id[id(F)]=unique[sig]
        return by_id[id(F)]
    visit(A)
    return out


def dump(N,file):
    stop=monotonic()+130
    seen=set()
    rng=Random(93719)
    graphs=active=large=restored=marks=0
    def put(A,n,full=False):
        nonlocal graphs,active,large,restored,marks
        a=counts(A)
        if (a,n) in seen or not a:
            return
        B=expand(A,n)
        if len(B)>600:
            return
        b=counts(B)
        seen.add((a,n))
        x=A[-1]
        st=full or len(seen)%10==0 or x.r and not x.a and n<=2 and len(seen)%3==0
        if st:
            edges(A)
            edges(B)
            graphs+=2
        active+=int(x.r>0)
        restored+=int(x.r and not x.a)
        marks+=int(bool(x.slots))
        large+=int(max(a+b)>2**53)
        row=[','.join(map(str,a)),n,','.join(map(str,b)) or '0',
             graph(A) if st else None,graph(B) if st else None]
        file.write(json.dumps(row,separators=(',',':'))+'\n')
        if file.tell()>125000000:
            raise RuntimeError("test input limit")
    for i in (52,53,54,63,80,100,135):
        for seq in ((3,i),(4,2,i),(5,4,i,2),(7,4,i,3,2)):
            A=via(*seq)
            for n in (0,1,3,5):
                put(A,n)
    for k in (2,4,6):
        for d in (4,6,12):
            for h in range(2,7):
                A=via(d,k,3,1,h)
                for j in range(h-1):
                    A=expand(A,2+j%3)
                for _ in range(6):
                    if not cap(A,4):
                        break
                    for n in (0,1,2,4):
                        put(A,n,True)
                    A=expand(A,1)
    for _ in range(N):
        if len(seen)>=N or monotonic()>stop:
            break
        d=rng.choice((3,4,4,5,6,7,10,12))
        seed=[3,rng.randrange(2,15)] if d==3 else [d,rng.randrange(2,6)]
        seq=[] if d==3 else rng.choice([[1,3],[2,5],[3,1,rng.randrange(2,6),3,2],
                   [3,1,4,3,3,2,1,1],[3,1,5,4,2,2,3,1,1],[3,1,3,3,3,1,1,1,1],
                   [rng.randrange(2,18)],[5,4,2],[rng.randrange(1,10),3,3,1]])
        A=via(*seed,*seq)
        for _ in range(55):
            if len(seen)>=N or not cap(A,5):
                break
            n=rng.choice((0,1,1,1,1,1,2,2,2,2,3,3,4,5))
            put(A,n)
            a=len(A)
            x=A[-1]
            A=expand(A,n)
            if len(A)>52 or len(A)>2 and rng.random()<.08:
                A=A[:rng.randint(1,len(A))]
            if x.r and not x.a and len(A)>a and rng.random()<.65:
                A=A[:rng.randrange(a+1,len(A)+1)]
    print(dict(records=len(seen),graphs=graphs,active=active,marked=marks,
               terminal=restored,large=large,mb=round(file.tell()/1e6,1)),flush=True)
    assert len(seen)==N and min(large,marks,restored)>0


if __name__=='__main__':
    here=Path(__file__).resolve().parent
    n=int(sys.argv[1]) if len(sys.argv)>1 else 35000
    assert 1200<=n<=40000
    with tempfile.TemporaryFile('w+',encoding='ascii',newline='\n') as f:
        dump(n,f)
        f.seek(0)
        subprocess.run(['node','--v8-pool-size=1','--max-old-space-size=640',
                        here/'check_phi.cjs',str(n)],env={**os.environ,'UV_THREADPOOL_SIZE':'1'},
                       stdin=f,timeout=180,check=True)

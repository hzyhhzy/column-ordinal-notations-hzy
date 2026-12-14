"""Check exact negative-slot packing. Both modes use the same external steps."""
from random import Random
from time import monotonic
from gwc_phi import counts, expand, via, offers, cohort
from check_probes import probe


def compare_trees(A,B):
    pairs=set()
    pending=[(A,B)]
    zipped=0
    while pending:
        X,Y=pending.pop()
        p=id(X),id(Y)
        if p in pairs:
            continue
        pairs.add(p)
        assert len(X)==len(Y)
        for i,(x,y) in enumerate(zip(X,Y)):
            assert (x.rows,x.d,x.r)==(y.rows,y.d,y.r)
            assert len(y.slots)<=len(x.slots)
            assert [v for v in x.slots if v>0]==[v for v in y.slots if v>0]
            assert [(t,s) for t,s,f in x.wires]==[(t,s) for t,s,f in y.wires]
            if x.r:
                a=offers(X,x)
                b=offers(Y,y)
                assert [(t,s) for t,s,f in a]==[(t,s) for t,s,f in b]
                for u,s,f in x.wires:
                    assert cohort(X,u)==cohort(Y,u)
            if x.a:
                pending.append((x.a,y.a))
            zipped+=len(x.slots)-len(y.slots)
    return zipped


def paired(N):
    rng=Random(1912)
    stop=monotonic()+130
    tests=packed=ties=multiple=0
    # Follow actual expansions, selecting restored sources by trimming their
    # right suffix. Keep the same parent rows in both words.
    for _ in range(N):
        if tests>=N or monotonic()>stop:
            break
        d=rng.randint(2,5)
        r=rng.randint(1,3)
        h=rng.randint(3,8)
        w=(d+2,r+1,3,1,h)
        A=via(*w)
        B=via(*w,compact=True)
        for j in range(80):
            if tests>=N or monotonic()>stop:
                break
            if not A or not A[-1].r or len(A)>96:
                break
            x,y=A[-1],B[-1]
            if len(x.slots)>320 or len(x.wires)>25:
                break
            if len(x.a)>1:
                n=rng.choice((1,2,2,2,3,3,4))
            else:
                n=1
            if not x.a:
                o=offers(A,x)
                p=offers(B,y)
                assert [(u,s) for u,s,f in o]==[(u,s) for u,s,f in p]
                if not o:
                    break
                multiple+=len(x.wires)>len({u for u,s,f in x.wires})
                ties+=len(o)>len({(u,s) for u,s,f in o})
                k=rng.randrange(len(o))
            if tests%44==0:
                compare_trees(A,B)
                assert counts(A)==counts(B)
            packed+=len(y.slots)<len(x.slots)
            assert len(y.slots)<=len(x.slots)
            A=expand(A,n)
            B=expand(B,n,compact=True)
            assert len(A)==len(B)
            if not x.a:
                if len(A[-1].slots)>900:
                    break
                assert counts(A)==counts(B)
                m=len(o)-1-k
                if m:
                    A=A[:-m]
                    B=B[:-m]
            tests+=1
    print(dict(steps=tests,reduced=packed,multiple=multiple,tied=ties))
    assert tests==N and min(packed,ties,multiple)>0


def memory():
    stop=monotonic()+65
    for k in (2,4,6,8,10,12,18,24):
        w=probe('row',k)
        sizes=[]
        for compact in (True,False):
            if not compact and k>12:
                break
            A=via(k+2,2,3,1,compact=compact)
            largest=0
            for n in w:
                if len(A)>1600 or len(A[-1].slots)>50000 or monotonic()>stop:
                    raise RuntimeError("test size/time")
                before=len(A[-1].slots)
                largest=max(largest,before)
                A=expand(A,n,compact=compact)
            expected=(4*k*k-k+2 if compact else 6*(1<<k)-k-6)
            assert len(A[-1].slots)<=100000
            assert largest==expected and before==expected
            sizes.append(largest)
            if compact:
                answer=counts(A)
            else:
                assert counts(A)==answer
        print("rows",k,"compact, literal",*sizes)


if __name__=='__main__':
    paired(24000)
    memory()

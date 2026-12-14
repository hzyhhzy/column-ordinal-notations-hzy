"""Run in this directory with python -B verify.py  (quick) or --full.
Pass --report to print only the deterministic cross-implementation report.
No packages, files, subprocesses or network access required."""
import hashlib,json,sys
from collections import Counter
from math import comb
import rule
from literal import sharing
from rule import fs,key,leaf,child,prev,seed
from support import counts,view,read,walk,gen,naive,digit,strip,cost,distance,lower
from flat import pack,unpack

if not __debug__:raise RuntimeError('Run without -O')
FULL='--full' in sys.argv
REPORT='--report' in sys.argv
def say(*x):
    if not REPORT:print(*x,flush=True)
def feed(H,x):
    H.update(json.dumps(x,separators=(',',':')).encode('ascii')+b'\n')
def left(h):
    return [child(h[:i],r) for i in range(1,len(h)) for r in range(h[i])]
def parents(A,t):
    return [next((p for h,p in Y if key(h)>key(t)),None) for Y in A]
def chain(P,j):
    ans=[j]
    while P[j] is not None:
        j=P[j];ans.append(j)
    return ans
def delta(v):
    return [y-x for x,y in zip(v,v[1:])]

def validate(A):
    """Local conditions, left endpoint witnesses and exact floor decomposition."""
    if not A:return
    E={()}
    for j,Y in enumerate(A):
        a=()
        for i,(h,p) in enumerate(Y):
            assert 0<=p<j and key(h)>key(a)
            assert i==len(Y)-1 or h in E
            assert not i or p!=Y[i-1][1]
            assert set(left(h))<=E
            assert sum(h[1:])<=j-1
            if i:assert p in chain(parents(A,a_prev),j)
            z,D=strip(h,a)
            assert set(D)=={a}|{q for q in left(h) if key(q)>key(a)}
            assert len(D)==len(set(D)) and z>=len(D)
            a_prev,a=a,h
        if Y:E.add(Y[-1][0])
    F=pack(A)
    assert unpack(F)==A and len(E)<=len(A)
    assert F[:-1]==pack(A[:-1])

def shape_test(A):
    """One row-height series or a whole successor block over many consecutive positive indices."""
    if not A or not A[-1]:return ''
    w=len(A)
    h,p=A[-1][-1]
    if not leaf(h):
        N=2*w+6
        B=fs(A,N)
        new=counts(B)[w-1:]
        assert all(t>=1 for t in delta(new))
        d=delta(new)[max(0,w-3):]
        assert len(d)>w
        for order in range(max(3,w)):
            assert min(d)>=0, (A,new,order)
            d=delta(d)
        assert not any(d),(A,new)
        assert len({Y[-1][0] for Y in B[w-1:]})==N
        return 'limit'
    r=prev(h)
    b=w-1-p
    N=w+2
    B=fs(A,N)
    C=counts(B)
    assert len(C)==w-1+N*b
    for j in range(p,w-1):
        row=[C[j+i*b] for i in range(N+1)]
        coeff=[]
        while row:
            coeff.append(row[0]);row=delta(row)
        assert min(coeff)>=0 and not any(coeff[w:]), (A,j,coeff)
        assert all(c>0 for c in coeff[:max(i for i,c in enumerate(coeff) if c)+1]), (A,j,coeff)
    heights={()}|{e for Y in A for e,_ in Y}
    for t in heights:
        P=parents(A,t)
        Q=parents(B,t)
        d=len(chain(P,w-1))-len(chain(P,p))
        if key(t)<key(r):assert d>=1
        for j in range(p,w-1):
            v=chain(P,j)
            lift=d if key(t)<key(r) and p in v else 0
            if lift:assert C[j+b]>C[j]
            assert all(len(chain(Q,j+i*b))==len(v)+i*lift for i in range(1,N+1)),(A,t,j)
    return 'copy'

def record(A,H,deep=False):
    C=counts(A)
    assert read(C)==A
    if C[-1]<=18000:assert C[-1]==naive(A)
    B=fs(A,5)
    y=counts(B)
    assert y<C
    assert B[:len(A)-1]==A[:-1] and fs(A,0)==A[:-1]
    x1=fs(A,1); x2=fs(A,2)
    assert x1==x2[:len(x1)] and x2==B[:len(x2)]
    if A[-1]:
        assert y[len(A)-1]==C[-1]-1
        b=len(x1)-len(A)+1
        assert len(B)==len(A)-1+5*b
    else:assert x1==x2==B==A[:-1]
    if deep:
        validate(A);validate(B)
        with sharing() as lit:raw_lower(A,lit)
    feed(H,[C,A,len(x1),len(x2),y])

def raw_lower(A,lit=leaf):
    """Compare accelerated reverse counting to repeated literal [1] without helper shortcuts."""
    C=digit(A)
    Y=A
    for t in range(C if C<=18000 else 96):
        if C<60 or t<6 or not t%97 or t>=C-2:
            assert lower(A,t)==Y,(A,t)
            if Y[-1]:
                h=Y[-1][-1][0]
                assert (distance(h)==0)==lit(h)
        if not Y[-1]:break
        Y=fs(Y,1)[:len(Y)]
    if C<=18000:assert t==C-1 and not Y[-1]
    else:assert Y==lower(A,t+1) and digit(Y)==C-t-1

def census(w,top):
    H=hashlib.sha256()
    st=Counter()
    peak={}
    for n,A in enumerate(gen(w,top),1):
        record(A,H)
        c=counts(A)
        if c[-1]>peak.get(len(A),(0,))[-1]:peak[len(A)]=c
        if n%37==1 or len(A)<=4:
            validate(A)
            if n%407==1 or len(A)<=4:raw_lower(A)
            assert read(counts(fs(A,2)))==fs(A,2)
            st['more']+=1
        if n%163==1 or len(A)<=4:
            how=shape_test(A)
            if how:st[how]+=1
        if n%25000==0:say('examined',n)
    say('extra checks',dict(st))
    say('peak digits',peak)
    return {'w':w,'top':top,'count':n,'hash':H.hexdigest()}

def anchors():
    assert fs(None,0)==() and fs((),1)==()
    for g in range(11):
        A=seed(g)
        assert counts(A)==(1,g+2)
        assert fs(A,1)==(seed(g-1) if g else ((),()))
        for n in range(1,9):
            B=fs(A,n)
            c=(1,)*(n+1) if not g else (1,)+tuple(1+(j if g==1 else 2*j+j*(j-1)//2 if g==2 else 2*j+(g-2)*comb(j+2,3)) for j in range(1,n+1))
            assert counts(B)==c and read(c)==B
            if g>=2 and n>=2:
                for k in (1,2,3,5):
                    h=[c[-1]-1]
                    for i in range(1,k):h.append(h[-1]+(comb(n+i,n-1) if g==2 else 1+(g-2)*comb(n+1,2)+((g-2)*n-1)*i+(g-3)*comb(i+1,2)))
                    assert counts(fs(B,k))==c[:-1]+tuple(h)
    for n in range(2,11):
        base=counts(walk((4,2,n-2))) if n>2 else (1,4)
        add=n+1
        U=lambda m:base+tuple(base[-1]+add*j for j in range(1,m+1))
        B=read(U(2)+(base[-1]+3*add+1,))
        assert walk((4,2,n-1,2,2)+(1,)*(2*n-1))==B
        for k in range(8):assert counts(fs(B,k))==U(2+k)
    for b in range(3,12):
        C=(1,b,2,3)
        assert counts(fs(read(C),1))==(1,b,2,2,b+1,3)
        P=read(C+(3,4,4,b+3))
        for n in range(7):
            assert counts(fs(P,n))==C+(3,4)+tuple(q+3 for q in counts(fs(seed(b-2),n)))
    for start in [(1,2,3)]+[(1,b,2,3) for b in range(3,8)]:
        for token in ((3,4,5),(3,4,5,6,7)):
            G=start+token
            z=G
            for i in range(7):
                assert counts(fs(read(G+(4,)),i))==start+token*(i+1)
                assert counts(fs(read(G+(5,)),i))==z
                assert read(z)==fs(read(G+(5,)),i)
                z=G+tuple(c+3 for c in z)
        for m in range(5):
            for k in range(5):
                c=start+(3,4)+(5,6,7)*m+(5,)*k
                assert counts(read(c))==c
    C=(1,2,3)
    for k in range(15):
        A=read(C)
        assert len(A)==3+5*k and A==fs(read((1,2,3,3,4,5)),k)[:len(A)]
        J=(1,2,3,3,4)+tuple(c+3 for c in C)
        for i in range(5):
            assert counts(fs(read(J),i))==(1,2,3,3,4)+tuple(c+3 for c in counts(fs(A,i)))
        C=J
    Z=read((1,4,8,3,6,10,15,15,18))
    assert counts(fs(Z,9))[-9:]==(17,32,45,55,61,68,76,85,95)
    for s in ((0,),(1,0),(2,),(1,1,2),(1,2,4),(1,3,7),(1,-1,2)):
        try:read(s)
        except ValueError:continue
        raise AssertionError(s)

def deep_cases():
    H=hashlib.sha256()
    ev=Counter()
    original=rule.choices
    def observed(g,V,W,i):
        T=original(g,V,W,i)
        ev['max_slots']=max(ev['max_slots'],len(V))
        ev['max_lines']=max(ev['max_lines'],len(W))
        if g==2:
            ev['max_choices']=max(ev['max_choices'],len(T))
            for (b,P,_),s,f in reversed(W):
                if b==2 or s==3:continue
                for j,k in enumerate(P):
                    if k>0 and V[f[j]]>0:
                        ev['cut'+str(k)]+=1
            if len(T)>1:
                ev['with_first' if W[-1][1]==3 else 'without_first']+=1
        return T
    paths=[[4,4,4,4,4,4,4,4,4,4,4,4],[5,4,4,4,3,2,1],[4,2,2,2,2,2,2,2,2,2,2],[6,3,3,3,2,2,2],[7,3,3,3,3,2,2],[6,2,3,4,2,2,1,2],[9,4,2,3,1,3,2,2,5,3],[2,5,2,3,2,1,2],[3,5,2,4,1,3,5,3,1,4],[5,2,2,3,3,3,3],[5,2,2,3,6,5]]
    rule.choices=observed
    try:
        for path in paths:
            say("path",path)
            A=walk(path)
            if not A:raise AssertionError(path)
            with sharing():record(A,H,True)
            assert read(counts(fs(A,2)))==fs(A,2)
            say('deep',path[0],len(path),len(A),digit(A))
        assert ev['cut1'] and ev['cut2'] and ev['with_first']
    finally:rule.choices=original
    say('selected operations during deep tests',dict(ev))
    return {'paths':len(paths),'hash':H.hexdigest()}

if __name__=='__main__':
    anchors()
    say('anchors passed')
    deep=deep_cases()
    result=census(7 if FULL else 5,5)
    print(json.dumps({'census':result,'deep':deep},separators=(',',':')))

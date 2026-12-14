"""Exact round trips, scaling by an epsilon and termwise comparisons at arbitrary indices."""
import sys,hashlib
from collections import Counter
import recursive as q
import tbms
from support import counts,gen,fs,read
from rule import seed,leaf
if not __debug__:raise RuntimeError('Run without -O')
FULL='--full' in sys.argv
W=7 if FULL else 5
TOP=int(sys.argv[sys.argv.index("--top")+1]) if "--top" in sys.argv else 5
stat=Counter()
locs=Counter()
shifts=Counter()
H=hashlib.sha256()

def store(*args):
    H.update((repr(args)+'\n').encode('ascii'))

def scale(P,X,j):
    d=q.scale_shift(P,X)
    y=q.product(P,X)
    u=q.left_product(P,q.matrix_fs(X,j))
    v=q.matrix_fs(y,j+d)
    if u!=v:raise AssertionError(('scale',q.text(P),q.text(X),j,d,q.text(u),q.text(v)))
    stat['scaled']+=1
    shifts[d]+=1

def shift(A,x,points=(),origin='grid'):
    C=counts(A);w=len(A);cache={};terms={}
    def cand(i):
        if i not in terms:terms[i]=q.image(fs(A,i))
        return terms[i]
    def ref(i):
        if i not in cache:cache[i]=q.native(x,i)
        return cache[i]
    if not A or not A[-1]:
        assert cand(0)==cand(2)==ref(0)==ref(2)
        stat['delete']+=1
        return
    lim=not leaf(A[-1][-1][0])
    if lim:
        k=w+3
        z=cand(k)
        lo=0;hi=k+w
        assert q.cmp(z,ref(0))>=0 and q.cmp(z,ref(hi))<0,('range',C,k,q.text(x))
        while lo+1<hi:
            j=(lo+hi)//2
            if q.cmp(z,ref(j))>=0:lo=j
            else:hi=j
        d=lo-k
        eq=z==ref(lo)
    else:
        k=1
        d=int(cand(1)==ref(2))
        eq=cand(k)==ref(k+d)
    if lim:assert eq,(C,d)
    assert abs(d)<=w-1
    cat=('lim' if lim else 'suc')+('=' if eq else '?')
    locs[origin,cat,d]+=1
    for n in (k,k+1,k+3)+points:
        y=cand(n)
        good=(y==ref(n+d)) if eq else (q.cmp(ref(n+d),y)<0 and q.cmp(y,ref(n+d+1))<0)
        if not good:raise AssertionError(('shift',C,q.text(x),d,eq,n,q.text(y),q.text(ref(n+d))))
        stat['shift samples']+=1
    store(C,cat,d,q.text(cand(k)))
    return cat,d

def round_trip(A,origin='grid',detail=False):
    x=q.image(A);C=counts(A)
    assert q.inverse(x)==C
    assert q.from_profile(q.depth_profile(x))==x
    assert q.parse(q.text(x))==x
    for a in x:
        assert q.power(q.log((a,)))==(a,)
    if C<(1,4):
        old=tbms.pi_to_tb(C)
        assert q.legacy(x)==old and q.legacy_inverse(old)==x
        for n in ((0,1,3) if detail else (2,)):
            assert q.legacy(q.native(x,n))==tbms.native_fs(old,n)
            stat['TBMS steps']+=1
        stat['TBMS words']+=1
    stat[origin]+=1
    if len(x)==1 and x!=q.ONE:
        P=q.fixed(2) if q.cmp(x,q.fixed(2))<0 else q.tower(q.product(q.MU,q.MU),1)
        if q.cmp(x,q.fixed(1))<0 or P==q.fixed(2):scale(P,x,3)
    shift(A,x,((len(C)+8,) if detail else ()),origin)
    return x

def stress():
    S=q.MU
    lo=q.E0; E=q.seed
    sq=q.product(S,S)
    special=[q.OMEGA,q.LAMBDA,lo,E(q.ONE*3),S,q.fixed(7),sq]
    for P in (lo,q.LAMBDA,S,q.fixed(1)):
        T=q.literal(P[0])
        cases=[P,q.lift(P[0],q.lift(P[0],q.ONE)),(T+(((q.LOW,0),),),),
               (T+(((q.OMEGA,0),),),),(T+(((q.OMEGA,1),),),)]
        for X in cases:
            if P==lo and X in cases[-2:]:continue
            q.inverse(X)
            special.append(X)
    for k in range(7):
        P=q.tower(sq,k+1)
        for X in (q.tower(sq,k+2),E(P+q.ONE),q.tower(E(S+q.ONE),k+1),
                  q.tower((q.literal(0)+(((q.LOW,0),),),),k+1),
                  q.tower(E(S+q.OMEGA),k+1),q.tower(q.lift(S[0],S+q.ONE),k+1)):
            if q.cmp(X,q.fixed(1))<0:
                for n in (3,4,6):scale(P,X,n)
    for X in special:
        P=q.fixed(7)
        for n in (3,4,6):scale(P,X,n)
    assert shifts[-1] and shifts[1]
    for raw in ['0','()(1^F0)(1)(2)','()(1^F0)(1)(2,1^F0)','()(1^()(1^F1)(1))',
                '()(1^F3,1^F0)','()(1^F0)(1)(2,1^F0)(2)',
                '()(1^F1)(2^F0)(3^w)','F7','Fw','Fw+2','F{w^2}','F{w^w}','F{w^(w+2)}','F@4.1','()(1^F@4.1,1^Fw)','F@5','F@7.2.3']:
        C=q.from_text(raw)
        assert round_trip(read(C),'special',True)==q.parse(raw)
    for bad in ['(1)','(0)','()(2)','(1^)','()(1,1^F0)','()()(2,1)','()(1^F2)(4)']:
        try:q.from_text(bad)
        except ValueError:pass
        else:raise AssertionError(bad)
    print('scaling, syntax and stress passed',flush=True)

if __name__=='__main__':
    stress()
    x=();pc=()
    for i,A in enumerate(gen(W,TOP),1):
        C=counts(A)
        try:
            y=round_trip(A,detail=i%81==1 or len(A)<=4)
            assert q.cmp(y,x)==(1 if C>pc else -1)
            x,pc=y,C
        except Exception:
            print('failure at',i,C,flush=True);raise
        if not i%10000:print('matrix',i,flush=True)
    print(dict(stat))
    print('scale shifts',sorted(shifts.items()))
    print(sorted(locs.items()))
    print(H.hexdigest())

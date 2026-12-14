"""Run python -B check_tbms.py [--full]. No external data needed.
--export writes JSON Lines to stdout for the optional independent archived-TS check.
"""
import sys,json,hashlib
from collections import Counter
import tbms
from tbms import (pi_to_tb,tb_to_pi,native_fs,show_tb,parse_tb,endpoint,project,encode,
                  T,ONE,OMEGA,add,atoms,join)
from support import gen,walk,counts,read,view,seed,fs
from rule import child,leaf
if not __debug__:raise RuntimeError('Run without -O')
FULL='--full' in sys.argv
external='--export' in sys.argv
log=lambda *args:print(*args,file=sys.stderr if external else sys.stdout,flush=True)
stats=Counter();shifts=Counter();seen=set()
H=hashlib.sha256()
def feed(x):
    H.update(json.dumps(x,separators=(',',':')).encode('ascii')+b'\n')
def image(A):return encode(project(A)[0],endpoint)
def row_test(h):
    if h in seen or leaf(h):return
    seen.add(h)
    X=endpoint(h);s=sum(h[1:])
    for j in range(8):
        y=endpoint(child(h,j))
        assert y<=native_fs(X,j+s+(j==0)),('row upper',h,j)
        if j>=s:assert y>=native_fs(X,j-s),('row lower',h,j)
        stats['row points']+=1
    stats['row nodes']+=1

def test(A,origin,more=False,xcheck=False):
    C=counts(A)
    M=pi_to_tb(C)
    assert image(A)==M
    assert parse_tb(show_tb(M))==M
    assert tb_to_pi(M)==C,('inverse',C,show_tb(M))
    stats[origin]+=1
    w=len(A)
    seq={};std={}
    def pi(n):
        if n not in seq:seq[n]=image(fs(A,n))
        return seq[n]
    def nat(n):
        if n not in std:std[n]=native_fs(M,n)
        return std[n]
    if xcheck and external:
        print(json.dumps([C,M,[nat(n) for n in (0,1,2,3,5)]],separators=(',',':')))
    if not A or not A[-1]:
        assert pi(0)==nat(0)==pi(5)==nat(5)
        feed([C,M])
        return M
    h=A[-1][-1][0]
    row_test(h)
    limit=not leaf(h)
    for n in ((0,1,2,4,7) if limit or more else (0,2)):
        if limit:
            assert pi(n)<=nat(n+w-1) and nat(n)<=pi(n+w-1),('outer',C,n,show_tb(M))
            stats['outer pairs']+=1
        else:
            assert nat(n)<=pi(n)<=nat(n+1),('unit',C,n)
            stats['unit pairs']+=1
    # Locate the exact or adjacent gap once, then insist on the SAME gap later.
    n=w-1 if limit else 1
    v=pi(n)
    lo,hi=0,n+w-1
    assert nat(lo)<=v<=nat(hi)
    while hi-lo>1:
        j=(hi+lo)//2
        if nat(j)<=v:lo=j
        else:hi=j
    d=(hi if nat(hi)==v else lo)-n
    eq=(nat(n+d)==v)
    assert abs(d)<=w-1
    if limit:assert eq,('hidden gap',C,d)
    shifts['=' if eq else 'gap',d]+=1
    for j in ((n,n+1,n+2,n+5,n+10) if more else (n,n+1,n+3)):
        b=pi(j)
        assert (b==nat(j+d) if eq else nat(j+d)<b<nat(j+d+1)),('change',C,show_tb(M),d,eq,j,show_tb(b))
        stats['shift points']+=1
    feed([C,M,d,eq,pi(n+1)])
    return M

def D(x):return ((),tuple((1,z) for z in atoms(x))) if x else ONE
def repeat(m,x):
    for i in range(m):x=D(x)
    return x

def families():
    for i in range(1,10 if FULL else 7):
        A=walk((3,i))
        M=test(A,'anchors',False,True)
        assert M==T(i+1)
        for j in range(1,6):
            A=walk((3,i,j))
            z=image(A)
            e=D(T(i-1)*2) if i>1 and j==1 else repeat(i,ONE*j)
            assert z==e,(i,j,show_tb(z),show_tb(e))
            if i<=5 and j<=3:test(A,'anchors',False,True)
            if i>=2:
                for k in range(1,6):
                    v=image(fs(A,k))
                    if j==1:y=D(add(T(i-1),repeat(i-2,ONE*k)))
                    elif k==1:
                        y=D(OMEGA*3) if i==j==2 else repeat(i-1,D(ONE*(j-1))*2)
                    else:y=repeat(i-1,native_fs(D(ONE*j),k))
                    assert v==y,('triple',i,j,k,show_tb(v),show_tb(y))
                    stats['triple']+=1
    for raw in ('()(1^w)(1,1,1)(2,2,2,1^w)','()(1^()(1^()(1^w)(2^w)))',
                '()(1^()(1^()(1)(1)))','()(1^()(1^w)(2,2))'):
        test(read(tb_to_pi(parse_tb(raw))),'anchors',True,True)
    log('anchor checks passed')

families()
test((),'empty',False,True)
last=pc=None
for i,A in enumerate(gen(8 if FULL else 6,3),1):
    if A==seed(2):continue
    M=test(A,'census',i%89==1 or len(A)<=4,i%3==1 or len(A)<=5)
    C=counts(A)
    if last is not None:assert last!=M and (M>last)==(C>pc),(C,pc)
    last,pc=M,C
    if not i%5000:log('terms',i)
log(dict(stats))
log(sorted(shifts.items()))
log(H.hexdigest())

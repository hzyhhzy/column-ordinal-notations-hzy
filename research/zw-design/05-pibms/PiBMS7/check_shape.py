"""Check the shape of the whole Cantor tail, not just its order."""
from collections import Counter
import sys,hashlib
if not __debug__:raise RuntimeError("run without -O")
H=hashlib.sha256()
full="--full" in sys.argv
import indices as u
from rule import child,key
from support import index_zero,index_batch
def dec(X):return X[:-1]+u.num(X[-1][2]-1)
def lastbase(X):
    a,b,c=X[-1]
    return X[:-1]+(((a,b,c-1),) if c>1 else ())
def under(B,Y):
    l=len(B)
    if not l:return Y
    if not Y or Y<=B:raise ValueError('base')
    if B[:-1]!=Y[:l-1]:raise ValueError('prefix')
    a,b,c=B[-1]
    if Y[l-1][:2]!=(a,b):raise ValueError('term')
    d=Y[l-1][2]-c
    return (((a,b,d),) if d else ())+Y[l:]
def shape(X,Y):
    depth=0
    while True:
        t=X[-1]
        Y=under(lastbase(X),Y)
        E=u.exponent(t)
        if not E:raise ValueError('not a limit')
        if u.is_eps(E):
            a,b,c=E[0][0]
            if a==2:
                assert u.is_eps(Y) and Y[0][0][0]==1 and not Y[0][0][2]
                return 'omega2',Y[0][0][1],depth
            if not c and b>0:
                assert u.is_eps(Y) and Y[0][0][:2]==(1,b-1)
                return 'omega1' if b==1 else 'omegaL',Y[0][0][2],depth
            seed=u.times(u.eps(b,c-1),2) if c else u.plus(u.W,u.ONE)
            k=0
            while Y!=seed:
                if u.is_eps(Y) or len(Y)!=1 or not Y[0][1] or Y[0][2]!=1:raise ValueError('tower',u.show_cnf(Y))
                Y=Y[0][1];k+=1
            return 'eps+' if c else 'eps0',k,depth
        if E[-1][:2]==(u.LOW,()):
            assert len(Y)==1 and u.exponent(Y[0])==dec(E)
            return 'coef',Y[0][2],depth
        if len(Y)!=1 or Y[0][2]!=1:raise ValueError('power',u.show_cnf(Y))
        Y=u.exponent(Y[0]);X=E
        depth+=1
def judge(h):
    X=u.cnf_path(h);f=None
    for n in levels:
        Y=u.cnf_path(child(h,n-1))
        try:
            a,j,d=shape(X,Y)
            t=(a,j-n,d)
            if f and f!=t:raise ValueError('late shift',f,t)
            assert j-n in bounds[a] and (a!="coef" or d or j>=n)
            assert u.norm(Y)>=n
            H.update(str((h,n,a,j,d,u.norm(Y))).encode())
            f=t
            C[a,j-n]+=1
            if (a,j-n) not in ex or sum(h)<sum(ex[a,j-n][0]):
                ex[a,j-n]=h,u.show_cnf(X),u.show_cnf(Y),n
            deepest[a]=max(deepest[a],d)
        except (ValueError,AssertionError) as e:
            if err[type(e).__name__]<4:print('err',e,h,n,u.show_cnf(X),u.show_cnf(Y),flush=True)
            err[type(e).__name__]+=1

bounds={'coef':(-1,0,1,2),'eps+':(0,1),'eps0':(1,2),'omega1':(-2,),'omegaL':(-1,),'omega2':(-1,)}
levels=range(2,6)
C=Counter();err=Counter();deepest=Counter();ex={}
def scan(L):
    for g,A in [(3,(3,)),(4,(4,1))]:
        stack=[(A,L-sum(A[1:]))]
        while stack:
            h,l=stack.pop()
            assert u.norm(u.cnf_path(h))>=max(h[1:],default=0)
            if not index_zero(h):continue
            judge(h)
            for i in range(l,-1,-1):
                if not i and len(h)==1:continue
                stack.append((h+(i,),l-i))
        print('root',g,'budget',L,'cases',sum(C.values()),'errors',err,flush=True)
    print('offsets',sorted(C.items()),'max depth',deepest,flush=True)
    for k,v in sorted(ex.items()):print(k,v)

if __name__=='__main__':
    scan(7 if full else 5)
    assert not err and set(C)=={(a,d) for a in bounds for d in bounds[a]}
    print('checked',sum(C.values()),'full tails from',sum(C.values())//len(levels),'limit indices')
    print(H.hexdigest())

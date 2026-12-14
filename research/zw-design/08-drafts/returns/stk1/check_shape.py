"""Check the shape of the whole Cantor tail, not just its order."""
from collections import Counter
import sys,hashlib
if not __debug__:raise RuntimeError("run without -O")
H=hashlib.sha256()
full="--full" in sys.argv
import cantor as u
from support import state,depth,addresses,fs,parent_child as child,key,code,read,view,step,expand,words,coefficients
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
            a,b,q=E[0][0]
            if a==2:
                assert u.is_eps(Y)
                y=Y[0][0][2]
                assert y==(1,)+(0,)*(len(y)-1)
                return 'omega^omega',len(y)-1,depth
            if q and not q[-1]:
                assert u.is_eps(Y)
                y=Y[0][0][2]
                k=1
                while not q[-1-k]:k+=1
                assert len(y)>=k and y[1-k:]==(0,)*(k-1) if k>1 else bool(y)
                b=q[:-k]
                r=b[:-1]+(b[-1]-1,)
                if not r[0]:r=()
                if y[:-k]!=r:raise ValueError('epsilon coefficient',q,y)
                return ('omega' if k==1 else 'omega^k'),y[-k],depth
            if q:
                p=q[:-1]+(q[-1]-1,)
                seed=u.times(u.eps(p if p[0] else ()),2)
            else:seed=u.ONE
            k=0
            while Y!=seed:
                if len(Y)!=1 or not Y[0][1] or Y[0][2]!=1:raise ValueError('tower',u.show_cnf(Y))
                Y=Y[0][1];k+=1
            return ('eps+' if q else 'eps0'),k,depth
        if E[-1][:2]==(u.LOW,()):
            if len(Y)!=1 or u.exponent(Y[0])!=dec(E):raise ValueError('coefficient',u.show_cnf(Y))
            return 'coef',Y[0][2],depth
        if len(Y)!=1 or Y[0][2]!=1:raise ValueError('power',u.show_cnf(Y))
        Y=u.exponent(Y[0]);X=E
        depth+=1

def judge(h):
    X=u.cnf_path(h)
    f=None
    for n in levels:
        Y=u.cnf_path(child(h,n-1))
        try:
            a,j,d=shape(X,Y)
            t=(a,j-n,d)
            if f and f!=t:raise ValueError('shift changes',f,t)
            if a=='coef' and not d:assert 0<=j-n<=3
            H.update(str((h,n,a,j,d)).encode())
            f=t
            C[a,j-n]+=1
            if (a,j-n) not in ex or sum(h)<sum(ex[a,j-n][0]):
                ex[a,j-n]=h,u.show_cnf(X),u.show_cnf(Y),n
            deepest[a]=max(deepest[a],d)
        except (ValueError,AssertionError,IndexError) as e:
            if err[type(e).__name__]<5:print('err',e,h,n,u.show_cnf(X),u.show_cnf(Y),flush=True)
            err[type(e).__name__]+=1

levels=range(2,6)
C=Counter();err=Counter();deepest=Counter();ex={}
def scan(L):
    pairs=0
    for c,h in words(1,L):
        if c[-1]==1:continue
        judge(h)
        pairs+=1
        if pairs%50000==0:print('checked',pairs,flush=True)
    judge((2,))
    print('checked',pairs+1,'mothers',sum(C.values()),'cases',err,flush=True)
    print('offsets',sorted(C.items()),'max depth',deepest,flush=True)
    if "--ex" in sys.argv:
        for k,v in sorted(ex.items()):print(k,v)

if __name__=='__main__':
    scan(int(sys.argv[-1]) if sys.argv[-1].isnumeric() else (7 if full else 5))
    print(H.hexdigest())
    assert not err

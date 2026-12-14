"""Single-column standard tables at *all* row heights, single.zh-CN.md.
A is the Pi-BMS parent table. B is the compact Q table.
Comparison on Q uses the lexicographic order of parent vectors, not counts.
"""
from rule import key,child,seed
from support import counts,read,digit,fs,end as leaf

def left(h):
    """All right endpoints of the left siblings along a path."""
    return tuple(child(h[:i],k) for i in range(1,len(h)) for k in range(h[i]))

def allowed(x):
    lo=()
    for h,p in x:
        for u in left(h):
            if key(u)>key(lo):yield u
        yield h
        lo=h

def truncated(x,h):
    if not h:return ()
    P=[]
    for b,p in x:
        if key(b)>=key(h):return tuple(P)+((h,p),)
        P.append((b,p))
    raise ValueError('column is shorter than its cut')

def isprefix(x,y):
    if not x:return True
    if len(x)>len(y):return False
    h,p=x[-1]
    b,q=y[len(x)-1]
    return p==q and key(h)<=key(b) and x[:-1]==y[:len(x)-1]

def project(A):
    """Discard unreferenced truncations, returning the Q table and retained indices."""
    if A is None:return None,()
    used={p for x in A for h,p in x}
    k=[]
    for i in range(len(A)-1,-1,-1):
        if k and i not in used:
            x,y=A[i],A[k[-1]]
            if (x!=y or k[-1] in used) and isprefix(x,y):continue
        k.append(i)
    k.reverse()
    v={p:i for i,p in enumerate(k)}
    return tuple(tuple((h,v[p]) for h,p in A[j]) for j in k),tuple(k)

def qfs(B,n):
    """Same successor cut. For a limit height, keep only the last truncation."""
    if type(n)!=int or n<0:raise ValueError(n)
    if not B or not B[-1] or not n or leaf(B[-1][-1][0]):
        return fs(B,n)
    x=B[-1]
    h,p=x[-1]
    j=0
    if len(x)>1:
        while key(child(h,j))<=key(x[-2][0]):j+=1
    return B[:-1]+(x[:-1]+((child(h,j+n-1),p),),)

def from_q_prefix(A,k,w):
    """Given k from project(A), lift the first w projected columns by a prefix of A."""
    if w==0:return ()
    j=k[w-1]
    if j>0 and (w==1 or k[w-2]<j-1) and A[j-1]==A[j]:j-=1
    return A[:j+1]

def lift_step(A,n):
    if not A:return fs(A,n)
    B,_=project(A)
    C=qfs(B,n)
    Y=fs(A,n)
    X,k=project(Y)
    if X[:len(C)]!=C:raise AssertionError((X,C))
    return from_q_prefix(Y,k,len(C))

def cmp_col(x,y):
    """Compare parent-number vectors without iterating through their rows."""
    i=j=0
    while i<len(x) and j<len(y):
        a,p=x[i];b,q=y[j]
        if p!=q:return 1 if p>q else -1
        if key(a)<=key(b):i+=1
        if key(b)<=key(a):j+=1
    return int(i<len(x))-int(j<len(y))

def compare(A,B):
    if A is None or B is None:return int(A is None)-int(B is None)
    for x,y in zip(A,B):
        if x!=y:
            c=cmp_col(x,y)
            if c:return c
    return (len(A)>len(B))-(len(A)<len(B))

def next_index(B,Y):
    """Minimum index with B[n] >= Y, assuming B>Y."""
    if compare(B[:-1],Y)>=0:return 0
    if not B[-1]:raise ValueError('no such successor step')
    h,p=B[-1][-1]
    if leaf(h):
        w=len(B)-1-p
        hi=1+(len(Y)-len(B))//w
    else:
        # Once the chosen sibling number exceeds every one in the target
        # column, all relevant height comparisons have stabilised.
        hi=max((max(a[1:],default=0) for a,_ in Y[len(B)-1]),default=0)+2
    if compare(qfs(B,hi),Y)<0:raise ValueError('not a standard Q word')
    lo=0
    while hi>lo+1:
        n=(lo+hi)//2
        if compare(qfs(B,n),Y)>=0:hi=n
        else:lo=n
    return hi

def restore_path(Y):
    """E for Q. Input should consist of valid, canonical bands.
    A large branch index can entail a comparably large output.
    """
    if not Y:return Y
    g=max((a[0] for x in Y for a,_ in x),default=0)
    B=A=seed(g+1)
    while compare(B,Y)>0:
        n=next_index(B,Y)
        C=qfs(B,n)
        Z=fs(A,n)
        T,k=project(Z)
        if T[:len(C)]!=C:raise AssertionError((B,C,T))
        A=from_q_prefix(Z,k,len(C))
        B=C
    if B!=Y or project(A)[0]!=Y:raise ValueError('not a canonical standard Q table')
    return A

def restore(B):
    """Exact inverse without tracing the descending path. Only try allowed row cuts.
    At each position the largest legal column is forced by the order isomorphism.
    The previous original may need an identical copy only before its first child.
    """
    if B is None:return None
    A=C=idx=()
    for i,y in enumerate(B):
        if any(type(p)!=int or not 0<=p<i for h,p in y):
            raise ValueError('bad parent index')
        last=()
        copied=False
        while True:
            x=tuple((h,idx[p]) for h,p in y)
            cuts=tuple(allowed(x)) if x else ((),)
            valid=False
            for h in reversed(cuts):
                if h and key(h)<=key(last):break
                z=truncated(x,h)
                t=A+(z,)
                v=C+(digit(t),)
                try:valid=(read(v)==t)
                except ValueError:valid=False
                if valid:
                    A,C,last=t,v,h
                    break
            if valid:
                if z!=x:continue
                idx+=(len(A)-1,)
                break
            if last or copied or not x or not A[-1] or y[0][1]!=i-1:
                raise ValueError('no compatible standard prefix')
            copied=True
            A=A+(A[-1],)
            C=C+(C[-1],)
            if read(C)!=A:raise ValueError('invalid duplicate')
            idx=idx[:-1]+(len(A)-1,)
    if project(A)[0]!=B:raise ValueError('not a canonical standard Q table')
    return A

def show(B):
    if B is None:return 'TOP'
    return ' '.join('['+' '.join('('+','.join(map(str,h))+')->'+str(p) for h,p in x)+']' for x in B) or '0'

if __name__=='__main__':
    import sys
    for s in sys.argv[1:] or ['1,2,3,3,4,6','1,3,5,8','1,5,5,8,12,17,5,8,12,17','1,4,7,10,13,16,19,23']:
        a=tuple(map(int,s.split(','))) if s!='0' else ()
        A=read(a)
        B,k=project(A)
        if restore(B)!=A:raise AssertionError(B)
        print(s,'=>',show(B),k,flush=True)
        for i in (0,1,2,5):
            assert project(lift_step(A,i))[0]==qfs(B,i)
            print(' ',i,show(project(fs(A,i))[0]))

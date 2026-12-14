"""D-fixed point constants and recursive parent tables. Python 3.10+.

An ordinal is a tuple of atoms, decreasing weakly. An atom is a single-root
parent table with recursive heights, or an integer i abbreviating F_i
for i>=0. Negative -(j+1) abbreviates F_(omega+j). See also bands.py.
Its literal value as a table is [root, (height F_i, parent 0)].
Operations below are for standard inputs. Use from_text to check conversions.
No parser for arbitrary ordinal algebra is required. Proofs in recursive.zh-CN.md.
"""
from functools import lru_cache,cmp_to_key
from rule import branch,leaf,child,prev,seed as root
from single import project,restore
from support import read,counts
from tbms import LimitError

UNIT=((),)
ONE=(UNIT,)
ZERO=()
LINK=((ONE,0),)
LOW=ONE+ONE

def fixed(i):
    if type(i)!=int or i<0:raise ValueError('fixed point index')
    return (i,)

def omega_fixed(j=0):
    if type(j)!=int or j<0:raise ValueError('fixed point tail')
    return (-j-1,)

def index_key(i):
    return (0,i) if i>=0 else (1,-i-1)

def literal(a):
    return ((),(((a,),0),)) if type(a)==int else a

def atom(P):
    if len(P)==2 and len(P[1])==1:
        h,p=P[1][0]
        if not p and len(h)==1 and type(h[0])==int:return h[0]
    return P

def unpack(A):
    M=[]
    for a in A:
        n=len(M)
        for x in literal(a):
            M.append(tuple((h,p+n) for h,p in x))
    return tuple(M)

def forest(M):
    if not M:return ()
    if M[0]:raise ValueError('root required')
    ans=[]
    j=0
    for i in range(1,len(M)+1):
        if i<len(M) and M[i]:continue
        cols=tuple(tuple((h,p-j) for h,p in x) for x in M[j:i])
        ans.append(atom(cols))
        j=i
    return tuple(ans)

def cmp_col(x,y):
    i=j=0
    while i<len(x) and j<len(y):
        h,p=x[i];k,q=y[j]
        if p!=q:return 1 if p>q else -1
        v=cmp(h,k)
        i+=v<=0;j+=v>=0
    return int(i<len(x))-int(j<len(y))

@lru_cache(maxsize=16384)
def cmp_atom(x,y):
    if x==y:return 0
    if type(x)==int and type(y)==int:return 1 if index_key(x)>index_key(y) else -1
    U=literal(x);V=literal(y)
    for a,b in zip(U,V):
        c=cmp_col(a,b)
        if c:return c
    return (len(U)>len(V))-(len(U)<len(V))

def cmp(X,Y):
    if X==Y:return 0
    for x,y in zip(X,Y):
        c=cmp_atom(x,y)
        if c:return c
    return (len(X)>len(Y))-(len(X)<len(Y))

def add(A,B):
    if not B:return A
    i=len(A)
    while i and cmp_atom(A[i-1],B[0])<0:i-=1
    return A[:i]+B

def diff(A,B):
    if cmp(A,B)>0:raise ValueError('height order')
    j=0
    while j<len(A) and j<len(B) and A[j]==B[j]:j+=1
    return B[j:]

def seed(H):
    return (atom(((),((H,0),))),) if H else ONE

def tower(X,n):
    for _ in range(n):X=seed(X)
    return X

OMEGA=seed(ONE)
LAMBDA=seed(OMEGA)
E0=seed(LOW)
MU=fixed(0)

@lru_cache(maxsize=16384)
def split(a):
    P=literal(a)
    j=next((j for j,x in enumerate(P) if x==LINK),len(P))
    root=atom(P[:j])
    Y=[]
    for x in P[j:]:
        if x==LINK:Y.append(())
        else:
            if any(p<j for h,p in x):raise ValueError('edge across the root cut')
            Y.append(tuple((h,p-j) for h,p in x))
    return root,forest(Y)

def lift(p,X):
    P=literal(p)
    if not X:return (p,)
    n=len(P)
    return (P+tuple(LINK if not x else tuple((h,j+n) for h,j in x) for x in unpack(X)),)

def log(A):
    if len(A)!=1:raise ValueError('log needs a single additive principal')
    p,Y=split(A[0])
    return Y if p==UNIT else add((p,),Y)

def power(X):
    if not X:return ONE
    p,_=split(X[0])
    return lift(p,X if p==UNIT else diff((p,),X))

def product(A,B):
    if not A or not B:return ()
    if len(A)!=1 or len(B)!=1:raise ValueError('product expects two principal factors')
    if A==ONE:return B
    if B==ONE:return A
    return power(add(log(A),log(B)))

def independent(X):
    if isinstance(X,list):return X[0][0]==1
    A,T=X
    if not A:return not T
    h,p=A[-1][-1]
    return not p and not prev(h) and leaf(h,T)

def batch_index(x):
    g,V,W=x
    if g!=2:raise ValueError('a term reached F_omega')
    i=0
    while W:
        if len(W)!=1 or W[0][1]!=3:raise ValueError('outside the finite index segment')
        g,V,W=W[0][0]
        if g!=2:raise ValueError('bad record')
        i+=1
    return i

def width(D):
    value=ONE
    for X in D:
        if type(X)==list:
            b=OMEGA if X[0][0]==1 else fixed(max(batch_index(x) for x in X))
        else:
            A,T=X
            if not A:A=root(-1)
            b=map_rows(A,lambda h:along(T,h[1:]))
        value=product(value,b)
    return value

def along(D,path):
    off=()
    for j in path:
        if not D:raise ValueError('child of leaf')
        if j:
            v=width(branch(D,j-1))
            off=add(off,v*j if independent(D[-1]) else v)
        D=branch(D,j)
    return add(off,width(D))

@lru_cache(maxsize=16384)
def endpoint(h):
    if not h:return ()
    if h[0]>3 or h==(3,):raise ValueError('row beyond finite-index fixed points')
    return along([[(h[0],[],[])]] if h[0] else [],h[1:])

def map_rows(A,f):
    known={h:f(h) for h in {h for x in A for h,p in x}}
    return forest(tuple(tuple((known[h],p) for h,p in x) for x in A))

def image(A):
    if A is None:raise ValueError('TOP')
    return map_rows(project(A)[0],endpoint)

def forward(C):
    if C is None:raise ValueError('TOP')
    if C>=(1,5):
        from bands import forward as higher
        return higher(C)
    return image(read(C))

@lru_cache(maxsize=8192)
def locate(z):
    if not z:return ()
    if z==ONE:return (0,)
    if z==OMEGA:return (1,)
    if z==MU:return (2,)
    h=(1,) if cmp(z,OMEGA)<0 else (2,) if cmp(z,MU)<0 else (3,)
    while True:
        lo=-1;hi=0
        while cmp(endpoint(child(h,hi)),z)<0:
            lo,hi=hi,2*hi+1
            if hi>2047:raise LimitError('inverse sibling search')
        while lo+1<hi:
            k=(lo+hi)//2
            if cmp(endpoint(child(h,k)),z)<0:lo=k
            else:hi=k
        h=child(h,hi)
        if endpoint(h)==z:return h
        if leaf(h):raise ValueError('noncanonical ordinal')
        if len(h)>1536:raise LimitError('inverse row length')

def inverse(A):
    if cmp(A,omega_fixed())>=0:
        from bands import inverse as higher
        return higher(A)
    B=tuple(tuple((locate(h),p) for h,p in x) for x in unpack(A))
    C=counts(restore(B))
    if forward(C)!=A:raise ValueError('noncanonical table')
    return C

def depth_profile(A):
    """Numerical TBMS columns of depth ^ atom. Fixed row atoms remain finite tokens."""
    M=unpack(A)
    rows=sorted({h for x in M for h,p in x},key=cmp_to_key(cmp))
    ends=[()]+rows
    ix={a:i for i,a in enumerate(ends)}
    cols=[];depth=[]
    for x in M:
        V=[]
        for h,p in x:
            if not 0<=p<len(depth):raise ValueError('parent not to the left')
            V.extend(1+(depth[p][t] if t<len(depth[p]) else 0) for t in range(len(V),ix[h]))
        depth.append(V)
        j=0;col=[]
        while j<len(V):
            k=j+1
            while k<len(V) and V[k]==V[j]:k+=1
            col.extend((V[j],a) for a in diff(ends[j],ends[k]))
            j=k
        cols.append(tuple(col))
    return tuple(cols)

def from_profile(M):
    cols=[]
    for x in M:
        a=();Y=[]
        for d,v in x:
            if type(d)!=int or d<1:raise ValueError('non-positive depth')
            if Y and (d>Y[-1][1] or d==Y[-1][1] and cmp_atom(v,Y[-1][2])>0):
                raise ValueError('noncanonical depth list')
            a=add(a,(v,))
            Y.append((a,d,v))
        cols.append(Y)
    H=sorted({a for x in cols for a,d,v in x},key=cmp_to_key(cmp))
    V=[[next((d for a,d,_ in x if cmp(a,h)>=0),0) for h in H] for x in cols]
    P=[]
    for i,x in enumerate(V):
        y=[]
        for t,d in enumerate(x):
            if not d:break
            p=i-1 if t==0 else y[-1]
            while p>=0 and V[p][t]>=d:p=p-1 if not t else P[p][t-1]
            if p<0 or V[p][t]!=d-1:raise ValueError('missing same-row unit predecessor')
            y.append(p)
        P.append(y)
    A=forest(tuple(tuple((H[t],p) for t,p in enumerate(x)
                 if t+1==len(x) or p!=x[t+1]) for x in P))
    if depth_profile(A)!=M:raise ValueError('noncanonical bands')
    return A

def native(A,n):
    """An independent reference: old TBMS at limit rows, D-iteration at F_i."""
    if type(n)!=int or n<0:raise ValueError(n)
    if not A:return ()
    if len(A)>1:return A[:-1]+native(A[-1:],n)
    if type(A[0])==int:
        i=A[0]
        if i==-1:return fixed(n)
        p=fixed(i-1) if i>0 else omega_fixed(-i-2) if i<0 else ()
        return tower(product(p,p) if p else ONE,n)
    P=A[0]
    if not P[-1]:return ()
    B=P[:-1];C=P[-1][:-1]
    h,p=P[-1][-1]
    if h[-1]!=UNIT:
        x=depth_profile(A)[-1]
        a=()
        for d,v in x[:-1]:a=add(a,(v,))
        if x[-1][1]!=h[-1]:raise ValueError('wrong top exponent')
        r=add(a,native(h[-1:],n))
        if not r or (C and cmp(C[-1][0],r)>=0) or cmp(r,h)>=0:raise ValueError('not an inner cut')
        return forest(B+(C+((r,p),),))
    r=h[:-1]
    if r and (not C or C[-1][0]!=r):C+=((r,p),)
    U=tuple((a,q) for a,q in B[p] if cmp(a,r)>0)
    w=len(B)-p
    def move(Y,i):return tuple((a,q+i*w if q>=p else q) for a,q in Y)
    out=list(B)
    for i in range(n):
        out.append(move(C,i)+U)
        out.extend(move(Y,i+1) for Y in P[p+1:-1])
    return forest(tuple(out))

def matrix_fs(X,n):
    """Open even the last fixed atom as a two-column matrix, then take term n."""
    if type(n)!=int or n<0:raise ValueError(n)
    return native(X,n+int(bool(X) and type(X[-1])==int and X[-1]!=-1))

def left_product(P,X):
    """Multiply an arbitrary forest on the left by the principal P."""
    return tuple(product(P,(a,))[0] for a in X)

def scale_shift(P,X):
    """Index change for a frozen epsilon factor. Hypotheses in alignment.zh-CN.md."""
    if len(P)!=1 or len(X)!=1 or X==ONE:raise ValueError('missing factor')
    if P==ONE:return 0
    if log(P)!=P:raise ValueError('left factor is not epsilon')
    e,y=split(X[0])
    if e==UNIT or cmp((e,),P)>0:return 0
    if y:return int(y==lift(e,ONE))
    if literal(e)[-1]==((LOW,0),):return -1
    z=depth_profile(X)[-1]
    return -int(len(z)==1 and z[0][1]==OMEGA[0])

def legacy(A):
    """Ordinary recursive TBMS on the original range. No F_i allowed here."""
    if any(type(a)==int for a in A):raise ValueError('outside original TBMS')
    return tuple(tuple((d,legacy((v,))) for d,v in x) for x in depth_profile(A))

def legacy_inverse(B):
    cols=tuple(tuple((d,legacy_inverse(v)[0]) for d,v in x) for x in B)
    return from_profile(cols)

def text(A):
    """Index of an F token follows F. Directly juxtapose its full expansion in a forest."""
    def tag(a):
        if type(a)==int:return 'F'+str(a) if a>=0 else 'Fw'+('+'+str(-a-1) if a< -1 else '')
        if (a,)==OMEGA:return 'w'
        return show((a,))
    def show(X):
        return ''.join('('+','.join(str(d)+('' if v==UNIT else '^'+tag(v)) for d,v in x)+')'
                   for x in depth_profile(X))
    if len(A)==1 and type(A[0])==int:return tag(A[0])
    return show(A) or '0'

def parse(s):
    """Read the extended numerical matrix syntax. Validate with inverse before use."""
    s=''.join(s.split()).replace('，',',').replace('ω','w').replace('f','F')
    if s in ('','0','∅'):return ()
    if s=='w':return OMEGA
    if s=='Fw':return omega_fixed()
    if s.startswith('Fw+') and s[3:].isdecimal():return omega_fixed(int(s[3:]))
    if s.startswith('F') and s[1:].isdecimal():return fixed(int(s[1:]))
    p=0
    def peek():return s[p:p+1]
    def num():
        nonlocal p
        a=p
        while peek().isdecimal():p+=1
        if a==p:raise ValueError(('integer expected',p))
        return int(s[a:p])
    def take(ch):
        nonlocal p
        if peek()!=ch:raise ValueError(('expected '+ch,p))
        p+=1
    def expr():
        nonlocal p
        M=[]
        while peek()=='(':
            p+=1;col=[]
            while peek()!=')':
                if col:take(',')
                d=num();v=UNIT
                if peek()=='^':
                    p+=1
                    if peek()=='F':
                        p+=1
                        if peek()=='w':
                            p+=1;v=-1
                            if peek()=='+':p+=1;v-=num()
                        else:v=num()
                    elif peek()=='w':p+=1;v=OMEGA[0]
                    else:
                        V=expr()
                        if len(V)!=1:raise ValueError(('missing height atom',p))
                        v=V[0]
                col.append((d,v))
            p+=1
            M.append(tuple(col))
        if not M:raise ValueError(('expected a matrix',p))
        return from_profile(tuple(M))
    A=expr()
    if p!=len(s):raise ValueError(('unexpected input',p))
    return A

def from_text(s):
    return inverse(parse(s))

if __name__=='__main__':
    import sys
    for arg in sys.argv[1:] or ['1,4','1,4,7','1,4,7,11','1,4,7,10,16','1,4,8','1,4,8,13','()(1^F0)(1)(2)']:
        C=from_text(arg) if '(' in arg or arg.lower().startswith('f') else tuple(map(int,arg.split(','))) if arg!='0' else ()
        X=forward(C)
        if inverse(X)!=C or parse(text(X))!=X:raise AssertionError(arg)
        print(','.join(map(str,C)) or '0','<=>',text(X),flush=True)

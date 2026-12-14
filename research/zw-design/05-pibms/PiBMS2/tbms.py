"""Pi-BMS <-> default native Transfinite Bashicu matrix, on standard terms.
Assumptions and proofs: tbms.zh-CN.md. Python 3.10+, no packages.
Native expressions are tuples of columns. A column is a tuple of (depth, atom)
pairs, with an atom itself represented by a native expression. Zero = ().
Use tb_to_pi(parse_tb(s)) and show_tb(pi_to_tb(C)).
"""
from functools import lru_cache
from rule import child,prev,leaf,choices,fs,seed,key
from support import read,counts
from single import project,restore

ONE=((),)
OMEGA=((),((1,ONE),))
class LimitError(OverflowError):pass

@lru_cache(maxsize=256)
def T(i):
    if i<0:raise ValueError(i)
    return ((),((1,T(i-1)),)) if i else ONE

def atoms(A):
    """CNF as an ordered tuple of root components of a standard forest."""
    if A and A[0]:raise ValueError('forest must start with a root')
    parts=[]
    start=0
    for i in range(1,len(A)):
        if not A[i]:
            parts.append(A[start:i])
            start=i
    if A:parts.append(A[start:])
    return tuple(parts)

def join(parts):return tuple(x for P in parts for x in P)

def add(A,B):
    if not A or not B:return A or B
    f=atoms(B)[0]
    U=atoms(A)
    j=len(U)
    while j and U[j-1]<f:j-=1
    return join(U[:j])+B

def difference(A,B):
    """Atoms of the unique D with A + D = B for A <= B."""
    if A>B:raise ValueError('decreasing endpoints')
    u,v=atoms(A),atoms(B)
    j=0
    while j<min(len(u),len(v)) and u[j]==v[j]:j+=1
    return v[j:]

def encode(B,height):
    """Pass from Q parent bands to native numeric columns on the given rows."""
    rows=sorted({h for x in B for h,_ in x},key=key)
    ends=[()]+[height(h) for h in rows]
    if any(y<=x for x,y in zip(ends,ends[1:])):raise ValueError('bad endpoint order')
    lengths={h:i+1 for i,h in enumerate(rows)}
    M=[];depth=[]
    for x in B:
        V=[]
        for h,p in x:
            stop=lengths[h]
            V.extend(1+(depth[p][i] if i<len(depth[p]) else 0) for i in range(len(V),stop))
        depth.append(V)
        j=0;col=[]
        while j<len(V):
            k=j+1
            while k<len(V) and V[k]==V[j]:k+=1
            col.extend((V[j],d) for d in difference(ends[j],ends[k]))
            j=k
        M.append(tuple(col))
    return tuple(M)

@lru_cache(maxsize=16384)
def relative(i,path):
    """Endpoint in the i-th subtree of bare root (2), omitting its left offset."""
    if not path:return T(i+1)
    if i==0:
        if len(path)!=1:raise ValueError('child of a leaf')
        return ONE*(path[0]+1)
    # Y_(i-1) is the row tree here. The first index is shifted by one.
    R=[[choices(2,[],[],i-1)[-1]]]
    def value(A):return encode(project(A)[0],lambda h:relative(i-1,h[1:]))
    offset=()
    A=seed(-2)
    for r,j in enumerate(path):
        if len(A)<2:raise ValueError('child of a leaf')
        h=A[1][0][0]
        if len(A)==2 and not leaf(h,R):
            if j:offset=add(offset,value(((),((child(h,j-1),0),))))
            A=((),((child(h,j),0),))
            continue
        n=j+int(len(A)==2 and bool(prev(h)))
        if j:offset=add(offset,value(fs(A,n-1,R)))
        Y=fs(A,n,R)
        # Independent repetitions have equal child widths, only one copy
        # belongs to the child. Its left siblings have already been added.
        A=A[:-1] if n and not Y[len(A)-1] else Y
    return add(offset,value(A))

@lru_cache(maxsize=32768)
def endpoint(h):
    if not h:return ()
    if h==(0,):return ONE
    if h==(1,):return OMEGA
    if len(h)==2 and h[0]==1 and h[1]>0:return ONE*(1+h[1])
    if len(h)>1 and h[0]==2 and h[1]>0:
        return add(T(h[1]),relative(h[1],h[2:]))
    raise ValueError('row outside native TBMS')

def pi_to_tb(C):
    if C is None or tuple(C)>=(1,4):raise ValueError('expected a count below 1,4')
    A=read(tuple(C))
    return encode(project(A)[0],endpoint)

def show_tb(M):
    if not M:return '0'
    def entry(x):
        d,h=x
        return str(d)+('' if h==ONE else '^w' if h==OMEGA else '^'+show_tb(h))
    return ''.join('('+','.join(map(entry,col))+')' for col in M)

def parse_tb(s):
    """Read NER-style raw text. Only standard terms have a mathematical meaning."""
    s=''.join(s.split()).replace('，',',').replace('ω','w')
    if s in ('0','∅',''):return ()
    p=0
    def peek():return s[p:p+1]
    def require(ch):
        nonlocal p
        if peek()!=ch:raise ValueError(('expected '+ch,p))
        p+=1
    def expr():
        nonlocal p
        out=[]
        while peek()=='(':
            p+=1
            col=[]
            while peek()!=')':
                if col:require(',')
                a=p
                while peek().isdecimal():p+=1
                if p==a:raise ValueError(('expected depth',p))
                n=int(s[a:p])
                if n<=0:raise ValueError('a TBMS root is written ()')
                h=ONE
                if peek()=='^':
                    p+=1
                    if peek()=='w':p+=1;h=OMEGA
                    else:h=expr()
                    if not h:raise ValueError(('missing positive height',p))
                col.append((n,h))
            p+=1
            out.append(tuple(col))
        return tuple(out)
    M=expr()
    if p!=len(s):raise ValueError(('unexpected symbols',p))
    return M

def contours(M):
    """Return all cumulative heights and depths at their common breakpoints."""
    cols=[]
    for x in M:
        a=();Y=[]
        for d,v in x:
            if type(d)!=int or d<1 or not v or v[0] or any(not z for z in v[1:]):
                raise ValueError('non-atomic height')
            if Y and (d>Y[-1][1] or d==Y[-1][1] and v>Y[-1][2]):
                raise ValueError('noncanonical numeric column')
            a=add(a,v)
            Y.append((a,d,v))
        cols.append(Y)
    H=sorted({a for x in cols for a,d,v in x})
    return H,[[next((d for a,d,v in x if a>=h),0) for h in H] for x in cols]

def numeric_parents(M):
    """Find the parent from the previous row's ancestor chain by unit depth."""
    H,V=contours(M)
    P=[]
    for i,x in enumerate(V):
        y=[]
        for t,d in enumerate(x):
            if not d:break
            p=i-1 if t==0 else y[-1]
            while p>=0 and V[p][t]>=d:
                p=p-1 if not t else P[p][t-1]
            if p<0 or V[p][t]!=d-1:raise ValueError('missing same-row unit predecessor')
            y.append(p)
        P.append(y)
    return H,V,P

@lru_cache(maxsize=8192)
def locate(H):
    """Recover the outer address of any standard positive native height below mu."""
    if not H:return ()
    if H<=OMEGA:
        if H==OMEGA:return (1,)
        if H!=ONE*len(H):raise ValueError('non-finite term below omega')
        return (0,) if len(H)==1 else (1,len(H)-1)
    i=1
    while H>T(i+1):
        i+=1
        if i>240:raise LimitError('native nesting limit')
    h=(2,i)
    while endpoint(h)!=H:
        if endpoint(h)<H:raise ValueError('not a native height')
        lo=-1;hi=0
        while endpoint(h+(hi,))<H:
            lo=hi
            hi=hi*2+1
            if hi>8191:raise LimitError('sibling limit on inverse row search')
        while hi>lo+1:
            k=(lo+hi)//2
            if endpoint(h+(k,))>=H:hi=k
            else:lo=k
        h=h+(hi,)
        if len(h)>4096:raise LimitError('row address length limit')
    return h

def decode(M):
    H,V,P=numeric_parents(M)
    B=tuple(tuple((locate(H[t]),p) for t,p in enumerate(x)
                  if t+1==len(x) or p!=x[t+1]) for x in P)
    return B

def tb_to_pi(M):
    """Input a standard native term. Round trip checks refuse noncanonical matrices."""
    B=decode(M)
    if encode(B,endpoint)!=M:raise ValueError('not canonical')
    A=restore(B)
    C=counts(A)
    if read(C)!=A:raise ValueError('not a standard table')
    return C

def native_fs(M,n):
    """Native default FS via numeric profiles. See tbms.zh-CN.md for the assumptions."""
    if type(n)!=int or n<0:raise ValueError(n)
    if not M or not M[-1]:return M[:-1]
    d,h=M[-1][-1]
    if h!=ONE:
        x=native_fs(h,n)
        return M[:-1]+(M[-1][:-1]+tuple((d,z) for z in atoms(x)),)
    if not n:return M[:-1]
    H,V,P=numeric_parents(M)
    r=len(P[-1])-1
    p=P[-1][r]
    def above(j,t):
        while j>p and t<len(P[j]):j=P[j][t]
        return j==p
    delta=[V[-1][t]-V[p][t] for t in range(r)]
    out=list(M[:-1])
    for k in range(1,n+1):
        for j in range(p,len(M)-1):
            v=[d+(k*delta[t] if t<r and above(j,t) else 0) for t,d in enumerate(V[j])]
            col=[];a=0
            while a<len(v) and v[a]>0:
                b=a+1
                while b<len(v) and v[b]==v[a]:b+=1
                col.extend((v[a],t) for t in difference(H[a-1] if a else (),H[b-1]))
                a=b
            out.append(tuple(col))
    return tuple(out)

if __name__=='__main__':
    import sys
    for s in sys.argv[1:] or ['1,3','1,3,4','1,3,2,3','1,3,6','1,3,5,8,12','1,3,6,9,12','()(1^w)']:
        if '(' in s:
            M=parse_tb(s);C=tb_to_pi(M)
        else:
            C=tuple(map(int,s.split(','))) if s!='0' else ()
            M=pi_to_tb(C)
        print(','.join(map(str,C)) or '0','<=>',show_tb(M),flush=True)
        if tb_to_pi(M)!=C or pi_to_tb(C)!=M or parse_tb(show_tb(M))!=M:raise AssertionError(s)

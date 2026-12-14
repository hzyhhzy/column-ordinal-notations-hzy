"""Two-way translation between *standard* finite-row Pi-BMS and ordinary BMS.
Python 3.10+, no packages.  See bridge.zh-CN.md.
Use the two top-level interfaces pi_to_bms(C) and bms_to_pi(M).
They take tuples of counts and tuples of numeric columns respectively.
A pure zero column is (), allowed trailing zeros are silently trimmed.
Internally a dense parent column contains one zero-based index per positive row.
"""
import re
from support import read

def dense(A):
    """Expand the endpoint notation for a standard Pi-BMS table below lambda."""
    if A is None:raise ValueError('expected a finite-row term below 1,3')
    out=[]
    for col in A:
        x=[]
        for h,p in col:
            if h==(0,):height=1
            elif len(h)==2 and h[0]==1:height=h[1]+1
            else:raise ValueError('expected a finite-row term below 1,3')
            x.extend([p]*(height-len(x)))
        out.append(tuple(x))
    return tuple(out)

def sparse(A):
    """Back to Pi-BMS bands, without a standardness check."""
    return tuple(tuple(((1,t) if t else (0,),p)
            for t,p in enumerate(X) if t+1==len(X) or p!=X[t+1]) for X in A)

def shorten_bms(A):
    """F, using dense parents. Also return the original indices that survive."""
    used={p for X in A for p in X}
    keep=[]
    for i in range(len(A)-1,-1,-1):
        if keep and i not in used:
            x,y=A[i],A[keep[-1]]
            if x==y[:len(x)] and (len(x)<len(y) or keep[-1] in used):continue
        keep.append(i)
    keep.reverse()
    renumber={v:i for i,v in enumerate(keep)}
    B=tuple(tuple(renumber[p] for p in A[v]) for v in keep)
    return B,tuple(keep)

def extra(B,i):
    """How many truncations to insert before original column i."""
    x=B[i]
    for j,p in enumerate(x):
        if p!=i-1:return j
    full=i+1<len(B) and B[i+1] and B[i+1][0]==i
    return len(x)-(1 if x and not full else 0)

def expand_bms(B):
    """E, dense version for already standard ordinary BMS parents."""
    out=[]
    ids=[]
    for i,x in enumerate(B):
        for t in range(1,extra(B,i)+1):out.append((ids[-1],)*t)
        ids.append(len(out))
        out.append(tuple(ids[p] for p in x))
    return tuple(out)

def fees(B):
    """At each column and lower row t, cost of stripping down to t."""
    out=[]
    for x in B:
        c=[0]*(1+len(x))
        for t in range(len(x)-1,-1,-1):
            d=out[x[t]]
            c[t]=1+c[t+1]+(d[t] if t<len(d) else 0)
        out.append(c)
    return out

def cc(B):
    """The *ordinary* countdown digits, one per input column."""
    return tuple(c[0]+1 for c in fees(B))

def pi_word(B):
    """Counts of E(B), directly, linear many integer additions."""
    D=fees(B)
    out=[]
    for i,c in enumerate(D):
        a=1
        for t in range(extra(B,i)):
            a+=c[t]-c[t+1]
            out.append(a)
        out.append(c[0]+1)
    return tuple(out)

def bms_fs(B,n):
    """Ordinary expansion on dense parent tables."""
    if type(n)!=int or n<0:raise ValueError(n)
    out=list(B[:-1])
    if not n or not B or not B[-1]:return tuple(out)
    y=B[-1];p=y[-1];r=len(y)-1
    w=len(out)-p
    seam=y[:-1]+B[p][r:]
    def move(X,k):return tuple(q+k*w if q>=p else q for q in X)
    for j in range(1,n+1):
        out.append(move(seam,j-1))
        out.extend(move(x,j) for x in B[p+1:-1])
    return tuple(out)

def projected_child(B,n):
    """Exact F(E(B)[n]) computed on the ordinary side only."""
    Y=bms_fs(B,n)
    if not B or not B[-1]:return Y
    x=B[-1];p=x[-1]
    if len(x)==1 and p==len(B)-2 and B[p] and all(q==p-1 for q in B[p]):
        return bms_fs(B,n+1)
    t=extra(B,len(B)-1)
    return Y+((len(Y)-1,)*t,) if t else Y

def bms_read(C):
    """Ordinary standard table with the given countdown, or ValueError."""
    if not C:return ()
    if C[0]!=1 or any(type(i)!=int or i<1 for i in C):raise ValueError(C)
    if len(C)==1:return ((),)
    B=((),(0,)*C[1])
    for j in range(1,len(C)):
        if j>=len(B):raise ValueError('no continuation')
        c=cc(B[:j+1])[-1]
        if c<C[j]:raise ValueError('digit too high')
        for t in range(c-C[j],0,-1):
            x=B[j]
            w=j-x[-1]
            n=1 if t>1 else 1+(len(C)-1-j)//w
            B=bms_fs(B[:j+1],n)[:len(C)]
    return B

def numeric(B):
    """Row depths on a dense parent table."""
    out=[]
    for x in B:
        out.append(tuple(1+(out[p][t] if t<len(out[p]) else 0) for t,p in enumerate(x)))
    return tuple(out)

def clean(M):
    out=[]
    for x in M:
        x=list(x)
        if any(type(d)!=int or d<0 for d in x):raise ValueError(x)
        while x and not x[-1]:x.pop()
        if 0 in x:raise ValueError('a zero below a positive cell')
        out.append(tuple(x))
    return tuple(out)

def recover(M):
    """Native numeric parent search. Test unit increments explicitly."""
    out=[]
    for j,x in enumerate(M):
        row=[]
        q=j-1
        for t,d in enumerate(x):
            while q>=0 and len(M[q])>t and M[q][t]>=d:
                q=q-1 if not t else out[q][t-1]
            if q<0 or (M[q][t] if t<len(M[q]) else 0)!=d-1:
                raise ValueError('no unit predecessor in numeric matrix')
            row.append(q)
        out.append(tuple(row))
    return tuple(out)

def pi_to_bms(C):
    C=tuple(C)
    if C>=(1,3):raise ValueError('expected a count below 1,3')
    B,k=shorten_bms(dense(read(C)))
    return numeric(B)

def bms_to_pi(M):
    B=recover(clean(M))
    if bms_read(cc(B))!=B:raise ValueError('not a standard BMS word')
    return pi_word(B)

def parse_matrix(s):
    """Use (0)(1,1)(2,1) or ()(1,1)(2,1). The empty matrix is '0'."""
    s=re.sub(r'\s+','',s.replace('，',','))
    if s=='0':return ()
    if not re.fullmatch(r'(?:\((?:[0-9]+(?:,[0-9]+)*)?\))+',s):raise ValueError(s)
    return clean(tuple(tuple(map(int,x.split(','))) if x else () for x in re.findall(r'\(([^()]*)\)',s)))

def show(M):
    return ''.join('('+(','.join(map(str,x)) or '0')+')' for x in M) or '0'

if __name__=='__main__':
    import sys
    for s in sys.argv[1:] or ['1,2,2,3','1,2,3,3,4,5,6,7','(0)(1,1)(2,1)']:
        if '(' in s:
            M=parse_matrix(s);C=bms_to_pi(M)
        else:
            C=tuple(map(int,s.split(','))) if s!='0' else ()
            M=pi_to_bms(C)
        if bms_to_pi(M)!=C or pi_to_bms(C)!=M:raise AssertionError(s)
        print((','.join(map(str,C)) or '0')+'  <=>  '+show(M))

"""An equivalent column-local code. Every row ID is an earlier column.
Flat column = (address instruction, tuple of (row ID, parent column)).
instruction  ()       no new address
             (g,)     introduce a bare root
             (k,d)    next sibling of row k, then d zero children.
Most recent new endpoint, if any, is named by the current column number.
Only standard tables from rule.py are assumed.
"""
from rule import child,key
from support import read,counts

def pack(A):
    if A is None:return None
    ids={}
    B=[]
    for i,Y in enumerate(A):
        code=()
        if Y:
            h=Y[-1][0]
            if h not in ids:
                if len(h)==1:code=h
                else:
                    k=len(h)-1
                    while not h[k]:k-=1
                    q=child(h[:k],h[k]-1)
                    code=ids[q],len(h)-k-1
                ids[h]=i
        B.append((code,tuple((ids[h],p) for h,p in Y)))
    return tuple(B)

def unpack(B):
    if B is None:return None
    rows={}
    A=[]
    for i,(code,Y) in enumerate(B):
        if len(code)==1:
            if type(code[0])!=int or code[0]<0:raise ValueError(code)
            rows[i]=tuple(code)
        elif len(code)==2:
            k,d=code
            if type(d)!=int or d<0 or k not in rows:raise ValueError(code)
            z=rows[k]
            q=(z[0]+1,1) if len(z)==1 else z[:-1]+(z[-1]+1,)
            rows[i]=q+(0,)*d
        elif code:raise ValueError(code)
        if code and (not Y or Y[-1][0]!=i):raise ValueError((i,Y))
        if any(a not in rows or type(p)!=int or not 0<=p<i for a,p in Y):
            raise ValueError(Y)
        X=tuple((rows[a],p) for a,p in Y)
        if any(key(x[0])>=key(y[0]) for x,y in zip(X,X[1:])):raise ValueError(X)
        A.append(X)
    return tuple(A)

def parse_standard(B):
    """Check canonical form and reachability as well."""
    A=unpack(B)
    if pack(A)!=B or read(counts(A))!=A:raise ValueError('not canonical')
    return A

def shorten(A):
    """Return an equiranked auxiliary parent table and surviving original indices.
    The result is generally NOT a standard count word. See rank.zh-CN.md, 4.1.
    """
    if A is None:return None,()
    refs={p for Y in A for h,p in Y}
    keep=[]
    for i in range(len(A)-1,-1,-1):
        x=A[i]
        if x and i not in refs and keep:
            y=A[keep[-1]]
            if (y and x[:-1]==y[:-1] and x[-1][1]==y[-1][1]
                    and key(x[-1][0])<key(y[-1][0])):continue
        keep.append(i)
    keep.reverse()
    f={v:i for i,v in enumerate(keep)}
    B=tuple(tuple((h,f[p]) for h,p in A[i]) for i in keep)
    return B,tuple(keep)

if __name__=='__main__':
    import sys
    from support import view
    A=read(tuple(map(int,sys.argv[1].split(','))) if len(sys.argv)>1 else (1,4,7,11,16))
    B=pack(A)
    print(view(A))
    for i,(code,Y) in enumerate(B):print(i,code,Y)
    if parse_standard(B)!=A:raise RuntimeError()
    print('shorter table and retained indices',shorten(A))

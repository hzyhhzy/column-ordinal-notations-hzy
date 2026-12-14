"""A bounded path down from any standard X to any smaller standard target."""
from support import fs,read,words,view,counts,records

def cap(m):
    return max(2*m,m+5)

def maximum(C):
    m=0
    for i,c in enumerate(C):
        if i>=2:assert c<=cap(m),C
        m=max(m,c)
    return m

def bound(X,Y):
    a,b=counts(X),counts(Y)
    if len(b)<=1:return 0
    m=max(1,b[1])
    p=a[1]-b[1]
    for y in b[2:]:
        p+=cap(m)-y
        m=max(m,y)
    return p+len(b)-2

def least(U,B):
    """For U[:-1] < B < U, find the least n with U[n] >= B."""
    assert U[-1]!=(0,())
    L=len(fs(U,1))
    stride=len(fs(U,2))-L
    lo,hi=1,1+max(0,(len(B)-L+stride-1)//stride)
    while lo<hi:
        m=(lo+hi)//2
        if counts(fs(U,m))>=B:hi=m
        else:lo=m+1
    return lo

def path(X,Y):
    B=counts(Y)
    if X is None or Y is None or counts(X)<B:raise ValueError('Need finite X >= Y.')
    b=bound(X,Y)
    w=len(B)
    h=max(len(X),2*w-1,w+3)
    P=0
    while counts(X)>B:
        n=0 if counts(X[:-1])>=B else least(X,B)
        if n:
            m=len(fs(X,n-1))
            assert counts(fs(X,n-1))==B[:m] and m<w
            assert n<=w-len(X)+1
        X=fs(X,n)
        P+=n
        maximum(counts(X))
        assert P<=b and len(X)<=h and counts(X)>=B
        yield n
    assert records(X)==records(Y)

def check(w=6,d=3):
    total=bmax=pathmax=0
    start=fs(None,d)
    for Y in words(w,d):
        maximum(counts(Y))
        z=list(path(start,Y))
        pathmax=max(pathmax,len(z))
        bmax=max(bmax,sum(z))
        total+=1
    print('paths from S'+str(d),'width',w,'checked',total,'max positive cost',bmax,'max edges',pathmax)

if __name__=='__main__':
    import sys
    args=sys.argv[1:]
    if len(args)==2 and ',' in args[0]:
        X,Y=(read(tuple(map(int,x.split(',')))) for x in args)
        p=list(path(X,Y))
        print(view(X),'=>',view(Y))
        print(''.join('['+str(n)+']' for n in p))
        print('positive cost',sum(p),'bound',bound(X,Y),'deletions',p.count(0))
    else: check(*map(int,args))

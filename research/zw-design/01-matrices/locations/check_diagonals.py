"""Small, deterministic checks for the ordinary parent-array arguments.
All cuts use the full-block convention. Slicing means repeated [0].
No long descent is performed. Python 3.10+, standard library only.
"""
from itertools import product
from time import monotonic

def step(B,n):
    if not B or not B[-1] or not n:
        return B[:-1]
    x=len(B)-1
    X=B[-1]
    r,p=len(X)-1,X[-1]
    span=x-p
    assert n<=8 and x+n*span<=16000
    def shift(a,j):
        return a+j*span if a>=p else a
    out=list(B[:-1])
    for j in range(1,n+1):
        out.append(tuple(shift(a,j-1) for a in X[:r])+B[p][r:])
        for node in B[p+1:x]:
            out.append(tuple(shift(a,j) for a in node))
    return tuple(out)


def diag(h,s):
    return ((),)+tuple((i,)*h for i in range(s))


def labelled(B,h):
    labels=[0]*len(B)
    ends=list(range(len(B)))
    for i,child in enumerate(B):
        if len(child)==h:
            ends[child[h-1]]=i
    for p,i in enumerate(ends):
        for j in range(p+1,i+1):
            labels[j]=max(labels[j],labels[p]+1)
    return labels


def reaches(A,i,r,p):
    while i>p and len(A[i])>r:
        i=A[i][r]
    return i==p


def witness(B,A,f):
    assert len(f)==len(B) and (not f or 0<=f[0]<=f[-1]<len(A))
    for i,col in enumerate(B):
        if i: assert f[i-1]<f[i]
        for r,p in enumerate(col):
            assert reaches(A,f[i],r,f[p]), (B,f,i,r,p)


def start(B,h):
    e=labelled(B,h)
    N=len(B)+1
    D=max(e)
    A=diag(h,D+1)
    size=1
    for i in range(D,-1,-1):
        assert A[-1][h-1]==i
        A=step(A,N)
        size*=N
        A=A[:i+size+(i>0)]
        size+=1
    for j,col in enumerate(A):
        assert not j or col[:h-1]==(j-1,)*(h-1)
    f=[]
    d=[]
    for j,col in enumerate(A):
        depth=d[col[-1]]+1 if len(col)==h else 0
        d.append(depth)
        if len(f)<len(B) and depth==e[len(f)]:f.append(j)
    A=A[:f[-1]+1]
    witness(B,A,f)
    return A,f


def simulate(B,A,f,n):
    witness(B,A,f)
    assert f[-1]==len(A)-1
    if not n or not B[-1]:
        target=A[:f[-2]+1] if len(f)>1 else ()
        witness(B[:-1],target,f[:-1])
        return B[:-1],target,f[:-1]
    p=B[-1][-1]
    r=len(B[-1])-1
    j=0
    while len(A[-1])!=r+1 or A[-1][-1]!=f[p]:
        assert len(A[-1])>=r+1 and j<5000
        A=step(A,1)[:len(A)]
        j+=1
    span=f[-1]-f[p]
    g=f[:-1]+[i+k*span for k in range(1,n+1) for i in f[p:-1]]
    target=step(A,n)[:g[-1]+1]
    Y=step(B,n)
    witness(Y,target,g)
    return Y,target,g


def all_words(h,w):
    def cols(i):
        return [P for r in range(h+1) for P in product(range(i),repeat=r)]
    return product(*(cols(i) for i in range(w)))


def attach(U,Z,p):
    return U+tuple(tuple(j+len(U) for j in P) if P else (p,) for P in Z)


def concat(Y,n):
    return tuple(tuple(x+j*len(Y) for x in P) for j in range(n) for P in Y)


def identities(deadline):
    tested=0
    for n in range(6):
        B=step(diag(2,2),n)
        assert step(step(diag(2,2),n+1),1)==attach(B,B,len(B)-1)
    for w in range(1,5):
        for B in all_words(2,w):
            if monotonic()>deadline:raise TimeoutError('identities')
            if all(B[1:]):
                K=B
                for j in range(4):
                    assert step(B+((0,0),),j)==K
                    K=attach(B,K,0)
                    tested+=1
            F=diag(2,2)
            for n in range(3):
                if B[-1]:
                    for p in range(len(F)):
                        assert step(attach(F,B,p),n)==attach(F,step(B,n),p)
                        tested+=1
                else:
                    assert step(attach(F,B,0),n)==concat(attach(F,B[:-1],0),n+1)
                    tested+=1
    return tested


def check(seconds=25):
    deadline=monotonic()+seconds
    visits=edges=0
    for h,w in [(1,5),(2,4),(3,4)]:
        for B in all_words(h,w):
            if monotonic()>deadline:raise TimeoutError((visits,edges))
            A,f=start(B,h)
            visits+=1
            for n in range(3):
                X,Y,g=simulate(B,A,f,n)
                edges+=1
                for k in range(3):
                    simulate(X,Y,g,k)
                    edges+=1
    print("tables",visits,"edges",edges,"identities",identities(deadline))

if __name__=="__main__":
    check()

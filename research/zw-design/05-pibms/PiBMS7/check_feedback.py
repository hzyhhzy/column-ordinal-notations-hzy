"""Closed formulas vs actual table steps and the independent Cantor evaluator."""
import sys,hashlib
from collections import Counter
from rule import step,child,key
from support import index_batch,counts,fs,read,view,index_zero
import indices as u
import recursive as q
if not __debug__:raise RuntimeError('run without -O')
full='--full' in sys.argv
stats=Counter()
H=hashlib.sha256()
N=10 if full else 5
J=7 if full else 3
W1=u.plus(u.W,u.ONE)
def tower(x,m):
    for _ in range(m):x=u.exp(x)
    return x

def mother(X):
    a=u.from_cnf(X)
    h=u.address(a)
    A=u.code(h)
    c=counts(A)
    assert u.cnf(a)==X and read(c)==A and q.image(A)==q.fixed(a)
    assert u.limit(a)
    stats['mothers']+=1
    return h,A

def point(M,n,X,more=False):
    h,A=M
    v=child(h,n-1)
    Y=u.cnf_path(v)
    assert Y==X,(h,n,u.show_cnf(X),u.show_cnf(Y))
    B=fs(A,n)
    assert B==u.code(v)
    stats['first terms']+=1
    if more or n==1 or n==N:
        c=counts(B)
        assert read(c)==B and q.image(B)==q.fixed(u.at(v))
        assert u.address(u.from_cnf(X))==v
        stats['inversions']+=1
    H.update(str((v,u.show_cnf(Y))).encode('ascii'))
    return v,B

def first():
    E=mother(u.END)
    B=mother(u.eps())
    print('top and first',view(E[1]),view(B[1]),flush=True)
    for n in range(1,N+1):
        point(E,n,u.exp(W1) if n==1 else u.eps(n-1),True)
        point(B,n,tower(W1,2 if n==1 else n+2),True)
    for k in range(1,J+1):
        P=mother(u.eps(k))
        q0=u.exp(W1) if k==1 else u.eps(k-1)
        for n in range(1,N+1):
            point(P,n,u.times(q0,2) if n==1 else u.eps(k-1,n-2+(k>1)),True)
        for l in range(J):
            z=u.eps(k-1,l)
            M=mother(u.eps(k-1,l+1))
            for n in range(1,N+1):
                point(M,n,tower(u.times(z,2),1 if n==1 else n+1),n==5)
        print('block',k,view(P[1]),flush=True)

def second():
    for a,b in [(0,0),(0,1),(0,2),(1,0),(2,0),(3,2)]:
        X=u.eps(a,b)
        M=mother(u.eps(a,b+1))
        for n in range(2,(10 if full else 6)):
            v,B=point(M,n,tower(u.times(X,2),n+1))
            for m in range(2,(9 if full else 6)):
                if b:t=tower(u.times(u.eps(a,b-1),2),m)
                elif not a:t=tower(W1,m+1)
                else:t=u.eps(a-1,m-2+(a>1))
                expect=tower(u.plus(X,t),n+1)
                Z=fs(B,m)
                h=child(v,m-1)
                got=u.cnf_path(h)
                assert got==expect and u.code(h)==Z,(a,b,n,m,u.show_cnf(expect),u.show_cnf(got))
                if n==m==5:print('composition',view(M[1]),view(Z),u.show_cnf(got),flush=True)
                H.update(str((a,b,n,m,h,u.show_cnf(got))).encode('ascii'))
                stats['composition']+=1

def consistency():
    # Distinguish direct response, empty and single result, no feed, high feed.
    tests=[(2,), (3,), (4,1), (4,1,0), (4,1,1), (4,1,2)]
    paths=[(g,) for g in range(3,9 if full else 6)]
    while paths:
        h=paths.pop()
        if not index_zero(h):continue
        S=index_batch(h)
        if type(S[-1])==tuple and S[-1][0]==3:tests.append(h)
        if len(h)<(9 if full else 6) and sum(h[1:])<=(4 if full else 2):
            paths.extend(child(h,j) for j in range(int(len(h)==1),3))
    for h in tests:
        S=index_batch(h);x=S[-1]
        if type(x)==list or x[0]!=3:continue
        old=step(step([x],0),0) is not None
        for j in range(4):
            prev=step([x],j)[0]
            y=step([x],j+1)[0]
            assert step([y],0)==[prev]
            block=step([y],1)
            assert len(block)==1+old
            if old:
                # A high recipient returns a grown record using the copied latest low line.
                # A fallback follows the nearest low source instead.
                active=False
                for (g,V,W),s,f in y[2][:-1]:
                    if g>2 and (s>=2 or s<3 and any(v>0 and y[1][f[k]]>0 for k,v in enumerate(V))):
                        active=True
                if active:
                    assert len(block[1])>=1 and type(block[1][-1])==tuple
                    r=block[1][-1]
                    assert r[2][-1][0]==prev and r[2][-1][1]
                    stats['feed']+=1
                else:
                    t=step([prev],1)
                    assert t and block[1][-len(t):]==t
                    stats['fallback']+=1
            else:stats['silent']+=1

if __name__=='__main__':
    first()
    second()
    consistency()
    print(dict(stats))
    print(H.hexdigest())

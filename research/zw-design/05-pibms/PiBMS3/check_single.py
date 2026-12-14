"""Verify the projection at arbitrary heights. python -B check_single.py [--full]"""
import hashlib,json,sys
from collections import Counter
from support import gen,fs,walk,counts
from rule import key
from support import end as leaf
from bridge import shorten_bms,dense
from single import project,restore,restore_path,compare,qfs,lift_step,from_q_prefix,allowed,isprefix
from flat import shorten

if not __debug__:raise RuntimeError('Run without -O')
full='--full' in sys.argv
w=7 if full else 5
Z=Counter()
H=hashlib.sha256()

def invariant(A,B,k):
    Z['inspections']+=1
    used={p for X in A for h,p in X}
    assert used<=set(k)
    for i,j in enumerate(k):
        start=0 if not i else k[i-1]+1
        if start==j:continue
        x=A[j]
        T=set(allowed(x))
        last=()
        for m in range(start,j):
            y=A[m]
            h=y[-1][0]
            assert isprefix(y,x) and key(h)>key(last) and h in T,(A,B,k)
            if y==x:assert j+1<len(A) and A[j+1][0][1]==j
            last=h
        assert j-start<=len(T)
    assert project(B)[0]==B
    assert project(shorten(A)[0])[0]==B
    for j in range(len(B)+1):
        assert project(from_q_prefix(A,k,j))[0]==B[:j]
    assert restore(B)==A,(A,B,k)
    if counts(A)<(1,3):assert shorten_bms(dense(A))==(dense(B),k)

def verify(A,deep):
    B,k=project(A)
    assert restore(B)==A
    if deep:invariant(A,B,k)
    if len(A)<=5 and deep:assert restore_path(B)==A
    H.update(json.dumps([B,k],separators=(',',':')).encode('ascii')+b'\n')
    for n in (0,1,2,5):
        X=fs(A,n);Y,h=project(X)
        L=qfs(B,n);R=qfs(B,n+1)
        assert compare(Y,B)<0 and compare(L,Y)<=0 and compare(Y,R)<=0
        assert Y[:len(L)]==L and len(Y)<=len(L)+1
        hot=bool(A[-1] and not leaf(A[-1][-1][0]) and n)
        if hot:assert L==Y
        if L==Y:Z['exact positive limit' if hot else 'exact elsewhere']+=1
        else:
            if Y[-1]==L[-1]:Z['duplicate']+=1
            else:
                assert isprefix(Y[-1],R[len(L)]),(A,B,n,Y,L,R)
                Z['cut']+=1
            if R==Y:Z['right equality']+=1
        if deep:
            assert from_q_prefix(X,h,len(L))==lift_step(A,n)
            assert project(lift_step(A,n))[0]==L
            if n==2:invariant(X,Y,h)
    return B

prev=None
prevC=None
for i,A in enumerate(gen(w,5),1):
    B=verify(A,i%89==1 or len(A)<=4)
    C=counts(A)
    if prev is not None:
        assert (1 if C>prevC else -1)==compare(B,prev)
    prev,prevC=B,C
    if not i%25000:print('checked',i,flush=True)
Z['census']=i
for p in [(4,)*12,(5,)+(4,)*10,(4,)+(2,)*17,(6,)+(2,)*12,(5,)*9,(4,)+(3,)*12,
          (9,4,2,3,1,3,2,2,5,3),(2,5,2,3,2,1,2),(3,5,2,4,1,3,5,3,1,4)]:
    verify(walk(p),True)
    Z['special paths']+=1
print(dict(Z),flush=True)
print(H.hexdigest())
for C in [(1,5,5,8,13,20,5,8,13,20),(1,5,5,7,11,4,9)]:
    from support import read
    X=read(C)
    B,_=project(X)
    assert X==restore(B)==restore_path(B)
print('direct inverse and crossing-parent cases passed',flush=True)

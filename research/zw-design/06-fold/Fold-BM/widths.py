"""Directly construct P(M+1). Pass --jsonl for a large-count bridge to rows.cjs."""
import sys
import json
from bisect import bisect_right
from functools import cache
from fold_bm import seed, tag, fs, counts, rise, parts

def x(a,k):
    h=tag(a+1)
    for j in range(k-1):
        h=a,seed(h)
    return h

def build(a,target):
    A=seed(tag(a+2))
    while True:
        r=A[-1][-1][1]
        if r==target: return A
        assert r>target
        i=1
        while True:
            B=fs(A,i)
            if B[-1] and B[-1][-1][1]>=target: break
            i+=1
        assert all(p==len(B)-2 for p,_ in B[-1])
        assert all(not C or C[-1][1]<target for C in B[:-1])
        assert B[-1][-1][1]<r
        A=B

def digits(A):
    # Compare an argument only with prefixes of actual row endpoints.
    ends=sorted({r[:n] for C in A for _,r in C for n in range(1,len(r)+1)}|{()})
    def f(i,t):
        return v(i,bisect_right(ends,t)-1)
    @cache
    def v(i,j):
        t=ends[j]
        s=1
        for p,r in A[i]:
            if r>t:
                h=r[-1]
                s+=f(p,t)
                while h!=tag(0):
                    h=parts(h,1)[0]
                    s+=f(p,rise(t,h))
                t=r
        return s
    return tuple(f(i,()) for i in range(len(A)))

def wire(x):
    return x if x<2**53 else str(x)

def main():
    emit='--jsonl' in sys.argv
    for a in range(4):
        for k in range(2,10 if not a else 5):
            H=(x(a,k),)
            P=build(a,H)
            assert len(P)==k+1
            r=counts(seed(x(a,k-1)))[1]
            assert r==(3*(k-1) if not a else a+3+(k-2)*(a+4))
            G=build(a,H+(tag(0),))
            assert len(G)==k+4+(r-1)**2
            print('grade',a,'k',k,'widths',len(P),len(G),file=sys.stderr,flush=True)
            if (a==0 and k<=6) or (a>0 and k==2):
                c=digits(G)
                if a==0 and k==2: assert counts(G)==c
                if emit: print(json.dumps([a,k,list(map(wire,c)),G]),flush=True)
    print('All widths passed.',file=sys.stderr)

if __name__=='__main__': main()

"""Probe negative indices inside row exponents as well as exposed count paths.
Usage: python -B -S packets.py [observations.jsonl]
"""
import json,sys
from collections import Counter
from fold_p2 import O,root,fs,joins
from reader import counts,decode,same

s=Counter()
def path(a,u):
    A=fs(None,a)
    for k in u: A=fs(A,k)
    return A

def limits(A):
    assert not A or all(v>0 for v in counts(A))
    B=fs(A,1)
    assert counts(B)<counts(A)
    assert same(fs(A,2)[:len(B)],B)
    s['descents']+=1

def payload(A,j):
    p,_,h,(g,E)=A[-1][0]
    assert h==-j-1
    limits(A)
    B=fs(A,2)
    assert B[len(A)-1]==root(p)
    D=[] if g else list(joins(E))
    if D:
        s['internal']+=1
        suffix=B[len(A):]
        assert len(suffix)==2*len(D)
        for C,d in zip(suffix,D*2):
            assert C[0][0]==p and C[0][2]==h and same(C[0][3],d)
    else:
        s['positive' if g else 'terminal']+=1
        w=j if g else 2*j
        assert len(B)==len(A)+2*w
        if not g:
            for t in range(2*j):
                assert B[len(A)+2*t+1][0][0]==len(A)+2*t
    return counts(B)

def run(file):
    examples=[(4,[2,3]),(4,[2,5]),(4,[3,2,1]),(4,[3,4,1]),(5,[2,2,3,1]),
              (5,[2,2,4,1]),(5,[2,2,5,1]),(5,[2,2,4,3]),(6,[2,1,2,4,1])]
    for a,u in examples:
        A=path(a,u)
        c=counts(A)
        assert same(A,decode(c))
        H=fs(A,1)
        assert counts(H)==c[:-1]+(1,8)
        for _ in range(2): H=fs(H,1)
        W=H[-1][0][1][-1]
        R=W[-1][0]
        assert len(W)==3 and R[2]==-1 and R[3][0]==0
        n=len(tuple(joins(R[3][1])))
        assert n>0
        limits(W)
        K=fs(W,2)
        assert len(K)==len(W)+2*n
        inner=[payload(K[:len(W)+t+1],1+t//n) for t in range(2*n)]
        out=[]
        for k in [1,2,3,4,6]:
            B=fs(H,k)
            d=counts(B)
            assert same(B,decode(d))
            out.append([k,d])
            s['outer']+=1
        s['examples']+=1
        if file: print(json.dumps(dict(a=a,u=u,c=c,m=n,inner=inner,fs=out)),file=file)
    for k in ['positive','terminal','internal']: assert s[k]>0
    print(dict(s))
if __name__=='__main__':
    if len(sys.argv)>1:
        with open(sys.argv[1],'w',encoding='utf-8') as f: run(f)
    else: run(None)

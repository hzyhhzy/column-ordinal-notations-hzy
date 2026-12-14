"""Exhaust all positive-index limit parents in ZW-Psi, including TOP.
No search cutoff. Inputs are valid standard count words, one per command.
"""
from support import counts,fs,read,view

def parents(X):
    if not X: return
    C=counts(X)
    if len(C)==2 and C[1]>=3 and C[1]%2:
        yield C[1]//2,None
    for j,c in enumerate(C):
        try: U=read(C[:j]+(c+1,))
        except ValueError: continue
        # At this position U has a limit leaf. Positive lengths are affine.
        m=len(fs(U,1))
        if len(X)<m: continue
        k=len(fs(U,2))-m
        assert k>0
        q,r=divmod(len(X)-m,k)
        if not r and counts(fs(U,q+1))==C:
            yield q+1,U

if __name__=='__main__':
    import sys
    C=tuple(map(int,sys.argv[1].strip().split(','))) if len(sys.argv)>1 else (
        1,5,6,7,6,8,9,10,11,12,15,17,17,18,20,20,21,20,22,23,24,25,26,28,29,30,32,34)
    X=read(C)
    print('target',view(X))
    matches=list(parents(X))
    for n,U in matches: print(view(U)+'['+str(n)+']')
    print('positive-index limit parents',len(matches))

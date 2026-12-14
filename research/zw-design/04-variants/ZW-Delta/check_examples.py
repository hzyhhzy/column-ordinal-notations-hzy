"""Checks of the example paths, the sharp cutoff, and the two BMS copy conventions."""
from zw_delta import fs, key
from check_delta import via
from functools import lru_cache

def bm(A,n,frozen):
    # Keep trailing zero coordinates, so (0,0,0) and (0,0) use the same test.
    @lru_cache(None)
    def parent(x,r):
        value=A[x][r]
        while x>=0:
            p=parent(x,r-1) if r else x-1
            if p<0 or A[p][r]<value:return p
            x=p
        return -1
    def asc(i,r):
        while i>root:i=parent(i,r)
        return i==root
    z=len(A)-1
    top=max((j for j,c in enumerate(A[z]) if c),default=-1)
    B=list(A[:-1])
    if top<0 or not n:return B
    root=parent(z,top)
    assert root>=0
    for t in range(1,n+1):
        for i in range(root,z):
            B.append(tuple(v+((1 if frozen else t)*(A[z][r]-A[root][r])
                       if r<top and asc(i,r) else 0) for r,v in enumerate(A[i])))
    return B

def lifted(B,k): return [(x+k,y,z) for x,y,z in B]

def run():
    S=[(0,0,0),(1,1,1)]
    def C(m):return [(0,0,0)]+[(1,1,0)]*m
    for frozen in [False,True]:
        for m in range(1,9):
            a=S
            for i in ([m] if frozen else [2,1,1,0,m-1]): a=bm(a,i,frozen)
            assert a==C(m)
            for n in range(8):
                b=bm(a,n,frozen)
                assert b==sum((lifted(C(m-1),min(j,1) if frozen else j)
                               for j in range(n+1)),[])
    for n in range(2,51):
        a=via(5,n)
        assert len(a)==n+4
        u=fs(a,n+1)[-1][1][-1]
        v=fs(a,n+2)[-1][1][-1]
        assert u[1]==n-2 and v[1]==2*n-2
    for n,c,w in [(8,9,25),(9,9,28),(10,3,22),(11,11,35)]:
        a=via(4,n,9,1,1,*([0]*8))
        assert key(a)[1][-1]==c and len(fs(fs(a,1),1))==w
    print('128 BMS copy formulas, 49 cutoff pairs and 4 old paths OK')

if __name__=='__main__':run()

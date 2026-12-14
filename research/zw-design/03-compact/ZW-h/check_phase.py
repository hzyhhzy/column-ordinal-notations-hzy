"""Closed formulas for S4 and S5 down to the first terminal column."""
from time import perf_counter

def s4(n):
    if n<3: return (0,3,7)[n]
    N=n-1
    return 2+2*N*(2*N+1)-N**2//4

def weight(k):
    return (k-1 + max(0,(k-3)//2) - max(0,(k-3)//3) + max(0,(k-4)//4))

def s5(n):
    if n==1: return 4
    N=n-1
    s=1+2*N*(1+2*N*(2*N+1))
    for k in range(2,N):
        d=min(k,N-k)
        s-=(4*N+1+weight(k)-d)*d
    return s

def recurse(h,a,n):
    # Compute the root count only, independent of s4 and s5.
    if h==3:
        return 1+n+sum(a[:max(0,n-2)])+max(0,n-2-len(a))
    total=1
    for j in range(n):
        if perf_counter()-start>20: raise TimeoutError()
        total+=recurse(h-1,a,n)
        if 0<j<n-1 and a[j-1]:
            total+=recurse(h-1,a+[False]*(len(a)+1),n)
        a=a+[True]
    return total

def diff_test(values,step,degree):
    for _ in range(degree+1):
        values=[y-x for x,y in zip(values,values[step:])]
    return all(x==0 for x in values)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    start=perf_counter()
    for n in range(1,57):
        assert s4(n)==recurse(4,[],n)
        assert s5(n)==recurse(5,[],n)
    table=[s5(n) for n in range(10,301)]
    assert [r for r in range(1,25) if diff_test(table,r,3)]==[24]
    print("S4", [s4(n) for n in range(1,11)])
    print("S5", [s5(n) for n in range(1,11)])
    print("Verified through n=56 and checked fourth differences at step 24.")

"""Check the recursive switching bound and its size estimates. Python 3.9+."""
from functools import lru_cache
from audit import changes, tight
from fold_bm import fs, counts, tag, seed
from verify import words

def active(A):
    # A new copy of the outer word evaluates the corresponding suffix of this chain.
    shift = level = 0
    while A and A[-1]:
        yield A, level, shift
        _, G = A[-1][-1][1][-1]
        if not G or not G[-1]: break
        shift += G[-1][-1][0] < len(G)-2
        level += 1
        A = G

@lru_cache(maxsize=30000)
def check_inner(A, J):
    assert J >= 1
    if not A or not A[-1] and len(A)==1:
        return
    assert J>=2 and len(A) <= 1+2**(J-2)
    for j,C in enumerate(A):
        for p,r in C:
            assert len(r) <= J-1-int(j<len(A)-1 or r!=C[-1][1])
            for _,G in r:
                check_inner(G,J-1-int(j<len(A)-1))
    for i,_ in changes(A,False):
        assert i <= J-2

def check(A):
    for j,C in enumerate(A):
        for _,r in C:
            for _,G in r:
                check_inner(G,j)
    seen=[]
    for X,d,s in active(A):
        if d:
            assert 1+s <= len(A)-2
            for i,lost in changes(X,False):
                assert s+i <= len(A)-2
                seen.append((d,s,i,lost))
    return seen

def bounded_paths():
    # Work with genuine internal seeds W_(a,k), record the actual path cost.
    visited=set()
    def visit(A,k,c,budget,depth):
        if depth>12: return
        state=(A,k,c,budget)
        if state in visited: return
        visited.add(state)
        check_inner(A,k+c)
        assert len(A) <= 1+2**c
        if not A: return
        tight(A,False)
        for j,C in enumerate(A):
            for _,r in C:
                assert len(r)<=c+int(j==len(A)-1 and r==C[-1][1])
        visit(fs(A,0),k,c,budget,depth+1)
        if A[-1]:
            delta=int(A[-1][-1][0]<len(A)-2)
            for n in range(1,2+budget-delta):
                price=n-1+delta
                visit(fs(A,n),k,c+price,budget-price,depth+1)
    for a in range(3):
        x=tag(a+1)
        for k in range(2,5):
            A=seed(x)
            visit(A,k,0,3,0)
            x=a,A
    return len(visited)

if __name__=='__main__':
    print('States incl. path cost:',bounded_paths(),flush=True)
    for w,s in [(5,4),(6,3),(5,5)]:
        n=switched=0
        for A in words(w,s):
            n+=1
            if check(A): switched+=1
        print((w,s),'words',n,'switch inside',switched,flush=True)

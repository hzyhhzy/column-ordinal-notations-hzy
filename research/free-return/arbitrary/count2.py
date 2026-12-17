"""Count complete paths and nodes including the root for H=2, batch cap 2."""
from functools import lru_cache
from itertools import combinations
from step import step

def add(stats):
    n, d, tips = 1, 0, 0
    for size, depth, leaves in stats:
        n += size
        d = max(d, depth+1)
        tips += leaves
    return n, d, max(tips, 1)

@lru_cache(None)
def reset(m):
    # After the (only) high return: prefix of length one, m sealed rows.
    # All later prefixes contain the same sealed interval. Its maps
    # are invisible, but every subset of eligible pairs is counted.
    start = 1+m
    def choices(tail):
        for pos,(k,B,f) in enumerate(tail):
            for i in [0]+list(range(start,len(B))):
                if f[i]!=i:continue
                opts = [j for j,x in enumerate(f) if j>=start and min(j,x)>i]
                weight = 2**m if i==0 else 1
                for d in range(len(opts)+1):
                    for S in combinations(opts,d):
                        inv={f[j]:j for j in S}
                        def move(x):
                            return x if x<i else inv.get(x,len(B)+x)
                        new = B[start:]+[(t,P,tuple(map(move,p))) for t,P,p in tail]
                        v,e,r=visit(new)
                        yield weight*v,e,weight*r
    def visit(tail):
        return add(choices(tail))
    def children():
        tail=[]
        for j in range(3):
            yield visit(tail)
            tail=tail+[(0,[None]*start+tail,range(start+j))]
    return add(children())

def next_steps(h,A):
    if h:
        for n in range(3):yield visit(*step(h,A,n))
    for pos,(k,B,f) in enumerate(A):
        for i,(_,C,_) in enumerate(B):
            if len(C)!=i or f[i]!=i:continue
            if k==1:
                assert len(B)==1 and i==0
                yield reset(len(A))
                continue
            opts = [j for j,x in enumerate(f) if min(j,x)>i]
            for d in range(len(opts)+1):
                for S in combinations(opts,d):
                    yield visit(*step(h,A,pos,i,S))

def visit(h,A):
    return add(next_steps(h,A))

if __name__ == '__main__':
    print(visit(2,[]))

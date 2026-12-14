"""The exact finite controls on a return lineage in (1,4)[3][m].
Uses no ordinal comparison, search for a long descent or infinite data.
Python 3.10+.  Run without arguments for the small sizes.
"""
from collections import defaultdict
from time import monotonic


def identity(n):
    return frozenset((k, i, i) for i in range(1,n+1) for k in (1,2))


def initial(m):
    # k=m+1 fixed positions. b=k, X (represented by 0 locally) is a fresh mark.
    k = m + 1
    return (k, True, tuple((s,u,u,s) for s in range(2,k+1) for u in range(1,s+1)))


def returns(S):
    """Yield all (old mark, *forward* pairs, carry). Output is in official list order.
    0 as right endpoint or carrier denotes the current column, not the root.
    """
    b, root, channels = S
    # Numbers on the LHS always refer to the original prefix.
    direct_end = b if root else b-1
    offers = defaultdict(set)
    for t,u,v,d in channels:
        if t <= direct_end:
            # Nonidentity extra pairs need not be dominated by the direct offer.
            if u == v:
                continue
        if u == v:
            offers[t].add(identity(u-1))
        for p in range(1,d+1):
            offers[t].add(identity(p-1) | {(1,u,v)})
    for t in range(2,direct_end+1):
        offers[t].add(identity(t))
    for t,family in sorted(offers.items()):
        for M in sorted(family,key=lambda L:sorted((r,u,v or b+1) for r,u,v in L)):
            if t <= direct_end and M == identity(t):
                for z in [*range(t+1,b+1), 0]:
                    yield t, M, z
            elif not any(M<N for N in family):
                yield t, M, 1+sum(h==2 for h,_,_ in M)


def advance(S, ret):
    t, M, z = ret
    inv = defaultdict(list)
    for h,u,v in M:
        if h==1:
            inv[v].append(u)
    inv[z].append(0)
    cap = sum(h==2 for h,_,_ in M)
    D = {(s,u,u):s for s in range(2,t) for u in range(1,s+1)}
    for s,u,v,d in S[2]:
        for w in inv.get(v,()):
            key = (s,u,w)
            D[key] = max(D.get(key,-1), min(d,cap))
    return t,False,tuple(sorted((*k,v) for k,v in D.items()))


def stats(m, *, seconds=6, max_states=24000, max_edges=220000):
    """DFS with height and an explicit iteration/time cutoff."""
    start = initial(m)
    deadline = monotonic()+seconds
    pending, done, edges = {start:iter(returns(start))}, {}, 0
    path = [start]
    costs = {start:(0,0)}
    # First cost is max length. Second is max cumulative copy stamp increase.
    def add(s,t):
        h,a = costs[s]
        j,b = done[t]
        costs[s] = (max(h,j+1), max(a,b + (0 if s[1] else m+2-s[0])))
    while path:
        if (edges>=max_edges or len(done)+len(path)>max_states or monotonic()>deadline):
            raise TimeoutError((m,edges,len(done),len(path)))
        s=path[-1]
        R=next(pending[s],None)
        if R is None:
            done[s]=costs.pop(s)
            del pending[s]
            path.pop()
            if path:
                add(path[-1],s)
            continue
        edges+=1
        t=advance(s,R)
        if t in done:
            add(s,t)
            continue
        if t in pending:
            raise AssertionError(("cycle",m,len(path)))
        pending[t]=iter(returns(t))
        costs[t]=(0,0)
        path.append(t)
    return dict(m=m,states=len(done),edges=edges,depth=done[start][0],
                stamp_increase=done[start][1])


if __name__=="__main__":
    for m in range(7):
        try:
            print(stats(m))
        except TimeoutError as e:
            print("stopping at cutoff",e)
            break

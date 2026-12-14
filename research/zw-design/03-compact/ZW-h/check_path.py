"""Bounded checks of path.py: actual expansions, a tiny graph, random words."""
from random import Random
from time import perf_counter
from zwh import fs as step, key
from stream import fs
from path import plan

rng = Random(91000)
start = perf_counter()


def verify(a,b):
    hops = plan(a,b)
    x = None if a is None else a[:]
    max_width = max(len(a or []), 2*len(b)-1, 0)
    largest = max([0]+[n for n,_ in hops])
    count = sum(s for _,s in hops)
    assert largest<=len(b) and count <= len(a or [])+1+2*len(b)**2
    for n,times in hops:
        for _ in range(times):
            if perf_counter()-start>30: raise TimeoutError('path test time limit')
            x = fs(x,n)
            assert len(x)<=max_width
    assert x==b
    return count,largest


def graph():
    # This is a finite comparison test only. The algorithm itself has no search.
    width=9
    nodes, children = {None}, {}
    work=[None]
    while work:
        if len(nodes)>20000 or perf_counter()-start>25: raise TimeoutError()
        u = work.pop()
        edges = children[u]=[]
        if u==(): continue
        a = None if u is None else list(u)
        for n in range(width+1):
            v=tuple(fs(a,n))
            if len(v)>width: break
            edges.append((v,n))
            if v not in nodes:
                nodes.add(v)
                work.append(v)
            if a and a[-1]==1: break
    ordinary = sorted((u for u in nodes if u is not None),reverse=True)
    order = [None]+ordinary
    pairs=0
    for a in [None]+[v for v in ordinary if len(v)<=5]:
        cost,peak={a:0},{a:0}
        for u in order:
            if u not in cost: continue
            if u is not None and len(u)<=5:
                A=None if a is None else list(a)
                assert verify(A,list(u))==(cost[u],peak[u])
                pairs+=1
            for v,n in children[u]:
                cost[v]=min(cost.get(v,999999),cost[u]+1)
                peak[v]=min(peak.get(v,999999),max(n,peak[u]))
    print(len(nodes),'nodes,',pairs,'optimality checks')


def random_words():
    words = [[]]
    for _ in range(210):
        a = step(None,rng.randrange(3,10))
        for _ in range(11):
            if not a or len(a)>24: break
            words.append(key(a)[1])
            a=step(a,rng.randrange(4))
    for _ in range(750):
        a,b = sorted(rng.choices(words,k=2),reverse=True)
        verify(a,b)
        verify(None,b)
    print('1500 sampled descents replayed')


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    graph()
    random_words()

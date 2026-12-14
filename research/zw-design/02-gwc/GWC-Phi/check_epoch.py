"""Paths through the standard forest, preserving all returns in a chosen block."""
from random import Random
from time import monotonic
from gwc_phi import offers, expand, counts
from phi_index import diagonal


def awake(A,x,t,s,f):
    return s>0 or any(v>0 and x.slots[f[i]]>0 for i,v in enumerate(A[t].slots))


def sources(A,x):
    return {t for t,s,f in x.wires if awake(A,x,t,s,f)}


def anchor(A,j,cache):
    """None means no usable wire. Record indices are zero based."""
    if j not in cache:
        x = A[j]
        T = sources(A,x)
        ends = set()
        for t in T:
            assert 0<=t<j and A[t].a
            a = anchor(A,t,cache)
            ends.add(t if a is None else a)
        assert len(ends)<=1
        a = next(iter(ends),None)
        if a is not None:
            assert counts(A[a].a)>=counts(x.a)
            assert sum(v>0 for v in A[a].slots)>=x.d
        cache[j] = a
    return cache[j]


def history(N,seed=7815):
    rng = Random(seed)
    stop = monotonic()+100
    it = 0
    while it<N:
        if monotonic()>stop:
            raise RuntimeError("test time")
        d = rng.choice((2,2,2,3,4))
        r = rng.choice((1,1,2,3))
        h = rng.randint(3,11)
        path = [d,r,h]
        A = expand(expand(diagonal(3,d,r),1),h)
        start = None
        floor = 0
        for _ in range(110):
            if it>=N or len(A)>175:
                break
            x = A[-1]
            if not x.r or len(x.slots)>580 or len(x.wires)>42:
                break
            T = sources(A,x)
            assert all(t>=floor for t in T)
            assert anchor(A,len(A)-1,{}) == start
            S = offers(A,x)
            assert {t for t,s,f in S}==T
            if not T:
                floor = len(A)-1
            it += 1
            yield A,T,S,start,path
            if x.a:
                n = rng.choice([1,2,2,2,3,4]) if len(x.a)>1 else 1
                if len(x.a)>1 and n>1 and start is None:
                    start = len(A)-1
                A = expand(A,n,compact=True)
                path.append(n)
            else:
                if not S:
                    break
                k = rng.randrange(len(S))
                A = expand(A,1,compact=True)
                A = A[:len(A)-len(S)+k+1]
                path.extend([1]+[0]*(len(S)-1-k))
                if not sources(A,A[-1]):
                    assert S[k][0] == start
                    start = None


def check(N):
    shared = resets = dormant = none = terms = k = 0
    for A,T,S,start,path in history(N):
        k += 1
        shared += len(T)>=2
        resets += not T and bool(A[-1].wires)
        dormant += len(T)<len({t for t,s,f in A[-1].wires})
        none += not T
        terms += not A[-1].a
    print(dict(total=k,branches=shared,no_enabled=none,disabled=dormant,
               reset_with_wires=resets,terminals=terms))
    assert k==N and min(shared,none,terms)>0


def example():
    from gwc_phi import via

    def closure(A,t):
        S=sources(A,A[t])
        for i in tuple(S):
            S.update(closure(A,i))
        return S

    path=tuple(map(int,"4221110"+"21110"+"21100"+"21100"+"110"+"11"))
    for packed in (False,True):
        A=via(4,2,3,1,*path,compact=packed)
        x=A[-1]
        assert len(A)==27 and not x.a
        assert [(t,s) for t,s,_ in offers(A,x)]==[(7,2),(8,2),(8,3)]
        assert closure(A,len(A)-1)=={7,8}
        assert [(s,f[0]) for t,s,f in x.wires if t==16]==[(0,8)]
        assert x.slots[8]==-1 and offers(A,x)[0][2][0]==8
        assert counts(A[7].a)==(1,1,1)
        B=expand(A,1,compact=packed)[:-2]
        y=B[-1]
        assert [(s,f[0]) for t,s,f in y.wires if t==16]==[(0,0)]
        assert y.slots[0]==1 and sources(B,y)=={8,16}
        assert anchor(A,len(A)-1,{})==anchor(B,len(B)-1,{})==7
    print("reactivated source 16, anchor 7 in both versions")


if __name__=='__main__':
    example()
    import sys
    check(int(sys.argv[1]) if len(sys.argv)>1 else 36000)

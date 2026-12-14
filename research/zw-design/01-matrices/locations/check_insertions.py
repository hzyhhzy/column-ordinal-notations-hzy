"""Exercise the adjacent-pair lemma on bounded nested parent tables."""
from time import monotonic
from collections import Counter
from itertools import product
from check_diagonals import step, reaches

results = Counter()


def chain(T, i, r):
    while len(T[i]) > r:
        i = T[i][r]
        yield i


def nested(T):
    for i, col in enumerate(T):
        if any(not (0 <= p < i) for p in col):
            return False
        for r, p in enumerate(col):
            if any(not reaches(T,i,a,p) for a in range(r)):
                return False
    return True


def tables(T,h,w):
    if len(T) == w:
        yield T
        return
    def add(col):
        yield from tables(T+(col,),h,w)
        if len(col) < h:
            candidates = range(len(T)) if not col else (col[-1], *chain(T,col[-1],len(col)-1))
            for i in candidates:
                new = col+(i,)
                if all(reaches(T+(new,),len(T),s,i) for s in range(len(col))):
                    yield from add(new)
    yield from add(())


def fillers(T,a):
    # All fillers that are nested and individually dominated by column a.
    for size in range(len(T[a])+1):
        for c in product(*(tuple(chain(T,a,r)) for r in range(size))):
            if nested(T[:a]+(c,)):
                yield c


def insert(T,bags):
    out, f = [], {}
    for i,col in enumerate(T):
        f[i] = len(out)
        out.append(tuple(f[p] for p in col))
        for x in bags.get(i,()):
            assert all(p in chain(T,i,r) for r,p in enumerate(x))
            out.append(tuple(f[p] for p in x))
    return tuple(out)


def check(T,a,n):
    bag = tuple(fillers(T,a))
    B = insert(T,{a:bag})
    p = T[-1][-1] if T[-1] else len(T)
    cut = len(T[-1])-1
    U = step(B,n)
    if len(T) == a+2 and cut == 0:
        V = step(T,(n+1)*(1+len(bag))-1) if (n+1)*(1+len(bag)) <= 9 else (
            T[:a]+(T[a],)*((n+1)*(1+len(bag))))
        assert len(V) == len(U)
        assert all(reaches(V,i,r,q) for i,col in enumerate(U) for r,q in enumerate(col))
        results['tip bottom row'] += 1
        return
    tip = len(T) == a+2
    V = step(T,n+int(tip))
    s = len(T)-1-p
    bags = {a:bag}
    if p <= a:
        for j in range(1,n+1):
            bags[a+j*s] = [tuple(q+j*s if q>=p else q for q in c) for c in bag]
    assert all(V[i+1] and V[i+1][0]==i for i in bags)
    created = insert(V,bags)
    assert nested(created) and nested(U)
    if tip:
        assert len(created)-len(U)==s
        assert U == created[:-s]
        results['tip higher row'] += 1
    else:
        assert U == created
        results['earlier pair'] += 1


if __name__ == '__main__':
    finish = monotonic()+20
    for h,w in ((1,5),(2,5),(3,4),(4,4)):
        for T in tables(((),),h,w):
            if monotonic() > finish:
                raise TimeoutError(dict(results))
            for a in range(w-1):
                if T[a+1] and T[a+1][0] == a:
                    for n in (0,1,2):
                        check(T,a,n)
    print(dict(results))

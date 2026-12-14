"""Small checks for root-insertion and root-action; Python 3.10+, no packages.

These verify ordinary copying identities and the eight WBM-C states. They
do not compute or compare transfinite ranks. Run with assertions enabled.
"""
from collections import Counter
from itertools import product
from time import monotonic
from a3_oracle import concrete as C
from a3_control import advance, initial, returns
from check_diagonals import attach, concat, step


def contracted(A):
    assert A[1].p == (0,) and all(c.d == A[1].d for c in A[1:])
    return tuple(() if c.p == (0,) else tuple(j-1 for j in c.p) for c in A[1:])

R = (0, 0)
data = Counter()


def skeleton(n):
    return ((),) + tuple((i, 0) for i in range(n+1))


def insert(B, positions, count=1):
    def move(t):
        return t + count*sum(a < t for a in positions)
    out = []
    for i, col in enumerate(B):
        out.append(tuple(map(move, col)))
        if i in positions:
            out.extend([R]*count)
    return tuple(out)


def check_insertion(deadline):
    # All single-root tables through width 6, with every second-row parent
    # also an ancestor on the bottom row.  The last column can cross a pair.
    def rooted(B, width):
        if len(B) == width:
            yield B
            return
        for j in range(len(B)):
            yield from rooted(B+((j,),), width)
            i = j
            while True:
                yield from rooted(B+((j,i),), width)
                if not i:
                    break
                i = B[i][0]

    for width in range(3,7):
        for B in rooted(((),), width):
            if monotonic() > deadline:
                raise TimeoutError('root-insertion')
            for a in range(1,width-1):
                if B[a][1:] != (0,) or B[a+1] != (a,0):
                    continue
                S = insert(B, (a,), 2)
                assert step(S,0) == insert(B[:-1],(a,),2)
                p = B[-1][-1]
                for n in (1,2):
                    X, Y = step(B,n), step(S,n)
                    if p:
                        positions = [a]
                        if p <= a:
                            positions.extend(a+j*(width-1-p) for j in range(1,n+1))
                        for z in positions:
                            assert X[z][1:] == (0,) and X[z+1] == (z,0)
                        assert Y == insert(X, positions,2)
                        data['positive pivots'] += 1
                    elif len(B[-1]) == 2:
                        assert X == attach(B[:-1], step(B,n-1),B[-1][0])
                        assert Y == attach(S[:-1], step(S,n-1),S[-1][0])
                        if a+2 < width:
                            assert insert(X,(a,),2) == attach(S[:-1],step(B,n-1),S[-1][0])
                        data['high root pivots'] += 1
                    else:
                        assert X == concat(B[:-1],n+1)
                        assert Y == concat(S[:-1],n+1)
                        data['whole repeats'] += 1


def project(P, Z, big):
    """Interprets a logical empty by either R or L(0,P) followed by R."""
    A = P
    f = []
    for i, col in enumerate(Z):
        f.append(len(A))
        if col:
            A += (tuple(f[p] for p in col),)
        else:
            if i in big:
                A = attach(A,P,0)
            A += (R,)
    return A


def check_projection(deadline):
    P = skeleton(2)
    # No high links to a logical empty. Low links to virtual roots are allowed.
    for width in range(2,5):
        choices = [[col for r in range(3) for col in product(range(i),repeat=r)]
                   for i in range(width)]
        for Z in product(*choices):
            if monotonic() > deadline:
                raise TimeoutError('projection')
            if not Z[-1] or any(len(c) == 2 and not Z[c[1]] for c in Z):
                continue
            roots = [i for i,c in enumerate(Z) if not c]
            for flags in product((0,1),repeat=len(roots)):
                big = {i for i,b in zip(roots,flags) if b}
                real = project(P,Z,big)
                pivot = Z[-1][-1]
                span = width-1-pivot
                for n in range(4):
                    edges = big | {i+j*span for i in big if i >= pivot for j in range(1,n+1)}
                    assert step(real,n) == project(P,step(Z,n),edges)
                    data['substitutions'] += 1


def check_concrete(deadline):
    A = C.from_counts((1,3,4,7))
    X = C.from_counts((1,2,4,7))
    assert C.counts(C.expand(A,1)) == (1,3,4,6,4)
    for n in range(21):
        B = C.expand(A,n)
        assert contracted(B) == insert(skeleton(n),tuple(range(2,n+2)))
        assert contracted(C.expand(X,n)) == skeleton(n)
        if n:
            assert all(B[i].q == 1 and B[i+1].q == 2 and B[i+1].b == 2
                       for i in range(3,len(B),2))
        data['first children'] += 1

    S0 = initial(1)
    todo = [(S0,A)]
    seen = set()
    def ht(S):
        return max((1 + ht(advance(S,r)) for r in returns(S)),default=0)
    assert ht(S0) == 5
    while todo:
        S, W = todo.pop()
        if S in seen:
            continue
        if monotonic() > deadline or len(seen) > 10 or len(W) > 1000:
            raise TimeoutError('concrete')
        seen.add(S)
        row = list(returns(S))
        assert len(row) == len(list(C.returns(W)))
        if S != S0:
            assert W[-1].p == (1,1)
            P = contracted(W)[:-1]
            s = len(row)
            for n in range(4):
                raw = contracted(C.expand(W,n))
                D = P
                a = 0
                Z = ()
                first = {0} if n and s else set()
                for i in range(n):
                    new = len(D)
                    D = attach(D,P,a) + (R,)*s
                    a = new
                    if s:
                        if not i:
                            prev = 0
                            Z = ((),)*s
                        else:
                            pos = len(Z)
                            Z = attach(Z,P,prev)+((),)*s
                            prev = pos
                assert raw == D
                if s:
                    assert project(P,Z,first) == D
                data['root expansions'] += 1
        if row:
            child = C.expand(W,1)
            j = len(child)-len(row)
            for offset,r in enumerate(row):
                todo.append((advance(S,r),child[:j+offset+1]))
    assert len(seen) == 8
    data['states'] = len(seen)


if __name__ == '__main__':
    until = monotonic()+15
    check_insertion(until)
    check_projection(until)
    check_concrete(until)
    print(dict(data))

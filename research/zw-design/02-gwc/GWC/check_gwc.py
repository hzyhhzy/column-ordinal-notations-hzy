"""Small reproducible cross-checks. Single thread, no unbounded descent."""
import random
import time
import gwc as G
import gwc_pairs as P
import gwc_signed as S


def to_signed(B):
    result = []
    h = d = r = 0
    for i, (c, tag) in enumerate(B):
        if not tag:
            h = min(c-1, h+1)
            d, r, dot = c-h-1, 0, False
        elif tag < 0:
            dot = -tag > r
            d += (r == 0)
            r = -tag
        else:
            dot = B[i-tag][0] > h+max(2, d)+r
        result.append(-c if dot else c)
    return tuple(result)


def path(system, seed, *args):
    A = system.seed(seed)
    for n in args:
        A = system.expand(A, n)
    return A


def examples():
    for system in (G, P, S):
        assert system.counts(path(system, 4, 2)) == (1, 3, 4)
        assert system.counts(path(system, 4, 5)) == (1, 3, 4, 5, 6, 7)
        assert system.counts(path(system, 4, 3, 2, 2)) == (1, 3, 4, 4, 5, 5, 5)
        assert system.counts(path(system, 4, 3, 2, 2, 1)) == (1, 3, 4, 4, 5, 5, 4, 5)
    assert path(P, 4, 3, 2, 2, 1)[-3:] == ((5, -1), (4, 1), (5, 1))
    assert path(S, 4, 3, 2, 2, 1, 1) == (1, 3, -4, 4, 5, 5, -4, 4, 5, 5)


def witnesses():
    total = 0
    for d in (1, 2, 3, 6, 13, 10**9, 10**100):
        for r in (1, 2, 4, 7):
            # Keep U0, U1, U2 on the ladder.
            ladder = path(P, d+2, r+2, 2)[:r+5]
            assert P.scan(ladder)[-1] == 2
            start = P.expand(P.expand(ladder, 2), 1)
            assert path(S, d+2, r+2, 2)[:r+5] == to_signed(ladder)
            X = start
            for i in range(min(d+1, 15)):
                Y = P.expand(X, 1)
                assert S.expand(to_signed(X), 1) == to_signed(Y)
                assert len(Y)-len(X) == (2 if i < d else 1)
                X = Y
            X = start
            for i in range(r+2):
                Y = P.expand(X, 1)
                assert S.expand(to_signed(X), 1) == to_signed(Y)
                assert len(Y)-len(X) == (2 if i < r+1 else 1)
                X = Y[:-1]
            total += 1
    return total


def coefficients(deadline):
    total = 0
    for d in (1, 2, 3, 4):
        for r in (1, 2, 3):
            A = G.expand((G.Column(1, d, r, 2),), 2)
            todo = [A[:1], A]
            coefficient = 0
            while todo:
                if time.monotonic() > deadline or coefficient >= 10000:
                    raise RuntimeError("check budget")
                X = todo.pop()
                assert X[-1].g == 1
                coefficient += 1
                Y = G.expand(X, 1)
                for j in range(len(X), len(Y)):
                    assert Y[j].g == 1
                    todo.append(Y[:j+1])
            assert coefficient == 1+sum((d+1)**k for k in range(r+3))
            total += 1
    return total


def compare(deadline):
    rng = random.Random(20261213)
    total = 0
    for trial in range(1200):
        n = rng.randrange(2, 21)
        A, B, C = G.seed(n), P.seed(n), S.seed(n)
        for j in range(36):
            if not A or len(A) > 26 or total >= 6000:
                break
            if time.monotonic() > deadline:
                raise RuntimeError("check budget")
            x = A[-1]
            if len(x.slots) > 90 or len(x.wires) > 22:
                break
            m = rng.randrange(2, 6) if j < 2 else rng.choice([0, 1, 1, 2, 2, 3, 5])
            U, V = G.expand(A, m), P.expand(B, m)
            R = S.expand(C, m)
            assert R == to_signed(V) and S.counts(R) == P.counts(V)
            assert S.scan(C)[:4] == P.scan(B)
            assert not m or R[:len(S.expand(C, m-1))] == S.expand(C, m-1)
            w = G.counts(U)
            assert w == P.counts(V) and w < G.counts(A)
            assert U[:len(A)-1] == A[:-1] and V[:len(B)-1] == B[:-1]
            assert G.expand(A, 0) == A[:-1] and P.expand(B, 0) == B[:-1]
            if m:
                shorter = P.expand(B, m-1)
                assert shorter == V[:len(shorter)]
                if x.h:
                    assert w[len(A)-1] == x.digit-1
            if not V:
                break
            H, d, r, g = P.scan(V)
            assert H == [y.h for y in U]
            assert (d, r, g) == (U[-1].d, U[-1].r, U[-1].g)
            total += 1
            k = len(V)
            if k > len(A) and (x.g == 1 or rng.random() < .30):
                k = rng.randint(len(A), k)
            A, B, C = U[:k], V[:k], R[:k]
        if total >= 6000:
            break
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    deadline = time.monotonic()+30
    examples()
    print("Row and strength witnesses:", witnesses())
    print("Coefficient identities:", coefficients(deadline))
    print("Three-way one-step checks:", compare(deadline))

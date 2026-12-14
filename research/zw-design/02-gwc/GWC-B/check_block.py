"""Bounded, single-worker checks for the two GWC-B definitions."""
import hashlib
import random
import sys
import time
import gwc_block as D
import gwc_block_signed as S


def example(R, n, *args):
    a = R.seed(n)
    for m in args:
        a = R.expand(a, m)
    return a


def landmarks():
    for R in (S, D):
        assert R.counts(example(R, 4, 2)) == (1, 3, 4)
        assert R.counts(example(R, 4, 5)) == (1, 3, 4, 5, 6, 7)
        X = example(R, 3, 3, 3, 2)
        assert R.counts(X) == (1, 2, 4, 4, 5, 5, 5)
        for m in range(12):
            assert R.counts(R.expand(X, m)) == R.counts(X[:-1]) + (4, 5)*m
        assert R.counts(example(R, 4, 3, 4, 2, 2, 1, 1)) == (1,3,4,4,5,6,6,5,4,6,4,6)
    for d in (1, 2, 3, 6, 17, 10**9, 10**100):
        for r in (1, 2, 5, 16):
            a = example(S, d+2, r+2)
            y = abs(a[-1])-1
            for m in (0,1,2,3,5,12):
                assert S.expand(a,m) == a[:-1] + tuple(range(y, y+r*m))
            u = S.expand(a, 3)[:r+5]
            c = S.expand(u, 2)
            assert S.counts(c[-2:]) == (y+1, y+1)
            for m in (0,1,2,6):
                assert S.counts(S.expand(c,m)) == S.counts(c[:-1])+(y,y+1)*m


def check(steps=5000, seconds=25, seed=629185, observe=None):
    end = time.monotonic()+seconds
    rng = random.Random(seed)
    total = active = 0
    for trial in range(steps):
        n = rng.randrange(2, 14)
        A, B = D.seed(n), S.seed(n)
        for j in range(60):
            if total >= steps:
                return total, active
            if time.monotonic() > end:
                raise RuntimeError("check time budget")
            if not A or len(A) > 45:
                break
            x = A[-1]
            if len(x.slots) > 95 or len(x.wires) > 24:
                break
            assert S.scan(B)[:4] == ([y.h for y in A], x.d, x.r, x.g)
            m = rng.randint(2, 7) if j < 2 else rng.choice([0, 1, 1, 1, 2, 2, 2, 3, 4])
            U, V = D.expand(A, m), S.expand(B, m)
            assert D.counts(U) == S.counts(V) < S.counts(B), (B,m,S.counts(V),D.counts(U))
            gap = len(D.expand(A,1))+1-len(A)
            assert len(U) == len(A)-1+m*gap
            if x.g == 1 and m:
                assert D.counts(U[len(A)-1:]) == D.counts(D.expand(A,1)[len(A)-1:])*m
            assert V[:len(B)-1] == B[:-1] and U[:len(A)-1] == A[:-1]
            if m:
                shorter = S.expand(B, m-1)
                assert shorter == V[:len(shorter)]
                if x.h:
                    assert abs(V[len(B)-1]) == x.digit-1
            if x.g == 1 and x.wires:
                active += 1
            if observe:
                observe(A, B, m, U, V)
            total += 1
            k = len(U)
            if k > len(A) and (k > 34 or x.g == 1 or rng.random() < .25):
                choices = list(range(len(A), min(k, 34)+1))
                if x.g and rng.random() < .85:
                    choices = [i for i in choices if U[i-1].g] or choices
                k = rng.choice(choices)
            A, B = U[:k], V[:k]
    return total, active


def census(w, n, expected, digest, seconds=45):
    """Enumerate every nonzero standard word at most S_n of width at most w."""
    end = time.monotonic()+seconds
    A, B = D.seed(n), S.seed(n)
    h = hashlib.sha256()
    for i in range(expected):
        if time.monotonic() >= end:
            raise RuntimeError("census time budget")
        assert A and D.counts(A) == S.counts(B)
        h.update((",".join(map(str, B))+"\n").encode())
        m = w-len(B)+1
        assert m > 0
        U, V = D.expand(A, m)[:w], S.expand(B, m)[:w]
        assert D.counts(U) == S.counts(V) < S.counts(B)
        assert len(U) == (len(A)-1 if A[-1].digit == 1 else w)
        A, B = U, V
    assert not A and not B and h.hexdigest() == digest
    print("Width, seed, nonzero terms:", w, n, expected)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("do not disable assertions")
    landmarks()
    print("Checked steps and nonempty terminal wire sets:", check())
    if "--census" in sys.argv:
        census(10,4,45953,"42fb5c8d00e813ff62f34df9cdf7cfc866c212aca0a8e6f06768e404eda38363")
        census(9,7,232317,"508186977580207d0f44f77d39a1ecb852cd1187f486e26c2206604a7a8d9ad8")
        census(12,3,107729,"f553e3687591a088a367deb80acd34e5fe86a3492a419da06333d0336db08e69")

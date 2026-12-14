"""Run with python -B verify.py. Add --jsonl to emit cross-check cases on stdout."""
import json
import sys
from fold_bm import fs, counts, rise

def words(width, s):
    """All nonzero standard words of width <= width and first two digits <= (1,s)."""
    def visit(X, j):
        while True:
            Z = X[:j+1]
            yield Z
            if len(Z) < width and len(X) > j+1:
                yield from visit(X, j+1)
            if not X[j]:
                break
            X = fs(Z, width-j)
    if width:
        yield ((),)
        if width > 1:
            yield from visit(fs(None, s), 1)

def check_rows(A):
    """Check every adjacent pair of segments, using the lower forest just before the break."""
    for j, C in enumerate(A):
        t = ()
        for p,r in C:
            assert 0 <= p < j and t < r and rise(t,r[-1]) == r
            if t:
                u = j
                while u > p:
                    u = next((v for v,w in A[u] if w >= t), -1)
                assert u == p
            t = r

def verify(A, digits, emit, n=2):
    check_rows(A)
    assert counts(A) == digits
    assert fs(A,0) == A[:-1]
    B = fs(A,n)
    b = counts(B)
    check_rows(B)
    assert B[:len(A)-1] == A[:-1] and b < digits
    if A[-1]:
        C = fs(A,1)
        assert b[len(A)-1] == digits[-1]-1
        assert B[:len(C)] == C and len(C) == len(A)-1 + len(A)-1-A[-1][-1][0]
    else:
        assert B == A[:-1]
    if emit:
        print(json.dumps([digits,A,n,b], separators=(',',':')))

def main():
    emit = '--jsonl' in sys.argv
    total = 0
    for width, s in [(7,2),(5,3),(4,5),(3,9)]:
        seen = set()
        for A in words(width,s):
            c = counts(A)
            assert c not in seen
            seen.add(c)
            verify(A,c,emit,1+len(seen)%3)
        total += len(seen)
        print(f'width <= {width}, second digit <= {s}: {len(seen)}',file=sys.stderr)
    for k in range(1,8):
        X = fs(None,k)
        assert counts(X) == (1,k+1)
        assert k == 1 or fs(X,1) == fs(None,k-1)
        for n in range(1,6):
            A = fs(X,n)
            if k==2:
                assert counts(A) == tuple(2**j for j in range(n+1))
            for i in range(3):
                verify(A,counts(A),emit,1+i)
                total += 1
                if not A[-1]:
                    break
                A = fs(A,1)
    assert counts(fs(fs(None,3),6)) == (1,3,10,42,217,1305,8830)
    print(f'{total} checks passed, including overlapping domains.', file=sys.stderr)

if __name__ == '__main__':
    main()

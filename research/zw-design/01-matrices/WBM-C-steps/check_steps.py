"""Finite checks for the WBM-C delay and stride examples. Python 3.10+.

Run with assertions enabled, optionally giving the path to wbm_c.py.
This checks only combinatorial statements, not ordinal identities.
"""
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
from sys import argv
from time import monotonic
from collections import deque

ROOT = Path(__file__).resolve().parents[2]
SOURCE = (Path(argv[1]) if len(argv) > 1 else
          ROOT / "01-matrices/WBM-CNF/wbm_c.py")
spec = spec_from_file_location("wbm_c", SOURCE)
C = module_from_spec(spec)
spec.loader.exec_module(C)
assert __debug__ and SOURCE.is_file()
DEADLINE = monotonic() + 45
R, D, star = (0, 0), (1, 0), 3
B = ((), R, D)
V = B + (R, (3, 0))
U = B + (R, (3,))


def guard(w=0):
    if w > 2000 or monotonic() > DEADLINE:
        raise RuntimeError("size or time bound reached")


def inner(A):
    guard(len(A))
    assert len(A) > 1 and not A[0].p and all(x.d for x in A[1:])
    return tuple(() if c.p == (0,) else tuple(i-1 for i in c.p) for c in A[1:])


def lift(P, Z, p):
    return P + tuple(tuple(i+len(P) for i in x) if x else (p,) for x in Z)


def step(A, n):
    guard(len(A))
    return C.expand(A, n, stop=2001)


def T(d):
    return C.from_counts((1, d+1, 4, 6, 4))


def moves(F):
    """F[k-1] maps slots 1 and 2 to current slots 1,2,star on level k."""
    d = len(F)
    out = {}
    for k, level in enumerate(F, 1):
        for p in (1, 2):
            if (p, p) not in level:
                continue
            base = frozenset((h, 1, 1) for h in range(1, d+1)) if p == 2 else frozenset()
            atoms = (base,) if k == 1 else (base | {(k-1, u, v)} for u, v in F[k-2])
            for m in atoms:
                out[m] = min(out.get(m, p), p)
    return [(m, p) for m, p in sorted(out.items(), key=lambda x: sorted(x[0]))
            if not any(m < m2 for m2 in out)]


def update(F, m, p):
    return tuple(frozenset({(u, star) for u, v in layer if v == p} |
                           {(u, a) for u, v in layer for h, a, b in m if h == k and v == b})
                 for k, layer in enumerate(F, 1))


def real_return(A, m, p):
    """Build only the control spine. The omitted ordinary block is passive."""
    i = len(A)-1
    wire = [(k, i if v == star else v, u) for k, u, v in m]
    wire += [(k, p, i+1) for k in range(1, A[i].d+1)]
    x = A[i]._replace(q=1, p=(1,))
    y = C.Column(x.d, (1, 1), 2, 2, i, tuple(sorted(wire)))
    return A[:i] + (x, y)


def check_graph(d):
    F0 = (frozenset({(1, 1), (2, 2)}),) * d
    todo = deque([(F0, T(d))])
    edges = {}
    while todo:
        F, A = todo.popleft()
        if F in edges:
            continue
        if len(edges) >= 15000:
            raise RuntimeError("state bound")
        guard(len(A))
        forms = moves(F)
        direct = []
        for t, inv, p in C.returns(A):
            assert t == 2
            m = frozenset((k, u, star if v == len(A)-1 else v) for k, v, u in inv)
            direct.append((m, p))
        assert forms == direct, (d, F, forms, direct)
        edges[F] = []
        for m, p in forms:
            G = update(F, m, p)
            edges[F].append(G)
            if G not in edges:
                todo.append((G, real_return(A, m, p)))
    seen = {}

    def height(F):
        if F not in seen:
            seen[F] = -1
            seen[F] = max([0] + [1+height(G) for G in edges[F]])
        assert seen[F] >= 0, "cycle"
        return seen[F]

    assert height(F0) == (4 if d == 2 else 6)
    if d == 2:
        H = edges[F0][0]
        assert [height(G) for G in edges[H]] == [2, 1, 1]
    return len(edges), sum(map(len, edges.values())), height(F0)


def check_delay(d):
    a = T(d)
    z = C.from_counts((1, d+1, 4, 6, 4, 4, 6))
    assert inner(a) == B + (R,)
    assert inner(z) == B + (R, R, (4, 0))
    assert [x.q for x in z[-3:]] == [2, 0, 0]
    assert step(C.from_counts((1, d+1, 4, 6, 4, 5)), 1)[:len(z)] == z
    assert z[:len(a)] == a
    low = C.from_counts((1, 2, 4, 6, 4, 6))
    assert inner(low) == V
    for x in (z, low):
        P = inner(x)[:-1]
        expected = P
        for n in range(2*d+4):
            b = step(x, n)
            assert inner(b) == expected
            if x == z:
                assert b[:len(a)] == a and not any(c.q >= 2 for c in b[len(a):])
            expected = lift(P, expected, len(P)-1)


def check_stride(x, P, s, w):
    """x is a root return about to produce s copies of R per block."""
    assert inner(x)[:-1] == P and len(list(C.returns(x))) == s
    y = step(x, 2)[:len(w)]
    assert C.counts(y) == w and C.from_counts(w) == y
    assert y[-1].q <= 1
    K = lift(P, P, 0)[len(P):] + (R,)*s
    assert inner(y) == P + K + ((len(P),),)
    for n in range(16):
        v = step(y, n)
        assert v[:len(y)-1] == y[:-1]
        assert not any(c.q >= 2 for c in v[len(y)-1:])
        X = P
        for _ in range(n+1):
            X = lift(X, P, 0) + (R,)*s
        assert inner(v) == X
    return y


def check_native():
    E = lambda j: B + (R,)*j
    eps = lambda A: lift(E(1), A, 3)
    D1, F = eps(eps(E(1))), eps(E(3))
    prefix = lift(D1, F, 0)
    M = lift(prefix, U, 0)
    word = (1,2,4,6,4,5,7,9,7,8,10,12,10,3,5,7,5,6,8,10,8,8,8,3,5,7,5,6)
    a = C.from_counts(word)
    assert inner(a) == M
    for j in range(51):
        assert inner(step(a, j)) == lift(prefix, E(j+1), 0)
    return len(M)


if __name__ == "__main__":
    for d in range(2, 11):
        print("levels, states, edges, height", d, *check_graph(d))
    for d in range(2, 21):
        check_delay(d)
        a = T(d)
        check_stride(a, B, d-1, (1,d+1,4,6,3,5,7) + (4,)*d)
    y = check_stride(step(T(2), 1), lift(B, B, 0), 3,
                     (1,3,4,6,3,5,7,3,5,7,4,6,8,4,4,4,4))
    print("three-step example", C.counts(y), "native width", check_native())
    print("all finite checks passed")

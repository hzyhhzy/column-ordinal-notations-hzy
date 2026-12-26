"""Finite checks for reflection.md and compiler.md. Run python -B papers/srd/check.py."""
from __future__ import annotations

import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "../.." / "notations" / "SRPD"))
import srpd

stats = Counter()
rng = Random(20261226)


def seed(n):
    return [[x + (x == y) if x <= y else 0 for y in range(n)] for x in range(n)]


def cut(M, n):
    return [r[:n] for r in M[:n]]


def strict(M):
    for x, r in enumerate(M):
        assert r[x] == x + 1
        assert all(0 <= a <= x for a in r[x + 1:])
    for x, y, z in combinations(range(len(M)), 3):
        assert min(M[x][y], M[y][z]) == min(M[x][z], M[y][z])


def moves(M):
    for c, u in combinations(range(len(M)), 2):
        for p in range(M[c][u]):
            yield c, u, p


def prepare(M, c, u, p):
    assert c < u < len(M) and 0 <= p < M[c][u]
    d = u - c

    def L(t):
        return t + (t > c) * d

    def F(t):
        return t + (t >= c) * d

    A = seed(len(M) + d)
    for x, y in combinations(range(len(A)), 2):
        if y < u:
            v = M[x][y]
        elif x < c:
            v = M[x][y - d]
        elif x < u:
            v = min(p, M[x][u], L(M[c][y - d]))
        else:
            v = L(M[x - d][y - d])
        A[x][y] = v
    for x, y in combinations(range(len(M)), 2):
        assert A[F(x)][F(y)] == L(M[x][y])
    return A, F


def capacity(G):
    n = len(G) + 1
    M = seed(n)
    for y, column in enumerate(G, 1):
        assert not column or len(column) <= column[-1]
        for x in range(y):
            M[x][y] = 0
        for i, pointer in enumerate(column):
            x = pointer
            while True:
                assert M[x][y] == i
                M[x][y] = i + 1
                if len(G[x - 1]) <= i:
                    break
                x = G[x - 1][i]
    return M


def forward(G, n):
    """Check a true SRPD step against J preparations, including all internal rows."""
    M = capacity(G)
    H = G
    if G[-1]:
        for _ in range(n):
            z = len(H)
            c = H[-1][-1]
            M, _ = prepare(M, c, z, len(H[-1]) - 1)
            # Retain the otherwise omitted temporary column.
            H = _complete(H)
            assert M == capacity(H)
    J = srpd.expand(G, n)
    assert cut(M, len(M) - 1) == capacity(J)
    stats['native_steps'] += 1
    return J


def _complete(G):
    c = G[-1][-1]
    d = len(G) - c
    row = [p + (p >= c) * d for p in G[-1]]
    return srpd.expand(G, 1) + [row[:c] + row[c:c + 1] * d + row[c:]]


def lower(G):
    return srpd.expand(G, 1)[:len(G)]


def expose(G, x, h):
    """Drop a whole tail at once. Check against literal local lowering for small counts."""
    r = G[-1][:h]
    assert len(r) == h
    while r[-1] != x:
        assert r[-1] > x
        r[-1] = G[r[-1] - 1][h - 1]
    J = G[:-1] + [r]
    if srpd.counts(G)[-1] < 220:
        H = G
        while H != J:
            assert H[-1]
            H = lower(H)
        stats['literal_exposures'] += 1
    return J


def invariant(M, G, f, P, Q=None):
    assert len(M) == len(f) and f[0] >= 2
    pts = f + [P] + ([] if Q is None else [Q])
    C = capacity(G)
    for x, y in combinations(pts, 2):
        assert x < y and C[x][y] >= 2
    for x, y in combinations(range(len(M)), 2):
        if M[x][y]:
            assert C[f[x]][f[y]] > f[M[x][y] - 1]


def simulate(M, G, f, P, script, l0):
    Q = len(G)
    invariant(M, G, f, P, Q)
    Z = [P + j * (Q - P) for j in range(1, len(script) + 1)]
    if Z:
        G = srpd.expand(expose(G, P, 2), len(script))[:Z[-1]]
    else:
        G = G[:P]
    for c, u, p in script:
        z = Z.pop()
        assert len(G) == z
        assert capacity(G)[P][z] >= 1
        G = lower(expose(G, f[u], 1))
        assert G[-1] == G[f[u] - 1]
        H = f[p] + 1
        G = srpd.expand(expose(G, f[c], H), 1)
        delta = z - f[c]
        f = f[:u] + [i + delta for i in f[c:]]
        P += delta
        Z = [j + delta for j in Z]
        G = G[:Z[-1] if Z else P]
        M, _ = prepare(M, c, u, p)
        invariant(M, G, f, P)
        stats['internal_preparations'] += 1
    assert 0 < l0 < len(M)
    P = f[-1]
    M, f = cut(M, l0), f[:l0]
    invariant(M, G, f, P, len(G))
    stats['simulated_rounds'] += 1
    stats['max_width'] = max(stats['max_width'], len(G))
    return M, G, f, P


def initial(n):
    return seed(n), srpd.expand(srpd.INITIAL, n + 3), list(range(2, n + 2)), n + 2


def proof_rounds():
    # All zero-, one- and two-preparation scripts at these starting widths.
    def walk(M, n, path):
        strict(M)
        if len(M) >= 2:
            simulate(*initial(n), path, rng.randrange(1, len(M)))
        if len(path) < 2:
            for move in moves(M):
                J, _ = prepare(M, *move)
                walk(J, n, path + [move])

    for n in range(2, 7):
        walk(seed(n), n, [])
    for _ in range(60):
        state = initial(rng.randrange(4, 8))
        for j in range(3):
            M = state[0]
            if not list(moves(M)):
                break
            move = rng.choice(list(moves(M)))
            J, _ = prepare(M, *move)
            state = simulate(*state, [move], rng.randrange(2, len(J)))
    for _ in range(120):
        G = initial(rng.randrange(1, 6))[1]
        for _ in range(6):
            if not G or len(G) > 22:
                break
            G = forward(G, rng.randrange(4))


def carry(M, J, f, n):
    assert f(n - 1) < len(J)
    for y in range(n - 1):
        assert f(y) < f(y + 1)
    for x, y in combinations(range(n), 2):
        v = M[x][y]
        assert J[f(x)][f(y)] >= v
        if v > 0:
            for a in range(v):
                assert J[f(x)][f(y)] >= f(a) + v - a


def split(M, c, k, y, N=1):
    t = len(M) - 1
    assert c <= y < t and N > 0
    J = M
    d = t - c
    q = [c + j * d for j in range(N + 1)]
    for j in range(N):
        J, _ = prepare(J, q[j], q[j + 1], k)
    f = lambda x: x if x < c else x + N * d
    J = cut(J, f(y) + 1)
    assert M[:t] and cut(M, t) == cut(J, t)
    carry(M, J, f, y + 1)
    for i, j in combinations(q, 2):
        assert J[i][j] >= k
    for x in range(t):
        for j in q[1:]:
            assert J[x][j] >= min(k, M[x][t])
            if x < c:
                assert J[x][j] >= M[x][c]
    stats['compiler_splits'] += 1
    return J, f, q


def panel(M, e, b):
    z, A, T, r, s, D, d = e
    assert 13 < z < A < T < r < s < D < d < b
    assert min(M[z][A], M[A][T], M[z][D], M[T][b]) > 13
    assert min(M[r][s], M[s][D], M[r][b]) > 0
    assert min(M[T][s], M[D][d]) > 14


def launch(M, e, b, c, N):
    panel(M, e, b)
    z, A, T, r, s, D, d = e
    t = len(M) - 1
    assert c < t and M[b][c] > 0 and M[b][t] > 13
    J, f, _ = split(M, z, 13, c)
    A1, g, _ = split(J, f(r), 0, f(d))
    a, x, y, p = f(T), g(f(r)), g(f(s)), g(f(D))
    A2, _, q = split(A1, p, 14, p, N)
    assert cut(A2, t) == cut(M, t)
    carry(M, A2, f, b + 1)
    panel(A2, list(map(f, e)), f(b))
    assert t == f(z) and f(b) < x < y < q[0]
    assert A2[a][y] > 14 and A2[x][y] > 0
    for j in q:
        assert A2[y][j]
        for h in range(t):
            assert A2[h][j] >= min(13, M[h][t])
    return A2, a, x, y, q


def issue_wake(M, a, x, y, z, w, k):
    t = len(M) - 1
    assert a < x < y < z < w < t and M[a][y] > 14
    assert M[x][y] and M[y][z] and M[y][t]
    J, _, _ = split(M, y, 0, y)
    B, f, _ = split(J, a, 14, w, k + 1)
    b = f(a)
    carry(M, B, f, w + 1)
    assert a + k <= b and z < b and B[x][b] and B[a][b] > 13
    assert cut(M, t) == cut(B, t)
    # The identity-prefix collection step can end at a genuine full successor.
    L, _, q = split(B, b, 14, b, 2) if B[b][-1] > 14 else (None, None, [])
    if L:
        assert L[a][q[1]] > 13 and L[x][q[1]]
    # Supply E0(b,terminal) by an explicit landing at f(a) whenever present.
    if B[b][-1]:
        U, g, _ = split(B, x, 0, z)
        assert b < g(x) and g(a) == a
        assert U[a][g(y)] > 14 and U[g(x)][g(y)] and U[g(y)][g(z)]
        assert U[a][b] > 13 and U[x][b]
        stats['wakes'] += 1


def compiler():
    for D in range(4):
        a = 14 + 7 * (2 * D + 2)
        M = seed(a + 2 * D + 6)
        x, b = 16, 16 + 7 * (2 * D + 1)
        cost = a + 2 * D + 2
        j = x + 2 * D + 1
        assert M[b][-1] > j
        J, _, q = split(M, a + 2 * D + 4, cost + 1, a + 2 * D + 4, 2)
        assert min(J[b][q[1]], J[b][q[2]]) > j
        A, f, _ = split(J, b, j, q[1])
        assert f(b) >= len(M) - 1 and A[f(b)][-1] > j
        for i in range(len(J) - 1):
            assert A[i][-1] >= min(j, J[i][-1])
        for c in (14, x, x + 1, b, b + 1, a):
            U, g, _ = split(J, c, 1, q[1])
            assert U[g(b)][-1] > g(x) + 2 * D + 1
    for d in range(4):
        M = seed(25 + d)
        e = list(range(14, 21))
        b, c = 21 + d, 22 + d
        A, a, x, y, q = launch(M, e, b, c, 5)
        for k in range(3):
            issue_wake(A, a, x, y, q[1], q[4], k)
    assert stats['wakes'] > 0


def target():
    G = srpd.expand(srpd.INITIAL, 5)
    for _ in range(11):
        G = lower(G)
    G = srpd.expand(G, 1)
    for _ in range(6):
        G = lower(G)
    assert G == [[], [1], [2, 2], [3, 3, 3], [2, 2], [1]]
    assert srpd.counts(G) == [1, 2, 4, 8, 4, 2]
    print('E =', G)
    return G


def diagonal(E):
    base = srpd.expand(E, 1)
    for H in range(3, 24):
        n = (H + 2) // 3
        L = 7 + 3 * n
        G = srpd.expand(srpd.expand(base, n), 4)
        C = capacity(G)
        for j in range(L + 1, L + 6):
            assert C[7][j] == 6
            assert all(C[i][j] == L for i in range(L + 1, j))
        f = [2, 3, 7] + list(range(8, H + 5)) + [L + 1, L + 2, L + 3]
        assert len(f) == H + 3
        M = [[0 if x != y else x + 1 for y in range(H + 3)] for x in range(H + 3)]
        for j in (H, H + 1, H + 2):
            M[2][j] = 2
            for i in range(H, j):
                M[i][j] = H
        strict(M)
        for c, u, p in moves(M):
            assert C[f[c]][f[u]] > f[p]
        J, F = prepare(M, 2, H + 2, 1)
        assert J[2][F(H)] and J[2][F(H + 2)]
        assert J[F(2)][F(H + 2)] == 2
        assert J[F(H)][F(H + 2)] > F(2)
        strict(J)
        stats['diagonal_tables'] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Run without -O')
    diagonal(target())
    proof_rounds()
    compiler()
    print(dict(stats))

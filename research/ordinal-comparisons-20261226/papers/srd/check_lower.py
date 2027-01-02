"""Check the protected-pair comparison in lower-E-to-A.md. Use python -B."""
from __future__ import annotations
from collections import Counter
from itertools import combinations
from random import Random

from check import capacity, cut, prepare, srpd, _complete, moves
from check_y import boot, round_y, stats as stats_y

stats = Counter()
rng = Random(20261226)


def seed(a, n):
    b, m = a + 1, a + 2
    G = [[] for _ in range(a)] + [[a], [a + 1] * (a + 1),
                                  [a + 2] * (a + 2), [a + 1] * (a + 1)]
    G = srpd.expand(G, n)
    T = boot(b, 4, True)
    script = [(m + 4 * j, m + 4 * j + 4, a) for j in range(n)]
    M = T[0]
    for c, u, p in script:
        M, _ = prepare(M, c, u, p)
    M = cut(M, len(M) - 1)
    if n <= 3:
        R = round_y(T, script)
        assert M == R[0]
    V = [[q] for q in range(a)] + [[b]]
    for j in range(n + 1):
        i = m + 4 * j
        V.extend([[i, i + 1], [i + 2], [i + 3]])
    check(a, G, M, V)
    return G, M, V


def check(a, G, M, V, hold=None):
    stats['invariants'] += 1
    assert len(G) == len(V) - 1 and V[-1][-1] == len(M) - 1
    C = capacity(G)
    P = [v[0] for v in V]
    if hold:
        P[hold[0]] = hold[1]
    assert all(i < j for i, j in zip(P, P[1:]))
    marks = [i for i, v in enumerate(V) if len(v) == 2]
    for i in marks:
        s, f = V[i]
        assert s < f and M[s][f] >= a
        assert len(G[i - 1]) <= a
        assert G[i] and G[i] == [i] * len(G[i])
        assert G[i + 1] == [i + 1] * (i + 1)
        assert all(C[i][j] <= a and not C[i + 1][j] and not C[i + 2][j]
                   for j in range(i + 3, len(C)))
    for x, y in combinations(range(a, len(C)), 2):
        for v in V[x]:
            for w in V[y]:
                assert v < w
                r = C[x][y]
                if len(V[x]) == 2 and v == V[x][0] and y <= x + 2:
                    r = min(r, a)
                if r:
                    assert M[v][w] > P[r - 1], (a, x, y, v, w, r, M[v][w], P[r-1])


def advance(a, state, n):
    G, M, V = state
    H, V = G, V[:]
    t = len(G)
    hold = None
    if t >= a + 2 and len(V[t - 2]) == 2:
        hold = t - 2, V[t - 2][0]
        V[t - 2] = [V[t - 2][-1]]
        stats['activations'] += 1
        if n:
            stats['positive_activations'] += 1
    if G[-1]:
        for j in range(n):
            c, p = H[-1][-1], len(H[-1]) - 1
            if hold:
                assert p == hold[0]
            if len(V[c]) == 2:
                assert p < a
                stats['hidden_payers'] += 1
            if c == a:
                stats['outer_cuts'] += 1
            q = hold[1] if hold else V[p][0]
            d = V[-1][-1] - V[c][0]
            M, _ = prepare(M, V[c][0], V[-1][-1], q)
            V = V[:-1] + [[x + d for x in v] for v in V[c:]]
            H = _complete(H)
            check(a, H, M, V, hold)
            stats['preparations'] += 1
    G = srpd.expand(G, n)
    assert H[:-1] == G
    V = V[:-1]
    if len(G) < a:
        stats['empty'] += 1
        return None
    M = cut(M, V[-1][-1] + 1)
    check(a, G, M, V)
    stats['max_width'] = max(stats['max_width'], len(M))
    return G, M, V


def test():
    def walk(a, state, depth):
        if depth and state and len(state[1]) < 43:
            for k in range(3):
                walk(a, advance(a, state, k), depth - 1)

    for a in range(1, 6):
        for n in range(4):
            state = seed(a, n)
            walk(a, state, 4)
        T = boot(a + 1, 4, True)
        for move in moves(T[0]):
            round_y(T, [move])
        # Combine a low outer cut, delayed weighted pulse and a high preparation.
        b = a + 1
        for q in range(b, b + 5):
            round_y(T, [(b, b + 3, 0), (b + 5, b + 6, q)])
        for _ in range(10):
            state = seed(a, rng.randrange(3))
            for k in range(20):
                if state is None:
                    break
                G, M, V = state
                n = rng.randrange(3)
                if G[-1] and len(M) + (V[-1][-1] - V[G[-1][-1]][0]) * n > 65:
                    n = 0
                state = advance(a, state, n)
    assert stats['outer_cuts'] and stats['hidden_payers']


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    test()
    print(dict(stats))
    print(dict(stats_y))

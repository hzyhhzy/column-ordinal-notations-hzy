"""Finite checks of the Y parent moves in common-lower.md. Use python -B."""
from __future__ import annotations
from collections import Counter
from itertools import combinations
from random import Random
from check import prepare, moves, cut, strict


stats = Counter()
rng = Random(20261226)
# Column representation (tuple of ordinary parents, optional high root).


def linked(G, c, x, q):
    while x > c and len(G[x][0]) > q:
        x = G[x][0][q]
    return x == c


def step(G, n):
    """Literal flat-star rule, reproducing the active forest in high steps."""
    t = len(G) - 1
    P, H = G[t]
    if not P or not n:
        return G[:-1]
    c = P[-1] if H is None else H
    d = t - c
    h = len(P) - 1
    assert H is None or len(G[c][0]) == h
    active = [x for x in range(c + 1, t) if H is not None and linked(G, c, x, h)]
    active = set(active)
    J = G[:-1]
    for j in range(1, n + 1):
        def f(i, k=j):
            return i if i is None or i < c else i + k * d
        prefix = tuple(f(i, j - 1) for i in P[:h])
        if H is None:
            R, C = G[c]
            assert len(R) >= h
            J.append((prefix + R[h:], C))
        else:
            J.append((prefix + (f(c, j - 1),) * j, None))
        for x in range(c + 1, t):
            R, C = G[x]
            S = tuple(f(i) for i in R)
            if x in active:
                S = S[:h] + (S[h],) * j + S[h:]
            J.append((S, f(C)))
    stats['Y_steps'] += 1
    stats['max_width'] = max(stats['max_width'], len(J))
    return J


def expose(G, c, q):
    """Accelerate repeated D at the last position. Check literal behavior on small examples."""
    assert len(G) - 1 > c and linked(G, c, len(G) - 1, q)
    R = (G[-1][0][:q] + (c,), None)
    if len(G) <= 80:
        H = G
        for _ in range(90):
            if H[-1] == R:
                stats['literal_D_exposures'] += 1
                break
            H = step(H, 1)[:len(H)]
    stats['exposures'] += 1
    return G[:-1] + [R]


def counts(G):
    data = []
    for P, H in G:
        R = [1 + int(H is not None)]
        for q, p in reversed(list(enumerate(P))):
            R.insert(0, R[0] + data[p][q])
        data.append(R)
    return [r[0] for r in data]


START = [((), None), ((0,), 0), ((1,), None), ((0,), None),
         ((3, 3), 3), ((4, 3), 3), ((5, 3), None), ((3, 3), None),
         ((7, 7, 7), 7), ((8, 7, 7), 7), ((9, 7), None), ((7, 7, 7), 7)]


def boot(b, n, extra=False):
    assert counts(START) == [1, 3, 4, 2, 5, 8, 10, 4, 9, 14, 17, 9]
    G = step(START, b)
    assert counts(G)[-4:] == [4 * 2**b, 8 * 2**b + 1, 12 * 2**b + 2, 14 * 2**b + 3]
    g = len(G) - 4
    F = g - 4
    G = step(G, 1)
    G = step(expose(G, g + 2, 0), 1)[:len(G)]
    width = len(G) - 1 - g
    G = step(G, n)
    f = [None] * b + [F] + [g + j * width for j in range(1, n + 1)]
    Q = [None] * b + [x + 1 for x in f[b:]]
    G = G[:Q[-1] + 1]
    M = [[i + 1 if i == j else 0 for j in range(len(f))] for i in range(len(f))]
    for i, j in combinations(range(b, len(f)), 2):
        M[i][j] = b + (i > b)
    bank = {g: (1, g + 1, g + 2, g + 3)}
    if extra:
        f.insert(b, F - 4)
        Q.insert(b, F - 3)
        M = [[i + 1 if i == j else 0 for j in range(len(f))] for i in range(len(f))]
        for i, j in combinations(range(b, len(f)), 2):
            M[i][j] = 1 if i == b else b if i == b + 1 else b + 2
        bank[g] = (2, g + 1, g + 2, g + 3)
    return M, G, f, Q, bank, b


def rows(G, x, bank):
    """Actual rows at weighted coordinates with their roots and interval ends."""
    out = []
    for q in range(len(G[x][0])):
        g = x
        while q < len(G[g][0]):
            g = G[g][0][q]
        assert G[g][1] is None and len(G[g][0]) == q
        w = bank[g][0] if g in bank else 1
        end = len(out) + w - 3
        out.extend([(q, g, end)] * w)
    return out


def invariant(M, G, f, Q, bank, b, Z=(), donors=None):
    strict(M)
    assert len(f) == len(M) == len(Q)
    assert (Z[-1] if Z else Q[-1]) == len(G) - 1
    pts = f[b:]
    assert all(i < j and linked(G, i, j, 1) for i, j in combinations(pts, 2))
    assert all(G[i][1] is None and len(G[i][0]) >= 2 for i in pts)
    for j in range(b, len(f) - bool(Z)):
        assert f[j] < Q[j] < (len(G) if j + 1 == len(f) else f[j + 1])
        assert linked(G, f[j], Q[j], 1)
    assert all(i < j and linked(G, i, j, 0) for i, j in zip([pts[-1]] + list(Z), Z))
    active = set()
    for y in range(b + 1, len(f)):
        data = rows(G, f[y], bank)
        for x in range(b, y):
            for i in range(M[x][y]):
                q, g, r = data[i + 2]
                assert linked(G, f[x], f[y], q)
                if i < b:
                    assert q == i + 2
                    continue
                w, U, V, X = bank[g]
                h = len(G[g][0])
                assert q == h and h >= b + 2 and f[r] < g < U < V < X < f[x]
                assert linked(G, g, f[x], h) and linked(G, U, f[x], 0)
                assert linked(G, U, f[y], 0) and linked(G, g, f[y], h)
                assert G[U] == ((g,) * (h + 1), g)
                assert G[V] == ((U,) + (g,) * h, g)
                assert G[X][0][0] == V and G[X][1] is None
                assert linked(G, f[r], g, 1)
                if donors is None:
                    assert linked(G, f[r], X, 1)
                else:
                    assert donors[-1] < f[b] and linked(G, donors[0], X, 1)
                assert not any(g <= j <= X for j in pts)
                active.add(g)
    assert all(bank[g][3] < t for g, t in combinations(sorted(active), 2))
    return {g: bank[g] for g in active}


def transport(bank, c, d):
    return {g + d: (w, U + d, V + d, X + d) for g, (w, U, V, X) in bank.items() if g >= c}


def pulse(G, f, Q, Z, bank, g, r, donors=None):
    w, U, V, X = bank[g]
    if donors is None:
        d = f[r]
    else:
        i = max(i for i, c in enumerate(donors) if linked(G, c, X, 1))
        if i == 0:
            raise ValueError("The stored donor budget is exhausted.")
        d = donors[i]
        stats["max_donor_depth"] = max(stats["max_donor_depth"], len(donors)-i)
    z = Z.pop()
    assert w > 1 and z + 1 == len(G)
    p = z - U
    G = step(expose(G, U, 0), 1)[:X + p + 1]
    Y = X + p
    G = step(expose(G, d, 1), 1)[:Y + 2]
    G = step(expose(G, V + p, 0), 1)[:Y + 2]
    assert G[-1][1] == g and G[-1][0][0] == z
    width = len(G) - 1 - g
    delta = (w - 1) * width
    G = step(G, w - 1)
    shift = lambda i: i if i is None or i < g else i + delta
    Z = list(map(shift, Z))
    f = list(map(shift, f))
    Q = list(map(shift, Q))
    bank[g] = (1, U, V, X)
    A = {t: info for t, info in bank.items() if t < g}
    A.update(transport(bank, g, delta))
    for j in range(w - 1):
        a = j * width
        A[g + a] = (1, z + a, V + p + a, Y + a)
    stats['pulses'] += 1
    stats['max_weight'] = max(stats['max_weight'], w)
    return G[:Z[-1] + 1], f, Q, Z, A


def round_y(state, script, keep=None, donors=None):
    M, G, f, Q, bank, b = state
    bank = invariant(*state, donors=donors)
    Z = [f[-1] + j * (Q[-1] - f[-1]) for j in range(1, 2 * len(script) + 1)]
    if Z:
        G = step(expose(G, f[-1], 1), len(Z))[:Z[-1] + 1]
    for c, u, p in script:
        bank = invariant(M, G, f, Q, bank, b, Z, donors)
        q, g, r = rows(G, f[u], bank)[p + 2]
        if g in bank and bank[g][0] > 1:
            G, f, Q, Z, bank = pulse(G, f, Q, Z, bank, g, r, donors)
            bank = invariant(M, G, f, Q, bank, b, Z, donors)
        else:
            Z.pop()
            G = G[:Z[-1] + 1]
        q, g, r = rows(G, f[u], bank)[p + 2]
        assert r == p
        G = step(expose(G, f[u], 0), 1)[:len(G)]
        assert G[-1] == G[f[u]]
        G = step(expose(G, f[c], q), 1)
        d = Z.pop() - f[c]
        plus = {root for x, y in combinations(range(b, len(f)), 2) if c < M[x][y]
                for root in [rows(G, f[y], bank)[c + 2][1]]}
        A = transport(bank, f[c], d)
        for root in plus:
            w, U, V, X = A[root + d]
            A[root + d] = (w + u - c, U, V, X)
        bank.update(A)
        f = f[:u] + [i + d for i in f[c:]]
        Q = Q[:u] + [i + d for i in Q[c:]]
        Z = [i + d for i in Z]
        if Z:
            G = G[:Z[-1] + 1]
        M, _ = prepare(M, c, u, p)
        stats['preparations'] += 1
    if keep is None:
        keep = len(M) - 1
    assert b < keep < len(M)
    f, Q, M = f[:keep], Q[:keep], cut(M, keep)
    G = G[:Q[-1] + 1]
    bank = invariant(M, G, f, Q, bank, b, donors=donors)
    stats['rounds'] += 1
    return M, G, f, Q, bank, b


def tests():
    for b in range(2, 7):
        for n in range(1, 5):
            T = boot(b, n)
            for m in moves(T[0]):
                round_y(T, [m])
    for b in (2, 4):
        k = b + 2
        for i in range(b, k + 1):
            T = boot(b, 3)
            T = round_y(T, [(b, k, 1), (k + 1, k + 2, i)])
            assert T[4]
    # Renew the first, middle and final roots of a previously split interval.
    for c in (2, 3, 4):
        prev = stats['pulses']
        T = round_y(boot(2, 4), [(2, 4, 1), (5, 6, 2)])
        round_y(T, [(c, 7, 0), (13 - c, 14 - c, c)])
        assert stats['pulses'] == prev + 2
    for _ in range(80):
        T = boot(rng.randint(2, 4), rng.randint(2, 4))
        for j in range(3):
            if not list(moves(T[0])) or len(T[1]) > 2000:
                break
            script, M = [], T[0]
            for _ in range(rng.randint(1, 3)):
                m = rng.choice(list(moves(M)))
                script.append(m)
                M, _ = prepare(M, *m)
            T = round_y(T, script, rng.randrange(T[5] + 1, len(M)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Run without -O')
    tests()
    print(dict(stats))

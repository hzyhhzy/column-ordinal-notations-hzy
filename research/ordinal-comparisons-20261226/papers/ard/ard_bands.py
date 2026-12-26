"""Finite audit of ARD-bands.md. Execute with python -B papers/ard/ard_bands.py.
The verifier imports only the existing ARD and ARD2 kernels from refs.
It checks every conditional down step on bounded charts, then uses the
proved path-profile macro for large charts. No mathematical ordinal oracle.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import random
import sys
from collections import Counter
from pathlib import Path

sys.dont_write_bytecode = True
from check import all_columns, ard2, load, NOTATIONS

ard = load("ard_reference", "ARD/ard.py")
ARD, ARD2 = ard.AnchoredRows, ard2.ARD2
U, V = (0, 0), (0, 1)
TOP = float("inf")
MAX = (TOP, TOP)
rng = random.Random(0x7e213)
cnt = Counter()


def normal(e, j):
    k, p, t = e
    return (TOP if k == j else k, TOP if t == j else t)


def raw(P, y, j):
    k, t = P
    return (j if k == TOP else k, y, j if t == TOP else t)


def profile(cols, j):
    # Maximal bottleneck for a path ending at j.
    best = [None] * j + [MAX]
    for z in reversed(range(j + 1)):
        if best[z] is None:
            continue
        for e in cols[z]:
            v = e[1]
            q = min(normal(e, z), best[z])
            if best[v] is None or best[v] < q:
                best[v] = q
    return best


def active(cols, j, v, P):
    x = profile(cols, j)[v]
    return x is not None and x >= P


def test_chain(G):
    rows = []
    for j in range(len(G.columns)):
        row = profile(G.columns, j)
        for b in range(j):
            if row[b] is None:
                continue
            for a in range(b):
                if row[a] is not None:
                    assert rows[b][a] is not None and rows[b][a] >= min(row[b], row[a])
                    cnt["chain_triples"] += 1
        rows.append(row)


def prefix(G, top):
    return type(G)(G.columns[:top + 1])


def down(G):
    return prefix(G[1], len(G.columns) - 1)


def rfl(G):
    j = len(G.columns) - 1
    c = G.columns[j][-1][1]
    def move(i):
        return i if i < c else i + j - c
    return type(G)(down(G).columns + tuple(
        tuple(tuple(move(i) for i in edge) for edge in col)
        for col in G.columns[c + 1:]))


def floor_price(x, Q, v, j, self):
    # Largest legal price <Q for a direct edge from v to j of weight at most x.
    if x is None or Q == U:
        return None
    if self:
        p = ard2.predecessor(raw(Q, v, j), j)
        return min(x, normal(p[0], j))
    pred = (Q[0], Q[1] - 1) if Q[1] else (Q[0] - 1, v)
    t, u = min(x, pred)
    return (v, v) if t > v else (t, min(v, u))


def expose(G, v, Q):
    j = len(G.columns) - 1
    weights = profile(G.columns, j)
    assert v < j and weights[v] is not None and weights[v] >= Q
    edges = [raw(Q, v, j)]
    for a in range(v + 1, j):
        price = floor_price(weights[a], Q, a, j, type(G) is ARD2)
        if price is not None:
            edges.append(raw(price, a, j))
    H = type(G)(G.columns[:-1] + (tuple(edges),))
    assert H.columns[-1][-1] == raw(Q, v, j)
    cnt["exposures"] += 1
    return H


def compact_tests():
    # The FS identity does not rely on the chain invariant.
    for cls in (ARD, ARD2):
        def cols(j):
            for col in all_columns(j):
                if cls is ARD2 or all(k <= p and t <= p for k, p, t in col):
                    yield col
        for j in range(1, 4):
            for prefix_cols in itertools.product(*(list(cols(i)) for i in range(j))):
                for k, last in enumerate(cols(j)):
                    if j == 3 and cls is ARD2 and k % 97:
                        continue
                    if not last:
                        continue
                    G = cls(prefix_cols + (last,))
                    H = G
                    for n in range(1, 4):
                        H = rfl(H)
                        assert H.columns[:-1] == G[n].columns
                        cnt["rfl_blocks"] += 1
    # On reachable diagrams, check the chain invariant and the exposure
    # macro against the explicit finite trajectory of the last column.
    for cls in (ARD, ARD2):
        initial = {cls.seed(n) for n in range(2, 6)}
        test = set(initial)
        for depth in range(5):
            test.update(H for G in tuple(test) for i in range(4)
                        if G.columns and G.columns[-1]
                        if 2 <= len((H := G[i]).columns) <= 5)
        for G in test:
            test_chain(G)
            j = len(G.columns) - 1
            reachable = {}
            H = G
            while H.columns[-1]:
                e = H.columns[-1][-1]
                reachable.setdefault((e[1], normal(e, j)), H)
                donor = profile(H.columns, e[1])
                H2 = down(H)
                W = profile(H2.columns, j)
                assert all(z is None or W[b] is not None and z <= W[b]
                           for b, z in enumerate(donor[:-1]))
                H = H2
                cnt["direct_down"] += 1
            W = profile(G.columns, j)
            for v in range(j):
                for k, t in itertools.product(range((j if cls is ARD2 else v) + 1), repeat=2):
                    Q = normal((k, v, t), j)
                    if W[v] is not None and W[v] >= Q:
                        Z = expose(G, v, Q)
                        assert reachable[v, Q] == Z, (cls, G, v, Q, reachable[v,Q], Z)
                        cnt["macro_exact"] += 1
            cnt["compact_" + cls.__name__] += 1


def start(mode):
    if mode == 0:
        r = 1 + rng.randrange(5)
        p = 2 * r + 2
        G = ARD.seed(2)[p + 5]
        d = [p, p + 2]
        edges = [(0, 1, (2 * r, 0))]
    elif mode == 1:
        G = ARD2.seed(8)
        d = [2, 4]
        edges = [(0, 1, MAX)]
    elif mode == 2:
        G = ARD2.seed(2)[1][14]
        d = [7, 9, 11]
        edges = [(0, 1, (0, 6)), (1, 2, (TOP, 7))]
    else:
        G = ARD.seed(2)[24]
        d = list(range(7, 22, 2))
        edges = [(0, 6, (0, 2)), (5, 6, (0, 2)), (6, 7, (17, 17))]
    cnt["starts_" + str(mode)] += 1
    return G, d, edges, len(d) - 1, d[-1] + 2


def audit(G, d, edges, mark, S, k):
    assert len(G.columns) == S + k + 1 and d[-1] + 1 < S
    assert d[0] > 1
    rows = {}
    def path(a, b, q):
        if b not in rows:
            rows[b] = profile(G.columns, b)
        w = rows[b][a]
        assert a < b and w is not None and w >= q
    for i, a in enumerate(d):
        path(a, a + 1, V)
        if i:
            assert a - d[i-1] >= 2
            path(d[i-1] + 1, a, V)
    path(d[-1] + 1, S, U)
    path(d[mark], S, V)
    for i in range(k):
        path(S + i, S + i + 1, U)
    for a, b, q in edges:
        assert q > V
        assert all(t <= d[a] or (type(G) is ARD2 and t == TOP) for t in q)
        path(d[a], d[b], q)
        cnt["positive_checks"] += 1
    cnt["max_width"] = max(cnt["max_width"], len(G.columns))
    cnt["max_points"] = max(cnt["max_points"], len(d))
    if len(G.columns) <= 35:
        test_chain(G)


def sample_price(cls, bound):
    def slot():
        return TOP if cls is ARD2 and rng.randrange(6) == 0 else rng.randrange(bound + 1)
    return max((0, 2), (slot(), slot()))


def exercise(mode):
    G, d, edges, mark, S = start(mode)
    audit(G, d, edges, mark, S, 1)
    cls = type(G)
    for phase in range(2):
        old = G
        k = rng.randint(1, 3)
        G = expose(G, S, V)[k]
        audit(G, d, edges, mark, S, k)
        while k:
            if rng.randrange(3):
                c, u, cap = rng.choice(edges)
            else:
                c, u, cap = max(edges, key=lambda e: e[2])
            q = min(cap, sample_price(cls, d[c])) if rng.randrange(3) else cap
            if q < cap:
                cnt["discounts"] += 1
            if u + 1 < len(d):
                cnt["interior"] += 1
            if q[0] == TOP:
                cnt["self_first"] += 1
            if q[1] == TOP:
                cnt["self_last"] += 1
            x = len(G.columns) - 1
            a, v = d[c], d[u]
            D = x - a
            def f(i):
                return i if i < c else i + u - c
            def shift(Q):
                return tuple(z if z < a or z == TOP else z + D for z in Q)
            H = down(expose(G, v, U))
            assert [(p, normal((t,p,r),x)) for t,p,r in H.columns[x]] == [
                (p, normal((t,p,r),v)) for t,p,r in G.columns[v]]
            G = expose(H, a, q)[1]
            right = [(f(i), f(j), shift(Q)) for i, j, Q in edges]
            left = [e for e in edges if e[1] < u]
            end = []
            for i, j, Q in edges:
                if j == u:
                    # Any strict discount affordable with old support. Ordinary
                    # coordinates use the source bound, including for ARD2.
                    if Q < q:
                        z = Q
                    else:
                        z = max((t for t in ((0, 2),) + tuple(
                            sample_price(cls, d[i]) for _ in range(6)) if t < q),
                            default=None)
                    if z is not None:
                        end.append((i, u, z))
            edges = right + left + end
            d = d[:u] + [y + D for y in d[c:]]
            mark = f(mark)
            S += D
            k -= 1
            cnt["payments_" + str(mode)] += 1
            audit(G, d, edges, mark, S, k)
        if mark == 0:
            break
        G = prefix(expose(G, d[mark], V)[1], S + 1)
        assert G < old
        mark -= 1
        cnt["resets"] += 1
        audit(G, d, edges, mark, S, 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    compact_tests()
    for i in range(4):
        for _ in range(52):
            exercise(i)
    out = dict(cnt)
    out["sha256"] = {p: hashlib.sha256((NOTATIONS / p).read_bytes()).hexdigest()
                     for p in ("ARD/ard.py", "ARD2/ard2.py")}
    data = json.dumps(out, indent=2, sort_keys=True)
    if args.save:
        Path(__file__).with_name("ard-bands-results.json").write_text(data + "\n", encoding="utf-8")
    print(data)


if __name__ == "__main__":
    main()

"""Finite replay checks. python -B check_layers.py"""
from collections import Counter
from pathlib import Path
from random import Random
import sys
import time
from layers import chain, control, covers, expand, simulate, mcs

root = Path(__file__).resolve().parents[4] / 'notations'
sys.path.insert(0, str(root / 'RPD'))
sys.path.insert(0, str(root / 'SRPD'))
from rpd import RPD
import srpd

stats = Counter()
deadline = time.monotonic() + 35


def replay(cut, word):
    if cut[-1] == word:
        return
    if len(cut) > 36 or sum(map(len, cut)) > 140:
        stats['skipped'] += 1
        return
    for _ in range(45):
        if cut[-1] == word:
            stats['replays'] += 1
            return
        assert cut[-1]
        temp = mcs.fs(cut, 1)
        while len(temp) > len(cut):
            temp = mcs.fs(temp, 0)
        assert mcs.key(temp) < mcs.key(cut)
        cut = temp
        stats['physical_steps'] += 1
        if len(cut[-1]) > 120:
            break
    stats['skipped'] += 1


def rpd_covers(a, g):
    assert len(g.columns) == len(a) + 1
    for j, col in enumerate(a):
        target = set(g.columns[j + 1])
        for t, row in enumerate(col):
            for p, h in row:
                assert (t, p + 1, h) in target


def rpd_step(a, g, n):
    if not n or control(a) is None:
        return g[0]
    t, c, k = control(a)
    for _ in range(1024):
        actual = max(g.columns[-1], key=lambda e: (e[0], e[2], e[1]))
        if actual == (t, c + 1, k):
            return g[n]
        if _ < 24:
            w = len(g.columns)
            g = g[1]
            while len(g.columns) > w:
                g = g[0]
        else:
            # Same-width replacement in the original RPD definition, §6.
            u, p, h = actual
            left = tuple(e for e in g.columns[-1] if (e[0], e[2]) < (u, h))
            g = RPD(g.columns[:-1] + (left + g.columns[p],))
            stats['rpd_formula'] += 1
        stats['rpd_pre'] += 1
    stats['rpd_capped'] += 1
    return None


def plain(a):
    return [[p + 1 for p, k in group[0] for h in range(k+1)
             if not any(v > p and u >= h for v, u in group[0])] for group in a]


def test(d, seed_n, rng):
    a = chain(d, seed_n)
    x = mcs.fs(mcs.seed(d), seed_n)
    g = RPD.seed(d - 1)[seed_n + 1]
    if d == 1:
        assert plain(a) == srpd.expand(srpd.INITIAL, seed_n + 1)
    for _ in range(20):
        assert time.monotonic() < deadline
        assert covers(a, x, d)
        if g is not None:
            rpd_covers(a, g)
            stats['rpd_states'] += 1
        if not a or len(a) > 13 or sum(map(len, x)) > 320:
            break
        ctrl = control(a)
        n = rng.choice((0, 1, 1, 1, 2, 3)) if ctrl else 0
        if n:
            t, c, k = ctrl
            stats['positive'] += 1
            if t < d - 1:
                stats['below_top'] += 1
                if any(a[c][t+1:]):
                    stats['higher_returned'] += 1
            if k and d > 1:
                stats['pre_lower'] += 1
        b = expand(a, n)
        y = simulate(a, x, n, d, replay)
        assert b < a and mcs.key(y) < mcs.key(x)
        if n:
            assert expand(a, n+1)[:len(b)] == b
            assert simulate(a, x, n+1, d)[:len(y)] == y
        if d == 1:
            assert plain(b) == srpd.expand(plain(a), n)
            stats['srpd_steps'] += 1
        if g is not None and len(a) <= 8:
            g = rpd_step(a, g, n)
        else:
            g = None
        a, x = b, y
        stats['steps'] += 1


def missing_lower_ancestor():
    a = chain(2, 2)
    g = mcs.fs(mcs.seed(2), 2)
    for n in (2, 1, 2, 1, 1, 0, 0, 0, 0):
        g = simulate(a, g, n, 2)
        a = expand(a, n)
        assert covers(a, g, 2)
    assert len(a) == 8
    assert a[6] == (((5, 1),), ())
    assert a[7] == (((6, 0),), ((6, 0),))
    assert expand(a, 1)[7] == (((6, 0),), ())


if __name__ == '__main__':
    missing_lower_ancestor()
    rng = Random(1271)
    for d in range(1, 6):
        for i in range(50):
            test(d, i % 6 + 1, rng)
    print(dict(stats))

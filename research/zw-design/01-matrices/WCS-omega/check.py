"""Bounded, independent tests of the WCS presentation.

The oracle uses only the forward definition. It builds a separate token
table for each column. Small cases also use a literal path enumerator.
Never attempt a long descent.
"""
from itertools import product
from collections import Counter
from random import Random
from time import monotonic
import wcs as W

TIME_LIMIT = 45
SEED = 20261212
BOUND = 34


def view(a, i):
    # Reverse scan of all earlier positions. Do not use wcs.slots.
    out = []
    for j in range(i, 0, -1):
        if j == i:
            out.insert(0, j)
            i = a[j][2]
    assert i == 0
    return out


def oracle(a, *, layers=True, output=None):
    """Return the set of unfiltered links from the forward token tables."""
    n = len(a)
    visible = [view(a, i) for i in range(n)]
    incoming = [set() for _ in a]
    tokens = [set() for _ in a]
    for i in range(1, n):
        h, k, b, s, pairs = a[i]
        incl0 = pairs + ((0, 0),)
        old = incoming[b].copy()
        for t, p, u, f, g in tokens[s]:
            for l, e in pairs:
                if l == f:
                    for w, v in incl0:
                        if w == g:
                            old.add((t, p, u, e, v))
        incoming[i] = old
        tokens[i] = old.copy()
        for p in visible[i]:
            if a[p][2] == a[p][3]:
                for u in [0] + visible[i]:
                    if a[u][1] == a[p][1]-1:
                        tokens[i].add((i, p, u, p, u))
    result = {(a[p][3], a[p][4]) for p in visible[-1]}
    for t, p, u, f, g in incoming[-1]:
        if p != f or (not layers and a[p][1] > 1):
            continue
        m = {(w, w) for w in visible[p][:-1]}
        if u:
            m.add((u, g))
        rel = (t, tuple(sorted(m)))
        if output is not None:
            output.append((rel, p, u, g))
        result.add(rel)
    return result


def by_paths(a):
    """Enumerate every raw path to the endpoint, maintaining a whole relation."""
    endpoint = len(a)-1
    visible = [view(a, i) for i in range(len(a))]
    out = set()
    visits = 0

    def walk(x, suffix):
        nonlocal visits
        visits += 1
        assert visits <= 20000
        for i in visible[x]:
            t, m = a[i][3:]
            if x == endpoint:
                out.add((t, m))
            rel = {(s, z) for s, y in m for w, z in suffix if y == w}
            for p, f in rel:
                if f == p and a[p][2] == a[p][3]:
                    diag = {(s, s) for s in visible[p][:-1]}
                    if a[p][1] == 1:
                        out.add((t, tuple(sorted(diag))))
                    else:
                        for u, v in rel:
                            if a[u][1] == a[p][1]-1:
                                out.add((t, tuple(sorted(diag | {(u, v)}))))
            walk(t, rel)
    walk(endpoint, {(x, x) for x in visible[-1]})
    return out


def predecessor(h, i):
    layer, row = h
    if row >= 2:
        return layer, row-1
    if layer == 1:
        return 0, 0
    return layer-1, i+1


def reference(a, n, paths, stats):
    if not a or n == 0 or not any(a[-1][0]):
        return a[:-1]
    x = len(a)-1
    h = a[-1][0]
    new = predecessor(h, 0)
    limit = max(1, new[0])
    choices = set()
    for t, rel in paths:
        if a[t][0] >= h:
            m = tuple(pair for pair in rel if a[pair[1]][1] <= limit)
            for z in view(a, x):
                if a[z][1] <= limit:
                    choices.add((z, -t, m))
    selected = sorted(choices)
    cols = list(a)
    cols[-1] = (new,) + a[-1][1:]
    last = x
    for j in range(1, n):
        row = predecessor(h, j)
        old = max(1, cols[last][0][0])
        ids = tuple((p, p) for p in view(cols, last) if cols[p][1] <= old)
        cols.append((row, min(limit, j), last, last, ids))
        last = len(cols)-1
        if j <= len(selected):
            stats['returned'] += 1
            z, neg, m = selected[j-1]
            rev = sorted([(v, u) for u, v in m] + [(z, len(cols))])
            cols.append((a[-neg][0], a[z][1], -neg, x, tuple(rev)))
    return tuple(cols)


def valid(a):
    if a:
        assert a[0] == ((0, 0), 0, 0, 0, ())
    for i, (h, k, b, t, pairs) in enumerate(a[1:], 1):
        d, r = h
        assert (d > 0 and r > 0) or (d == r == 0)
        assert 0 <= b <= t < i and k > 0 and 1 in view(a, i)
        assert tuple(sorted(set(pairs))) == pairs
        assert len(pairs) <= i
        for p, q in pairs:
            assert p in view(a, t) and q in view(a, i)
            assert a[p][1] == a[q][1] <= max(1, a[t][0][0])


def check(a, stats, seen):
    valid(a)
    c = W.counts(a)
    assert seen.setdefault(c, a) == a
    assert W.from_counts(c) == a, (c, a, W.from_counts(c))
    assert W.expand(a, 0) == a[:-1]
    stats['words'] += 1
    stats['max_width'] = max(stats['max_width'], len(a))
    tests = [0, 1, 2, 3, 5]
    ref = set()
    if a and a[-1].height != W.BOTTOM:
        all_p = []
        ref = oracle(a, output=all_p)
        assert set(W.links(a)) == ref, (a, set(W.links(a)) ^ ref)
        stats['links'] += 1
        if len(a) <= 9:
            assert ref == by_paths(a)
            stats['all_paths'] += 1
        without = None
        for (t, m), p, u, v in all_p:
            if u and a[t][0] >= a[-1][0]:
                stats['high'] += 1
                if u != v:
                    stats['moving'] += 1
                if u > p:
                    stats['late'] += 1
                if without is None:
                    without = oracle(a, layers=False)
                if (t, m) not in without:
                    stats['novel'] += 1
    prev = None
    for n in tests:
        r = W.expand(a, n)
        assert r == reference(a, n, ref, stats)
        if a:
            assert W.counts(r) < c
        if prev is not None:
            assert r[:len(prev)] == prev
            if a and a[-1].height != W.BOTTOM:
                assert len(r) > len(prev)
                assert W.counts(r)[len(a)-1] == c[-1]-1
                assert len(r) <= len(a)+2*(n-1)
        stats['checks'] += 1
        prev = r


def corpus():
    # Exhaustive short paths, then a fixed set of bounded paths.
    todo = {W.seed(i) for i in range(9)}
    seen = set()
    for _ in range(6):
        new = set()
        for a in sorted(todo):
            if a not in seen:
                seen.add(a)
                yield a
                for n in range(4):
                    b = W.expand(a, n)
                    if b not in seen:
                        new.add(b)
        todo = new
    rng = Random(SEED)
    for _ in range(460):
        a = W.seed(rng.randint(3, 11))
        for _ in range(14):
            if not a:
                break
            if a not in seen:
                yield a
                seen.add(a)
            n = rng.choice([0, 1, 1, 2, 2, 3, 4, 5, 6])
            if len(a)+2*n > BOUND:
                n = rng.choice([0, 0, 1])
            a = W.expand(a, n)
            if n > 1 and a and rng.randrange(3) == 0:
                a = a[:-1]


def inversion(stats):
    # Even accepted words not generated by our short paths must round-trip.
    for length in range(6):
        for tail in product(range(1, 6), repeat=length):
            word = (1,) + tail
            try:
                a = W.from_counts(word)
            except ValueError:
                stats['rejected'] += 1
            else:
                assert W.counts(a) == word
                valid(a)
                stats['accepted'] += 1
    for bad in [(0,), (-2,), (2,), (1, 0), (1, True), (1, 1, 2), (1, 5, 10000)]:
        try:
            W.from_counts(bad)
        except ValueError:
            pass
        else:
            raise AssertionError(bad)


if __name__ == "__main__":
    start = monotonic()
    stats, seen = Counter(), {}
    for word in corpus():
        assert monotonic()-start < TIME_LIMIT, "test timeout"
        check(word, stats, seen)
    inversion(stats)
    assert stats['novel'] > 0 and stats['moving'] > 0
    print(dict(stats))

"""Single-thread bounded audit of the physical claims in aligned-controls-z3.zh-CN.md.

Checks original FS and grouped FS separately. Does not implement ordinal reflection.
"""
from collections import Counter
from random import Random
from time import monotonic
import mcs
import mcs_group

stats = Counter()


def heads(a):
    base = []
    for j, word in enumerate(a):
        is_open = bool(word and word[0][0] == word[0][1][0][0] + 1)
        base.append(base[-1] if is_open else j)
        if is_open:
            assert word[0] == (base[j] + 1, ((base[j], j),))
        for h, g in word[int(is_open):]:
            c = g[0][0]
            p, end = g[-1]
            assert end == j and h <= c and c == base[c]
            assert base[c] < base[j] and base[p] < base[j]
            assert j - base[j] == p - base[p]
            assert g[-(j - base[j] + 1):] == tuple(
                (base[p] + i, base[j] + i) for i in range(j - base[j] + 1))
            assert not h or base[h - 1] < c
    return base


def kind(w, j, base):
    h, g = w
    if h == g[0][0] + 1:
        return 'open'
    return 'aligned' if len(g) == j - base[j] + 1 else 'cross'


def detail(a, b, n, grouped):
    base = heads(a)
    new_base = heads(b)
    if not a or n == 0 or not a[-1]:
        assert b == a[:-1]
        stats['delete'] += 1
        return
    j = len(a) - 1
    label = kind(a[-1][-1], j, base)
    stats[label] += 1
    if label == 'cross':
        assert not grouped
        return
    u = j - base[j]
    h, g = a[-1][-1]
    c, p = g[0][0], g[-1][0]
    span = j - p
    assert g == tuple((i, i + span) for i in range(c, p + 1))
    if label == 'aligned' and u:
        stats['multiple'] += 1
    if label == 'open':
        assert c == p and span == u and len(a[-1]) == 1
    else:
        assert span == base[j] - c
    assert len(b) == j + n * span
    assert b[:j] == a[:j]
    assert len(b) - new_base[-1] == u if u else new_base[-1] < j + n * span

    def shifted(item, k):
        h0, f = item
        def tr(x):
            return x if x < c else x + k * span
        return (tr(h0 - 1) + 1 if h0 else 0,
                tuple((tr(x), tr(y)) for x, y in f))

    def ends(w):
        r = ()
        for h0, f in w:
            r = mcs.end(r, mcs.level(h0, f))
            yield r

    for k in range(1, n + 1):
        for i in range(p, j):
            q = i + k * span
            assert new_base[q] == base[i] + k * span
            old, exponent, src = (a[-1][:-1], k - 1, j) if i == p else (a[i], k, i)
            pos = 0
            for item in old:
                new = b[q][pos]
                assert new == shifted(item, exponent)
                assert kind(new, q, new_base) == kind(item, src, base)
                if kind(new, q, new_base) == 'cross':
                    stats['inert_carries'] += 1
                pos += 1
            if h and (not grouped or base[i] == c):
                h1 = (c + (k - 1)*span) if label == 'open' else h - 1
                f1 = tuple((z + (k - 1)*span, z + k*span) for z in range(c, i+1))
                assert b[q][pos:pos+k] == ((h1, f1),) * k
                if base[i] == c:
                    assert kind((h1, f1), q, new_base) == 'aligned'
                    assert not h1 or new_base[h1 - 1] < new_base[f1[0][0]]
                    stats['created_aligned'] += k
                else:
                    assert kind((h1, f1), q, new_base) == 'cross'
                    stats['created_cross'] += k
                pos += k
            if i != p:
                assert pos == len(b[q])
                continue
            out_ends = list(ends(b[q]))
            height = out_ends[pos - 1] if pos else ()
            for item, old_end in zip(a[p], ends(a[p])):
                if item[1][-1][0] >= c or old_end <= height:
                    continue
                new = b[q][pos]
                assert new == shifted(item, k)
                assert kind(new, q, new_base) == kind(item, p, base)
                assert out_ends[pos] <= old_end
                stats['donor'] += 1
                pos += 1
            assert pos == len(b[q])


def test():
    rng = Random(47563)
    start = monotonic()
    z = mcs.seed(2)
    for n in (2, 1, 2, 0, 1):
        z = mcs.fs(z, n)
    assert z[-1][-1] == (0, ((2, 6), (3, 7), (6, 8), (7, 9)))
    assert kind(z[-1][-1], 9, heads(z)) == 'cross'
    for grouped in (False, True):
        stats.clear()
        fs = mcs_group.fs if grouped else mcs.fs
        for run in range(160):
            a = mcs.seed(1 + run % 5)
            for _ in range(16):
                assert monotonic() - start < 24
                if not a or len(a) > 90 or sum(map(len, a)) > 350:
                    break
                n = rng.choice((0, 0, 1, 1, 1, 2, 3))
                b = fs(a, n)
                detail(a, b, n, grouped)
                a = b
        print("grouped" if grouped else "original", dict(stats))


if __name__ == '__main__':
    test()

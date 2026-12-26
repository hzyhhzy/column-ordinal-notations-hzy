"""Finite checks for B-powers.md on the original starred iBLP interpreter.

No writes outside this directory. Run with python -B papers/ard/decor.py.
"""
from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
import sys
import json

from iblp import Line, scan
sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
                       "tmp/refs" / "laver-table-results" / "iblp" / "code"))
from iblp_original import Pattern, reconstruct_pattern_list, _apply_number

stats = Counter()


def load(s):
    path = list(map(int, s))
    seq, rows, _ = reconstruct_pattern_list(path, silent=True)
    assert seq == path
    return rows[-1]


def add(X, Y):
    d = len(X.rows) - 1
    return Pattern([X.rows[0] + Y.rows[0]] + X.rows[1:] +
                   [[v + d for v in r] for r in Y.rows[1:]],
                   X.mask + [{v + d for v in r} for r in Y.mask[1:]])


def step(X, i):
    y, n = _apply_number(X, i, silent=True)
    assert n == i or (n == 0 and X.is_succ())
    stats["original_steps"] += 1
    stats["max_rows"] = max(stats["max_rows"], len(y.rows)-1)
    return y


def check(X, Y, field):
    assert X.rows == Y.rows and X.mask == Y.mask
    stats[field] += 1
    stats["verified_rows"] += len(Y.rows)-1
    stats["verified_marks"] += sum(map(len, Y.mask))


def two(x, v):
    for _ in range(1400):
        if x.rows[-1] == [v, len(x.rows)-1]:
            return x
        x = step(x, 1)
    raise AssertionError("rewind test too deep")


def suffix(x, v):
    assert 1 <= v < len(x.rows)
    return Pattern([x.rows[0][v-1:]] + x.rows[v:], [set()] + x.mask[v:])


def movetail(y, d, c):
    # New copy of all rows with number >= c after a (c,N) control.
    def mv(v):
        return v if v < c else v + d
    return Pattern([y.rows[0]] + [[mv(v) for v in r] for r in y.rows[1:]],
                   [set()] + [{mv(v) for v in r} for r in y.mask[1:]])


def visible_cuts(y):
    # y already ends in a two-point row (v,N), below the original V.
    # As it rewinds, H, p and a successively become literal cuts.
    for c in (4, 3, 2, 1):
        y = two(y, c)
        z = step(y, 0)
        n = len(y.rows)-1
        tail = suffix(z, c)
        for i in (2, 3, 5):
            w = step(y, i)
            d = (i-1)*(n-c)
            assert len(w.rows) == len(z.rows) + d
            check(suffix(w, c+d), movetail(tail, d, c), "cuts_at_h_or_earlier")


def verify_control(u, blocks):
    # Last V is acting as the control. Its lower address a is moved to
    # the preceding block's h. The high part can have a nonempty gap.
    expected = u.rows[-1]
    assert expected == [2, 3, 4, len(u.rows)-1]
    x = [None] + [Line(k, tuple(v)) for k, v in zip(u.rows[0], u.rows[1:])]
    phis = []
    z, _ = scan(x, blocks+1, sites=phis)
    w = step(u, blocks+1)
    assert w.rows == [[r.p for r in z[1:]]] + [list(r.pts) for r in z[1:]]
    assert len(phis) == blocks
    for phi in phis:
        v = phi[4]
        assert w.rows[v] == [phi[2], phi[3], v]
        for j in range(5, len(x)-1):
            k = phi[j]
            assert k == j-4+v
            assert w.mask[k] == {phi[t] for t in u.mask[j]}
            assert w.rows[k] == [phi[t] for t in u.rows[j]]
            stats["hidden_marks_moved"] += len(u.mask[j])
            stats["hidden_rows_moved"] += 1
        stats["whole_block_copies"] += 1


def root_cases(y):
    # From a genuine B*Y, seek the local root projection (0,N).
    y = two(y, 0)
    z = step(y, 0)
    t = add(B, y)
    v = len(B.rows)-1
    assert t.rows[-1] == [v, v+len(y.rows)-1]
    lost = add(B, z)
    check(step(t, 0), lost, "root_cases")
    j = step(t, 1)
    expected = lost.clone()
    expected.rows[0].append(2)
    expected.rows.append([2, 3, 4, len(expected.rows)])
    expected.mask.append(set())
    check(j, expected, "root_cases")
    for i in (2, 3, 4, 6):
        expected = lost.clone()
        for k in range(1, i):
            expected.rows[0].append(2)
            expected.rows.append([2, 3, 4, len(expected.rows)])
            expected.mask.append(set())
            expected = add(expected, z)
        check(step(t, i), expected, "root_cases")
    # A repeated materialized decoration and a final empty decoration.
    for i in (2, 3, 5):
        verify_control(j, i)
    visible_cuts(t)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--save", action="store_true")
    opts = ap.parse_args()
    x = load("03011")
    check(step(x, 0), B, "address")
    check(step(x, 1), load("030111"), "address")
    t = B.clone()
    for i in range(2, 16):
        t = add(t, B)
        check(step(x, i), t, "address")
    rng = Random(726031)
    for seed in ("02", "030112", "030113"):
        # B * (B^m) appears at 03011[m+1].
        start = load(seed)
        for _ in range(22):
            y = start
            for _ in range(12):
                if y.is_zero() or y.is_succ() or len(y.rows) > 180:
                    break
                k = rng.choice((0, 0, 1, 1, 2, 2, 2, 3, 4))
                z = step(y, k)
                check(step(add(B, y), k), add(B, z), "positive_cut")
                y = z
    for seed in ("02", "020", "0200", "02000", "020000", "022", "023",
                 "024", "0222", "0232", "030112", "0301122", "0301123"):
        root_cases(load(seed))
    assert stats["hidden_marks_moved"]
    s = json.dumps(dict(stats), sort_keys=True, indent=2)
    print(s)
    if opts.save:
        Path(__file__).with_name("decor-results.json").write_text(s+"\n", encoding="utf8")


B = load("02")

if __name__ == "__main__":
    main()

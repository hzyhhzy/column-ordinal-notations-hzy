"""Checks positive local cuts and copying hidden tails rooted before a gap.

Run python -B papers/ard/gaps.py [--save].
The interpreter is the original, including stars. The composite test rows
are fixtures for the local identities. They need not be standard addresses.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
import json

from iblp import Line, scan
from decor import B, Pattern, add, check, load, stats, step


def graft(x, z, y):
    """Link with y's 0 identified with z, 1..n shifted by the size of x."""
    n = len(x.rows)-1
    assert 0 <= z <= n
    at = lambda j: z if j == 0 else n+j
    return Pattern([x.rows[0] + y.rows[0]]
                   + x.rows[1:] + [list(map(at, r)) for r in y.rows[1:]],
                   x.mask + [set(map(at, r)) for r in y.mask[1:]])


def control(x, pts, stride):
    y = x.clone()
    y.rows[0].append(stride)
    y.rows.append(pts + [len(x.rows)])
    y.mask.append(set())
    return y


def copied(x, z, y, pts, stride, count):
    t = control(graft(x, z, y), pts, stride)
    lines = [None] + [Line(p, tuple(r)) for p, r in zip(t.rows[0], t.rows[1:])]
    sites = []
    recorded, _ = scan(lines, count, sites=sites)
    out = step(t, count)
    assert out.rows == [[r.p for r in recorded[1:]]] + [list(r.pts) for r in recorded[1:]]
    for phi in sites:
        h = phi[len(x.rows)-1]
        at = lambda j: phi[z] if j == 0 else h+j
        for i in range(1, len(y.rows)):
            assert phi[len(x.rows)-1+i] == h+i
            assert out.rows[h+i] == list(map(at, y.rows[i]))
            assert out.rows[0][h+i-1] == y.rows[0][i-1]
            assert out.mask[h+i] == set(map(at, y.mask[i]))
            stats["hidden_rows"] += 1
            stats["hidden_marks"] += len(y.mask[i])
        stats["same_root_copies" if len(pts)==1 else "moved_father_copies"] += 1


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    rng = Random(126340)
    for seed in ("02", "022", "023", "0222", "0232", "030112", "0301122", "0301123"):
        w = load(seed)
        for _ in range(4):
            y = w
            x = add(B, load(rng.choice(("02", "022", "0222"))))
            for _ in range(6):
                if y.is_zero() or y.is_succ() or len(y.rows) > 180:
                    break
                z = rng.choice((0, 1, 3, 4))
                n = rng.choice((0, 1, 2, 3, 4))
                short = step(y, n)
                check(step(graft(x, z, y), n), graft(x, z, short), "positive_link")
                copied(x, 4, y, [rng.choice((1, 2, 3, 4))], 1, 3)
                copied(x, 4, y, [2, 3, 4], 2, 3)
                y = short
    assert stats["hidden_marks"] and stats["moved_father_copies"]
    result = json.dumps(dict(stats), sort_keys=True, indent=2)
    print(result)
    if args.save:
        Path(__file__).with_name("gaps-results.json").write_text(result+"\n", encoding="utf8")


if __name__ == "__main__":
    main()

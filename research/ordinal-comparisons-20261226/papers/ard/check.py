"""Reproduce the finite address checks in README.md and SRD.md (Python 3.9+).

The numerical labels here model only the order and prefix part of a reflection
answer. No test assumes that natural numbers realize the semantic relation R.
Run from any directory with -B. The two upstream kernels are read, never edited.
"""

from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import random
import sys
from collections import Counter
from pathlib import Path

BASE = Path(__file__).resolve().parent
NOTATIONS = BASE.parents[1] / "../.." / "notations"
sys.dont_write_bytecode = True
CHECKS = Counter()


def load(name, path):
    module_path = NOTATIONS / path
    spec = importlib.util.spec_from_file_location(name, module_path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    # This verifier enables postponed annotations. The source is unchanged.
    # Use the same compiler flags for the typed upstream module on Python 3.9.
    exec(compile(module_path.read_bytes(), str(module_path), "exec"), module.__dict__)
    return module


ard2 = load("ard2_reference", "ARD2/ard2.py")
srd = load("srd_reference", "SRPD/srpd.py")


def all_columns(child):
    for size in range(child + 1):
        for parents in itertools.combinations(reversed(range(child)), size):
            for keys in itertools.combinations(range((child + 1) ** 2), size):
                yield tuple((v // (child + 1), p, v % (child + 1))
                            for p, v in zip(parents, keys))


def sr_columns(child):
    for size in range(child + 1):
        yield from itertools.combinations_with_replacement(
            reversed(range(max(0, size - 1), child)), size
        )


def raw_columns(rng, child):
    for p in range(child):
        if rng.randrange(3) == 0:
            continue
        yield (rng.randrange(child + 1), p, rng.randrange(child + 1))


def sky_independent(edges):
    """Dominance definition, independent of the sorted scan in ard2.py."""
    edges = set(edges)
    return tuple(sorted(
        (e for e in edges if not any(
            e != other and e[1] <= other[1] and
            (e[0], e[2]) <= (other[0], other[2]) for other in edges
        )), key=lambda e: -e[1]
    ))


def advance_labels(labels, cut):
    """Order-only witness for g followed by the frozen source tail."""
    width = len(labels)
    low = labels[cut - 1] if cut else 0
    g = labels[:cut] + list(range(low + 1, low + 1 + width - cut))
    assert g[-1] < labels[cut]
    new = g + labels[cut:]
    assert all(a < b for a, b in zip(new, new[1:]))
    assert (new[:cut] + new[width:]) == labels
    return new


def ard_projection(graph, n):
    cols = graph.columns
    if not cols or n == 0 or not cols[-1]:
        return cols[:-1]
    x = len(cols) - 1
    row, cut, root = cols[-1][-1]
    stride = x - cut
    original = [(n * stride + 3) * (i + 1) for i in range(x + 1)]
    beta = original[x]
    f = original[:-1]
    result = list(cols[:-1])
    for b in range(n):
        width = x + b * stride
        parent = cut + b * stride
        assert len(f) == len(result) == width

        def move(i, offset=0):
            return i if i < cut else i + (b + offset) * stride

        def carry(col, offset):
            return [tuple(move(t, offset) for t in e) for e in col]

        temp = f + [beta]
        assert [temp[move(i)] for i in range(x + 1)] == original
        k, t = move(row), move(root)
        assert move(cut) == parent
        CHECKS["ard2_blocks"] += 1
        CHECKS["ard2_control_double_self"] += (k == t == width)
        CHECKS["ard2_control_after_parent"] += (max(k, t) > parent)
        CHECKS["ard2_control_non_monotone_key"] += (k > t)
        seam = carry(cols[-1][:-1], 0)
        if t > 0:
            seam.append((k, parent, t - 1))
            CHECKS["ard2_decrement_from_shifted_zero"] += root == 0
            CHECKS["ard2_new_root_in_gap"] += cut <= t - 1 < parent
        elif k > 0:
            seam.append((k - 1, parent, width))
            CHECKS["ard2_borrow_self"] += 1
        else:
            CHECKS["ard2_no_predecessor"] += 1
        assert all((temp[h], temp[r]) < (temp[k], temp[t]) and p < width
                   for h, p, r in seam)

        new = advance_labels(f, parent)
        assert new[width] == f[parent] and new[-1] < beta
        assert [new[move(i, 1)] for i in range(x)] == original[:x]
        CHECKS["ard2_source_row_self"] += any(h == cut for h, _, _ in cols[cut])
        CHECKS["ard2_source_root_self"] += any(r == cut for _, _, r in cols[cut])
        for j in range(cut, x):
            carried = carry(cols[j], 1)
            assert move(j, 1) == len(result)
            assert [tuple(new[v] for v in e) for e in carried] == [
                tuple(original[v] for v in e) for e in cols[j]
            ]
            result.append(sky_independent(carried + (seam if j == cut else [])))
        f = new
    return tuple(result)


def srd_projection(graph, n):
    if not graph or not n or not graph[-1]:
        return graph[:-1]
    first_stride = len(graph) - graph[-1][-1]
    result = [[]] + graph
    f = [(n * first_stride + 3) * (i + 1) for i in range(len(result))]
    beta = f[-1]
    for _ in range(n):
        j = len(result) - 1
        h, c = len(result[-1]), result[-1][-1]
        d = j - c
        assert d == first_stride
        assert all(f[r] < f[h - 1] for r in range(h - 1))
        assert h - 1 <= c < j
        new = advance_labels(f[:-1], c) + [beta]
        assert new[j] == f[c]
        CHECKS["srd_blocks"] += 1
        CHECKS["srd_dynamic_key_equals_parent"] += h - 1 == c

        def phi(v):
            return v if v < c else v + d

        assert all(new[phi(i)] == f[i] for i in range(j + 1))
        child = result[:j] + [result[j][:-1] + result[c][h - 1:]]
        CHECKS["srd_inherited_tail"] += len(result[c]) > h - 1
        for old in range(c + 1, j + 1):
            assert len(child) == phi(old)
            col = []
            for r, p in enumerate(result[old]):
                if r == c:
                    assert all(new[v] < f[r] for v in range(c, c + d))
                    col.extend([phi(p)] * d)
                    CHECKS["srd_inserted_runs"] += 1
                assert len(col) == phi(r) and new[phi(p)] == f[p]
                col.append(phi(p))
            child.append(col)
        f, result = new, child
    assert f[-2] < beta
    return result[1:-1]


def check_ard(graph, family, count=4):
    previous = ()
    CHECKS[family + "_inputs"] += 1
    for n in range(count):
        child = graph[n]
        assert child.columns == ard_projection(graph, n)
        assert child.columns[:len(previous)] == previous
        assert not graph.columns or child < graph
        previous = child.columns
        CHECKS[family + "_steps"] += 1


def check_srd(graph, family, count=4):
    assert srd.valid(graph)
    previous = []
    CHECKS[family + "_inputs"] += 1
    for n in range(count):
        child = srd.expand(graph, n)
        assert child == srd_projection(graph, n) and srd.valid(child)
        assert child[:len(previous)] == previous
        assert not graph or child < graph
        previous = child
        CHECKS[family + "_steps"] += 1


def run():
    assert __debug__, "Run without -O so that all checks execute."
    rng = random.Random(75029)
    for width in range(4):
        for cols in itertools.product(*(all_columns(j) for j in range(width))):
            check_ard(ard2.ARD2(cols), "ard2_exhaustive_width_le3")
    for _ in range(2000):
        width = rng.randint(2, 15)
        graph = ard2.ARD2(tuple(tuple(raw_columns(rng, j)) for j in range(width)))
        check_ard(graph, "ard2_sample_legal")
    for start in range(9):
        graph = ard2.ARD2.seed(start)
        for _ in range(140):
            check_ard(graph, "ard2_generated")
            child = graph[rng.randrange(4)]
            graph = ard2.ARD2.seed(start) if not child.columns or len(child.columns) > 25 else child

    for width in range(5):
        for cols in itertools.product(*(sr_columns(j) for j in range(1, width + 1))):
            check_srd([list(c) for c in cols], "srd_exhaustive_width_le4")
    check_srd(srd.INITIAL, "srd_start", 8)
    for m in range(21):
        initial = srd.expand(srd.INITIAL, m)
        assert initial == [[j-1] * (j-1) for j in range(1, m + 1)]
        assert all(r < p for col in initial for r, p in enumerate(col))
        graph = initial
        for _ in range(80):
            check_srd(graph, "srd_generated")
            child = srd.expand(graph, rng.randrange(4))
            graph = initial if not child or len(child) > 32 else child

    # Spot-check the lexicographic lifting at both SELF coordinates.
    for delta in range(1, 6):
        labels = list(range(delta)) + [delta + 9]
        keys = list(itertools.product(range(delta + 1), repeat=2))
        for p, q in itertools.product(keys, repeat=2):
            assert (p < q) == (tuple(labels[i] for i in p) < tuple(labels[i] for i in q))
            CHECKS["pointed_comparisons"] += 1
    assert all(CHECKS.values())
    return {
        "counters": dict(sorted(CHECKS.items())),
        "source_file_sha256": {
            f: hashlib.sha256((NOTATIONS / f).read_bytes()).hexdigest()
            for f in ["ARD2/ard2.py", "SRPD/srpd.py"]
        },
        "scope": "Finite address identities only. Generated inputs include repetitions.",
        "status": "passed",
    }


if __name__ == "__main__":
    payload = json.dumps(run(), ensure_ascii=False, indent=2) + "\n"
    if "--save" in sys.argv:
        (BASE / "check-results.json").write_text(payload, encoding="utf-8")
    print(payload, end="")

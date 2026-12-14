"""A computable order embedding from SRD to the MCS interval ending at P1.

SRD has an implicit root. MCS column 0 represents it explicitly.
Uses the two existing expansion functions. Only right truncation is accelerated.
The limits below apply to this executable, not the mathematical definition.
"""
from pathlib import Path
import sys

import mcs

SRD_DIR = Path(__file__).resolve().parents[4] / "notations" / "SRPD"
sys.path.insert(0, str(SRD_DIR))
import srpd

ROOT = mcs.seed(1)
WIDTH = 96
STEPS = 20000


def decode(host):
    """Read the first singleton with superscript at least i, for rows i=1,2,..."""
    if host == ROOT:
        return [[0]]
    assert host and not host[0]
    graph = []
    for j, word in enumerate(host[1:], 1):
        rows = []
        in_tail = False
        for k, f in word:
            if len(f) > 1:
                in_tail = True
                continue
            p, target = f[0]
            assert not in_tail and target == j and 0 <= k <= p < j
            if k > len(rows):
                rows.extend([p] * (k-len(rows)))
        graph.append(rows)
    return graph


def prepare(host):
    """Keep through the first highest singleton. None means to delete the column."""
    if host == ROOT:
        return host
    word = host[-1]
    h = max((k for k, f in word if len(f) == 1), default=0)
    if not h:
        return None
    last = next(i for i, (k, f) in enumerate(word) if len(f) == 1 and k == h)
    return host[:-1] + (word[:last+1],)


def advance(host, n):
    """One simulated step, using the proven prefix truncation as a macro."""
    if type(n) is not int or n < 0 or len(host) < 2:
        raise ValueError("expected a natural index and a nonzero represented term")
    cut = prepare(host) if n else None
    if cut is None:
        return mcs.fs(host, 0)
    p, j = cut[-1][-1][1][-1]
    if j + n*(j-p) > WIDTH+1:
        raise OverflowError("simulation width limit")
    return mcs.fs(cut, n)


def canonical_path(graph):
    """Greedily take the least child >= graph. A legal but nonstandard input can fail."""
    if len(graph) > WIDTH//2:
        raise OverflowError("input width limit")
    if not srpd.valid(graph):
        raise ValueError("invalid SRD graph")
    a = srpd.INITIAL
    for _ in range(STEPS):
        if a == graph:
            return
        if not a or a < graph:
            raise ValueError("outside the SRD cone")
        child = a[:-1]
        n = 0
        if child < graph:
            if not a[-1] or len(child) >= len(graph):
                raise ValueError("nonstandard SRD graph")
            span = len(a)-a[-1][-1]
            limit = 1+(len(graph)-len(a))//span
            for n in range(1, limit+1):
                child = srpd.expand(a, n)
                if child >= graph:
                    break
            else:
                raise ValueError("no SRD child covers this input")
        yield n
        a = child
    raise OverflowError("canonical path step limit")


def embed(graph):
    """Use a canonical path so the image depends only on the SRD expression."""
    host = ROOT
    for n in canonical_path(graph):
        host = advance(host, n)
    assert decode(host) == graph
    return host


if __name__ == "__main__":
    import json
    target = json.loads(sys.argv[1]) if len(sys.argv) > 1 else [[], [1], [2,2], [3,3,3], [2]]
    print("SRD", srpd.display(target))
    print("Canonical path", list(canonical_path(target)))
    image = embed(target)
    print("MCS", mcs.show(image))
    if target:
        print("SRD after [1]", srpd.display(decode(advance(image, 1))))

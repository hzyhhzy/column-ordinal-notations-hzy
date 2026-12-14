"""Bounded, single-worker regression. Run with python -B check.py."""
from collections import deque
from pathlib import Path
import json
import subprocess
import time
from mcs import fs, key, seed, show, level

deadline = time.monotonic() + 15


def valid(a):
    for j, w in enumerate(a):
        for h, f in w:
            assert f[-1][1] == j and type(h) is int and 0 <= h <= f[0][0] + 1
            assert all(0 <= x < y <= j for x, y in f)
            assert all(x < u and y < v for (x, y), (u, v) in zip(f, f[1:]))


weights = {}
large = set()


def count(a):
    # Independent definition: expose only the first seam and discard the body.
    result = []
    for j in range(len(a)):
        b = a[:j + 1]
        trace = []
        while b not in weights:
            assert time.monotonic() < deadline
            if len(trace) >= 192 or b in large:
                large.add(a[:j+1])
                return None
            if not b[-1]:
                weights[b] = 1
                break
            trace.append(b)
            b = fs(b, 1)[:j + 1]
        n = weights[b]
        for w in reversed(trace):
            n += 1
            weights[w] = n
        if n>192:
            return None
        result.append(n)
    return tuple(result)


def follow(a, route):
    for n in route:
        a = fs(a, n)
    return a


assert show(follow(seed(2), (1,))) == "[][0^1][0][2^3;0>2,1]"
assert level(1, ((0, 2), (1, 3))) == level(3, ((2, 3),)) > level(2, ((2, 3),))
assert show(fs(seed(1), 3)) == "[][0][1^1;1^1][2^2;2^2;2^2]"
a = follow(seed(2), (2, 1, 2, 0, 1))
assert a[-1][-1] == (0, ((2, 6), (3, 7), (6, 8), (7, 9)))
for b in range(1, 15):
    a = fs(seed(2), b)
    c = 2*b-2
    for k in range(c+1):
        valid(a)
        assert a[-1][-1] == (c-k, tuple((i, i+2) for i in range(c, c+k+2)))
        a = fs(a, 1)

queue = deque((seed(m), 0) for m in range(4))
seen = {}
while queue and len(seen) < 2200:
    a, depth = queue.popleft()
    if a in seen or len(a)>11 or sum(map(len,a))>25:
        continue
    assert time.monotonic() < deadline
    valid(a)
    children = [fs(a, n) for n in range(4)]
    assert children[0] == a[:-1]
    for i, y in enumerate(children):
        valid(y)
        assert not a or key(y) < key(a)
        assert y == children[-1][:len(y)]
        if i and a and a[-1] and count(a):
            assert count(y[:len(a)])[-1] + 1 == count(a)[-1]
        if depth < 10:
            queue.append((y,depth+1))
    seen[a] = [show(x) for x in children]

order = sorted(seen,key=key)
counts = [count(a) for a in order]
small = [t for t in counts if t is not None]
assert small == sorted(set(small))
fixture = [(show(a), (",".join(map(str,c)) or "0") if c is not None else None, seen[a]) for a,c in zip(order,counts)]
print("Python terms, local reductions cached:", len(seen), len(weights), flush=True)
subprocess.run(["node","--single-threaded","--max-old-space-size=192","check.cjs"],
               input=json.dumps(fixture), text=True, timeout=20, check=True,
               cwd=Path(__file__).resolve().parent)

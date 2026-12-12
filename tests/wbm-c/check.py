"""Short independent WBM-C checks, using the forward wire interpreter in tests/wbm."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from random import Random
from time import monotonic
from unittest.mock import patch

from fixtures import W, corpus

base = Path(__file__).resolve().parents[1] / "wbm" / "check.py"
spec = spec_from_file_location("wbm_reference", base)
old = module_from_spec(spec)
spec.loader.exec_module(old)


def reference(term, n, wires):
    """The prefix is frozen. A root cut copies entire records, even the returns."""
    if not term or not term[-1].d or not n:
        return term[:-1]
    offset = max(i for i, c in enumerate(term) if c == W.EMPTY)
    left, block = term[:offset], term[offset:]
    if block[-1].p == (0,) and (len(block) > 2 or block[-1].d == 1):
        assert not wires
        return left + block[:-1] * (n + 1)
    return left + old.reference(block, n, wires)


def examples(result):
    # No earlier column has as many live rows as the tip of this triangle.
    with patch.object(W, "links", side_effect=AssertionError("unneeded link search")):
        high = W.expand(W.seed(10**10), 3)
        assert not list(W.returns(high))
        assert W.from_counts(W.counts(high)) == high
        # Cutting off before the returns must not materialize their identity tables.
        first = W.expand(high, 1)
        assert W.counts(W.expand(first, 1, stop=4)) == (1,10**10-1,4,6)
        assert W.from_counts((1,10**10-1,4,6)) == W.expand(first, 1, stop=4)
    for term in (W.TOP, (), W.seed(1), W.seed(2), W.seed(4),
                 W.from_counts((1,3,4,7)), W.from_counts((1,4,1,3,2))):
        for n in (0,1,3):
            child = W.expand(term,n)
            for width in range(len(child)+2):
                assert W.expand(term,n,stop=width) == child[:width]
    for n in range(3, 21):
        t = W.expand(W.seed(n), 3)
        assert W.counts(t) == (1, n-1, 4, 8)
        for _ in range(3):
            t = W.expand(t, 1)
        if n == 3:
            assert W.counts(t) == (1, 2, 4, 5, 7)
        else:
            assert W.counts(t) == (1, n-1, 4, 6, 3, 5, 7) + (4,) * (n-3)
            extras = [{h for h, a, b in c.m if a == b == 2} for c in t[7:]]
            assert extras == [{j} for j in range(1, n-2)]
        result["colour_cases"] += 1

    for x, y in [((1,2),(1,3)), ((1,2,4),(1,2,3)), ((1,3,1,3,1,2,4),(1,3)),
                 ((1,3,2),(1,3,1,2)), ((1,2,4,8),(1,2,4,8)), ((1,), ())]:
        a, b = W.from_counts(x), W.from_counts(y)
        c = W.add(a, b)
        assert W.from_counts(W.counts(c)) == c
    assert W.counts(W.add(W.seed(2), W.seed(3))) == (1,3)
    s = W.from_counts((1,3,1,3,1,2,4))
    assert W.counts(W.add(s, W.seed(3))) == (1,3)*3
    for n in range(1, 8):
        assert W.counts(W.expand(s, n)) == (1,3,1,3) + tuple(range(1, n+3))
    for suffix in product(range(1, 7), repeat=4):
        digits = (1,) + suffix
        try:
            e = W.from_counts(digits)
        except ValueError:
            result["rejected"] += 1
        else:
            assert W.counts(e) == digits
            result["accepted"] += 1


def main():
    deadline = monotonic() + 120
    result = Counter()
    examples(result)
    seen = set()
    for w in corpus():
        assert monotonic() < deadline
        if w in seen:
            continue
        seen.add(w)
        b = tuple(W.summands(w))[-1] if w else ()
        wires = old.turns(b)
        if b:
            assert wires == list(W.returns(b))
        for n in (0,1,2,5):
            x = W.expand(w, n)
            assert x == reference(w, n, wires)
            result["expansions"] += 1
        if len(b) > 2 and b[-1].p == (0,):
            result["whole"] += 1
        result["words"] += 1

    rng = Random(83140)
    small = [w for w in sorted(seen, key=W.counts) if len(w) <= 9]
    for _ in range(1000):
        assert monotonic() < deadline
        a, b, c = rng.choices(small, k=3)
        t = W.add(W.add(a,b),c)
        assert W.add(a,W.add(b,c)) == t
        assert W.from_counts(W.counts(t)) == t
        result["associativity"] += 1
    assert result["whole"] and old.STATS["paths"] and old.STATS["derived_only"]
    print(dict(result), dict(old.STATS))


if __name__ == "__main__":
    main()

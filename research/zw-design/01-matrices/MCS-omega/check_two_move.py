"""Short independent checks for two_move.py, no long descents."""
from itertools import product
from time import monotonic

from two_move import Game, expand, instantiate, lift, standard

deadline = monotonic() + 12


def check_budget():
    assert monotonic() < deadline


def symbol(i, arg=()):
    return i, arg


def scopes():
    e, p, q = (), symbol(0), symbol(1)
    assert lift((p, q), 2) == (p, symbol(3))
    assert instantiate(symbol(0, q), None) == p  # the identity template
    assert instantiate(symbol(0, q), (None, None)) == (q, q)
    # Under another fork, p is now free at index 1 in its body.
    assert instantiate((symbol(1, p), p), (None, p)) == ((q, p), p)
    assert instantiate((symbol(1, p), p), (None, q)) == ((q, symbol(2)), p)
    # A captured fork and a later caller have different scope sizes.
    base = ((e, None),)
    trivial = e, e
    value = (0, 0, base, trivial)
    old = (0, 1, base, (p, e))
    caller = base + ((trivial, value), ((p, e), old))
    got = list(Game().moves(2, 1, 0, caller, 0))
    assert (1, 1, base + ((p, value),)) in got
    # More than one legal shape, erasure alone cannot choose the child.
    assert (1, 1, base + ((p, None),)) in got


def frontier(order):
    # Direct finite enumeration of reachable words, discarding long ones.
    # Every step apart from deletion changes a 2 into 1 at that position.
    # To reach a word of width <= width one may truncate earlier by [0].
    width = 8
    expected = set()
    pending = [None]
    while pending:
        check_budget()
        x = pending.pop()
        if x in expected:
            continue
        expected.add(x)
        children = [expand(x, n, order) for n in range(width+1)]
        if x:
            assert children[0] == x[:-1]
            assert all(c < x for c in children)
        assert all(b.startswith(a) for a, b in zip(children, children[1:]))
        pending.extend(c for c in children if len(c) <= width and c not in expected)

    tested = 0
    for k in range(width+1):
        for digits in product("12", repeat=k):
            check_budget()
            w = "".join(digits)
            assert (w in expected) == standard(w, order), (w, order)
            tested += 1
    print("order", order, "tested", tested, "ordinary standard words", len(expected)-1)
    return expected


def early():
    for i in range(18):
        assert expand("12", i) == "1"*(i+1)
        assert expand("1222", i+1) == "1221"+"2"*i
    for j in range(7):
        # With total capacity 2, after one step of width at most j,
        # exactly max(1,j) further calls/empty batches are possible.
        for k in range(9):
            assert Game().possible(2, [j]+[0]*k) == (k <= max(1, j))


if __name__ == "__main__":
    scopes()
    early()
    assert frontier(2) <= frontier(3)
    print("scope, initial intervals, reachability and prefix checks passed")

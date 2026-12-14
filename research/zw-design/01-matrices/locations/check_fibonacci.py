"""Finite checks for third-fibonacci.zh-CN.md; no descent on ordinal words.

Only standard Python is needed.  The search stops if a time or size limit is hit.
"""
from collections import deque
from math import comb
from time import monotonic

from a3_control import initial, returns, advance, identity


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def bound(K, a):
    if K < max(2, a):
        return 0
    deduction = 1 if a >= 2 else 2 if a == 1 else 2 + comb(K+2, 2)
    return fib(2*(K-a)+3) - deduction


def greedy(k, deadline):
    d = [0, 0] + [2*s+1 for s in range(2, k+1)]
    S, length = initial(k-1), 0
    while max(d):
        if length >= 35000 or monotonic() > deadline:
            raise TimeoutError("greedy")
        D = max(d)
        t = max(t for t in range(2, k+1) if d[t] == D)
        if D == 2*t+1:
            r = t, identity(t), 0
        elif D % 2 == 0:
            p = D//2
            r = t, identity(p-1) | {(1, p, p)}, p
        else:
            p = (D+1)//2
            r = t, identity(p-1), p
        assert r in returns(S)
        assert all(d[s] == min(2*s+1, D) for s in range(2, t))
        S = advance(S, r)
        d[t] -= 1
        for s in range(2, t):
            d[s] = 2*s+1
        length += 1
    assert not list(returns(S))
    assert length == bound(k, 0)
    return length


def graph(k, deadline, max_states=45000, max_edges=700000):
    start = initial(k-1)
    ix = {start: 0}
    states, parents, out = [start], [[]], []
    E = 0
    for i, S in enumerate(states):
        if len(ix) > max_states or E > max_edges or monotonic() > deadline:
            raise TimeoutError((k, len(ix), E))
        count = 0
        for r in returns(S):
            T = advance(S, r)
            if T not in ix:
                ix[T] = len(ix)
                states.append(T)
                parents.append([])
            t, M, _ = r
            c = sum(h == 2 for h, u, v in M)
            parents[ix[T]].append((i, t, c))
            count += 1
        E += count
        out.append(count)
    sinks = deque(i for i, c in enumerate(out) if c == 0)
    order = []
    while sinks:
        v = sinks.popleft()
        order.append(v)
        for i, _, _ in parents[v]:
            out[i] -= 1
            if not out[i]:
                sinks.append(i)
    assert len(order) == len(states), "cycle"
    return E, order, parents


def check_all(k, deadline):
    # Independently maximize over every allowed subpath, including noninitial states.
    E, order, parents = graph(k, deadline)
    intervals = 0
    for K in range(2, k+1):
        for a in range(K+1):
            if monotonic() > deadline:
                raise TimeoutError("interval")
            h = [0]*len(order)
            for v in order:
                for i, t, c in parents[v]:
                    if t <= K and c >= a:
                        h[i] = max(h[i], h[v]+1)
            assert h[0] == max(h) == bound(K, a), (k, K, a, h[0], max(h))
            intervals += 1
    print("k", k, "states", len(order), "edges", E, "intervals", intervals,
          "max length", bound(k, 0))


def arithmetic():
    for x in range(1, 65):
        for j in range(1, x+1):
            M = fib(2*x-2*j+3)-1 + sum(
                comb(x-l, j-1)*fib(2*l+1) for l in range(x-j+1))
            assert M+1 <= fib(2*x+3-j)
            for a in (0, 1, 2, 5):
                K = a+x
                if a+j < 2:
                    continue
                delta = bound(K, a)-bound(K-1, a)-1
                L = x if a else x-1
                assert M+L*(comb(x, j-1)-1) <= delta
        if x >= 6:
            assert x*comb(x, x//2)+x+1 <= fib(2*x)
    print("arithmetic through x = 64")


if __name__ == "__main__":
    deadline = monotonic() + 55
    arithmetic()
    print("greedy", [greedy(k, deadline) for k in range(1, 11)])
    for k in range(2, 9):
        check_all(k, deadline)

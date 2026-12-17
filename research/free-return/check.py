"""Check a bounded part of the tree without evaluating F(2)."""
from types import FunctionType

from F import F
from arbitrary.step import step


def children(h, A, cap):
    # Every child returns its input here, to inspect one frame at a time.
    out = []
    def spy(n, k, B):
        out.append((k, B))
        return n
    frame = FunctionType(F.__code__, {'F': spy})
    assert frame(cap + 1, h, A) == cap + 2
    return out


def moves(h, A, cap):
    for a, (_, B, f) in enumerate(A):
        assert len(B) == len(f) == len(set(f))
        assert all(0 <= x < a and B[j][0] == A[x][0] for j, x in enumerate(f))
        for i, (r, C, _) in enumerate(B):
            if i == len(C) == f[i]:
                assert len(A[i][1]) == i
                assert all(f[j] == j for j in range(i) if B[j][0] <= r)
                S = tuple(j for j in range(i+1, len(B)) if B[j][0] < r)
                assert all(f[j] > i for j in S)
                yield a, i, S
    if h:
        for j in range(cap+1):
            yield j,


def flatten(A, colored):
    # Number shared source tables locally to compare the entire saved history.
    memo, rows = {}, []
    def visit(B):
        if id(B) not in memo:
            row = tuple((k[0] if colored else k, visit(C), tuple(p))
                        for k, C, p in B)
            memo[id(B)] = len(rows)
            rows.append(row)
        return memo[id(B)]
    visit(A)
    return rows


def check(h, A, U, depth, cap, stats):
    stats[0] += 1
    if not depth:
        return
    actions = list(moves(h, A, cap))
    kids = children(h, A, cap)
    assert len(actions) == len(kids)
    for action, (k, B) in zip(actions, kids):
        t, V = step(h, U, *action)
        assert k == t and flatten(B, True) == flatten(V, False)
        if len(action) == 1:
            assert [r for r, _, _ in B[len(A):]] == [(h-1, j) for j in range(action[0])]
        else:
            a, i, S = action
            _, P, _ = A[a]
            assert [r for r, _, _ in B] == [r for r, _, _ in P + A]
            stats[1] += bool(S)
            stats[2] += any(P[j][0][0] == P[i][0][0] for j in S)
        check(k, B, V, depth-1, cap, stats)


def tiny(x, h):
    # Only used for the small inputs below. Abort if they cease to be small.
    calls = 0
    def run(n, k, B):
        nonlocal calls
        calls += 1
        assert calls <= 10000 and len(B) <= 100
        return frame(n, k, B)
    frame = FunctionType(F.__code__, {'F': run})
    y = run(x, h, ())
    assert y == x + calls
    return y


if __name__ == '__main__':
    assert __debug__, 'Use Python without -O.'
    assert (F(0), F(1)) == (1, 6)
    values = [tiny(x, 1) for x in range(6)]
    assert values == [1, 3, 5, 8, 18, 168]
    print('Height 1:', values)
    h, A = 4, ()
    for action in [(3,), (2, 1, ()), (1,), (5, 1, (2,))]:
        index = list(moves(h, A, 3)).index(action)
        h, A = children(h, A, 3)[index]
    assert A[-1][2] == (0, 6, 2, 8, 9)
    stats = [0, 0, 0]
    check(4, (), [], 5, 3, stats)
    assert stats == [28574, 9217, 656]
    print('Nodes, nonempty S, same-height matches:', *stats)

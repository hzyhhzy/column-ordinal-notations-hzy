"""A deterministic choice of the return subset, starting at height 3.
Colors are stored separately. All physical moves go through step.py.
Each decoration is the pair (color, decorations of the saved table).
"""
from step import step

BOTTOM, TOP = (0, 0), (2, 0)
ROOT = (3, [], [])


def color(h, n, j):
    if h == 3:
        return TOP
    if h == 2 and j == 0 and n >= 3:
        return (n-3) % 2, (n-3) // 2
    return BOTTOM


def label_move(state, n, i=None):
    h, A, D = state
    if i is None:
        if h <= 0 or n < 0:
            raise ValueError('illegal growth')
        for j in range(n):
            D = D + [(color(h, n, j), D)]
        return (n,), D
    _, B, f = A[n]
    if not (0 <= i < len(B) and i == len(B[i][1]) == f[i]):
        raise ValueError('illegal cut')
    _, E = D[n]
    S = tuple(j for j in range(i+1, len(B)) if E[j][0] < E[i][0])
    assert all(f[j] > i for j in S)
    return (n, i, S), E + D


def advance(state, n, i=None):
    args, D = label_move(state, n, i)
    h, A = step(*state[:2], *args)
    return h, A, D


def moves(state, bound):
    h, A, _ = state
    for n, (_, B, f) in enumerate(A):
        for i, (_, C, _) in enumerate(B):
            if len(C) == i == f[i]:
                yield n, i
    if h:
        for n in range(bound+1):
            yield n,


def check(state, depth):
    h, A, D = state
    assert len(A) == len(D)
    for n, (_, B, f) in enumerate(A):
        _, E = D[n]
        assert len(B) == len(f) == len(E)
        assert all(E[j][0] == D[x][0] and x < n for j,x in enumerate(f))
        for i, (_, C, _) in enumerate(B):
            if i == len(C) == f[i]:
                assert all(f[j] == j for j in range(i) if E[j][0] <= E[i][0])
    if not depth:
        return 1
    return 1 + sum(check(advance(state, *args), depth-1) for args in moves(state, 3))


if __name__ == '__main__':
    for c in ((0, 1), (0, 23), (1, 0), (1, 11)):
        s = advance(advance(ROOT, 4), 3+2*c[1]+c[0])
        assert s[2][4][0] == c
        assert label_move(s, 7, 4)[0][2] == (5,6)
    print('graded nodes through depth 5, batch cap 3:',check(ROOT, 5))

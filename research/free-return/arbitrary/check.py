from pathlib import Path
from runpy import run_path
from itertools import islice
from step import step
from returns import grow, returns

def flat(state):
    h, A = state
    return h, [(k, tuple(f)) for k, _, f in A]

def check(h, n):
    count = depth = 0
    def walk(state, d):
        nonlocal count, depth
        count += 1
        depth = max(depth, d)
        k, A = state
        if k:
            for j in range(n+1):
                child = step(k, A, j)
                assert flat(child) == flat(grow(k, A, j))
                walk(child, d+1)
        for (pos, i, pairs), expected in returns(A):
            child = step(k, A, pos, i, [j for _, j in pairs])
            assert flat(child) == flat(expected)
            walk(child, d+1)
    walk((h, []), 0)
    print('height, batch cap, nodes, depth:', h, n, count, depth)
    return count, depth

def example():
    x = 2, []
    for args in [(3,), (2, 0, [1]), (1,), (5, 1, [2])]:
        x = step(*x, *args)
        print(args, flat(x))
    assert flat(x)[1][-1] == (0, (0, 6, 2, 8, 9))

def reproduce_old():
    original = Path(__file__).resolve().parents[2] / 'zw-design/07-related/free-return/children.py'
    children = run_path(str(original))['children']
    tests = 0
    stack = [(3, [], 0)]
    while stack:
        h, A, d = stack.pop()
        moves = []
        for n, (k, B, f) in enumerate(A):
            for i, (r, C, _) in enumerate(B):
                if i == len(C) == f[i]:
                    S = [j for j, (t, _, _) in enumerate(B) if t < r and j > i]
                    assert all(f[j] > i for j in S)
                    moves.append((n, i, S))
        if h: moves.extend((j,) for j in range(3))
        states = list(islice(children(h, A), len(moves)))
        assert len(states) == len(moves)
        for args, target in zip(moves, states):
            assert flat(step(h, A, *args)) == flat(target)
            tests += 1
            if d < 4: stack.append((*target, d+1))
    assert tests == 1461
    print('original edges matched:', tests)

if __name__ == '__main__':
    example()
    reproduce_old()
    assert check(1, 3) == (24, 5)
    assert check(1, 4) == (121693, 17)
    assert check(2, 1) == (8, 3)
    assert check(3, 1) == (1743, 9)

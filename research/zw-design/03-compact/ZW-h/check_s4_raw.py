"""Witness the two different numbers of growth batches using only the original fs.
Only one-column children along the chosen branch are shown. Selecting a
column in a block means following it by the requisite number of [0] steps.
"""
from zwh import fs as hfs
from regular.zwr import fs as rfs
from time import perf_counter

def follow(fs, steps, k):
    a = fs(fs(None, 4), 4)
    assert [h for h, _ in a] == [1, 2, 3, 3, 3, 3, 3]
    X = a[-1]
    seen = 0
    trace = []
    start = perf_counter()
    for label in steps:
        h, W = X
        if perf_counter() - start > 10 or len(W) > 256:
            raise TimeoutError
        if label == "G":
            assert h == 3
            X = fs([X], (k if not seen else 0) + 1)[-1]
            seen += 1
        else:
            assert h == 2
            # Tall seed U_q is the source at native position q.
            j = {"2": 2, "1": 1, "A": 6, "B": 13}[label]
            (g, V), i, f = W[j]
            assert i >= 0 and f[i] == i == len(V[i][2])
            if label == "A":
                assert (g, i, len(V)) == (2, 0, 4)
            if label == "B":
                assert (g, i, len(V)) == (2, 3, 7)
            if label in "12":
                assert (g, i, len(V)) == (3, j-1, j)
            X = fs([X], 1)[j+1]
            assert len(X[1]) == len(V) + len(W)
        trace.append((X[0], len(X[1])))
    return seen, trace


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for fs, steps, depth in [(rfs, "G2GA2G1G", 4), (hfs, "G2GAB2GA2G1G", 5)]:
        for k in (5, 6, 7, 14, 30):
            seen, trace = follow(fs, steps, k)
            assert seen == depth
            if k == 5:
                print(fs.__module__, steps, trace)

"""LTY₁. Lift a point (row, index) by n+1 rows, then subtract one."""


def limit(n): return (1, n)


def expand(a, n):
    i, m = a
    for _ in range(n + 1):
        i, m = i + 1, lift(i, m)
    return (i, m - 1) if m else (2, 0)


def lift(i, m):
    z = m
    while True:
        def star(a, b):
            if a == 2**z: return b
            if b == 1: return a + 1
            return star(star(a, b - 1), a + 1)

        w = 1
        for _ in range(i - 1):
            w = star(1, w)
        if star(w, 2**m) != 2**z: return z - 1
        z += 1

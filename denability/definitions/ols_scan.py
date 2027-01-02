"""Offset Laver Scan. The final cell holds the main value."""

from itertools import count


def OLS(n):
    for s in count(n + 1):
        m = 2**s

        def star(a, b):
            if not a or not b:
                return b
            return star(star(a, b - 1), (a + 1) % m)

        w = [3, 3, 2**n]
        while w[-1] and w[-1] % 2 == 0:
            for i in range(len(w) - 1):
                a = w[i]
                r = star(a, a - 2)
                w[i:] = [star(r, u) for u in w[i:]]
            w[-1:] = w[-2], w[-1] // 2
        if w[-1]:
            return s

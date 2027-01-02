"""OLS. (t, i, k) is position i at scan t with a finite tail k."""

def limit(n): return (0, n, 0)


def kind(a):
    return "successor" if a[2] else "limit" if a[1] else "zero"


def pred(a): return (a[0], a[1], a[2] - 1)


def expand(a, n):
    t, i, k = a
    if k: return pred(a)
    if i == 0: return a

    s = i
    while True:
        s += 1
        def star(a, b):
            if a == 0 or b == 0: return b
            return star(star(a, b - 1), (a + 1) % (2**s))

        cells, y = [3, 3], 2**i
        for h in range(t + n):
            for j, a in enumerate(cells):
                r = star(a, a - 2)
                cells[j:] = [star(r, z) for z in cells[j:]]
                if h >= t: y = star(r, y)  # Rebuild the working cells during the first t scans.
            cells.append(cells[-1])
        # The first nonzero result gives position s-1. Move back one place.
        if y: return (t + n, s - 2, n)

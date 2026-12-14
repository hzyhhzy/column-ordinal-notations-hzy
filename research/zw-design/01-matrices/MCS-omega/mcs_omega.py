"""MCS-omega.  Finite term = tuple of columns, column = tuple of cells.
Cell (h, f) is an integer and an increasing tuple of pairs u -> v.
The last target is the column itself.  None denotes the outer limit.
"""
TOP = None


def seed(n):
    """S_0=0, S_1=1, and S_n has countdown sequence (1,n) for n >= 2."""
    if n < 2:
        return ((),) * n
    return ((), ((n - 2, ((0, 1),)),))


def level(cell):
    h, f = cell
    c = f[0][0]
    return (0, h) if h <= c else (1, h - c)


def endpoints(column):
    """Stack representing the successive row ends (no ordinal arithmetic)."""
    stack = []
    for cell in column:
        r = level(cell)
        while stack and stack[-1] < r:
            stack.pop()
        stack.append(r)
        yield tuple(stack), cell


def move(column, image):
    for h, f in column:
        if any(image[a] is None or image[b] is None for a, b in f):
            continue
        c = f[0][0]
        if h > c:
            h = image[c] + (h - c)
        elif h:
            if image[h - 1] is None:
                continue
            h = image[h - 1] + 1
        yield h, tuple((image[a], image[b]) for a, b in f)


def expand(a, n):
    if type(n) is not int or n < 0:
        raise ValueError("nonnegative integer index required")
    if a is TOP:
        return seed(n)
    if not a or not a[-1] or not n:
        return a[:-1]
    h, f = a[-1][-1]
    c, (p, x) = f[0][0], f[-1]
    shift = dict(f)

    def step(z):
        if z is None or z < c:
            return z
        return z + x - p if z >= p else shift.get(z)

    out = list(a[:-1])
    image = list(range(x + 1))
    for b in range(1, n + 1):
        before, image = image, [step(z) for z in image]
        for i in range(p, x):
            column = list(move(a[x][:-1], before) if i == p else move(a[i], image))
            if h and image[c] is not None:
                points = [z for z in range(c, i + 1) if image[z] is not None]
                if h > c + 1:   # from the original, one order lower
                    g = tuple((z, image[z]) for z in points)
                    column.append((h - 1, g))
                else:           # from the previous copy, one address lower
                    g = tuple((before[z], image[z]) for z in points)
                    column.extend([(before[h - 1], g)] * b)
            if i == p:
                end = max((r for r, _ in endpoints(column)), default=())
                tail = (t for r, t in endpoints(a[p]) if r > end and t[1][-1][0] < c)
                column.extend(move(tail, image))
            out.append(tuple(column))
    return tuple(out)


def key(a):
    if a is TOP:
        return (1,)
    return (0, tuple(tuple((f[-1][0], level((h, f)), f) for h, f in w) for w in a))


def show(a):
    if a is TOP:
        return "TOP"

    def cell(h, f):
        prefix = "".join(f"{x}>{y}," for x, y in f[:-1])
        return prefix + str(f[-1][0]) + (f"^{h}" if h else "")

    return "".join("[" + ";".join(cell(*t) for t in w) + "]" for w in a) or "0"


if __name__ == "__main__":
    import sys
    path = list(map(int, sys.argv[1:] or [5, 2, 2]))
    if len(path) > 60 or any(not 0 <= n <= 64 for n in path):
        raise SystemExit("demo limit: 60 indices, each in 0..64")
    a = TOP
    for index in path:
        if a:
            pairs = sum(len(f) for w in a for _, f in w)
            if (len(a) + pairs) * (index + 1) > 4000:
                raise SystemExit("demo size limit")
        a = expand(a, index)
        s = show(a)
        print(f"[{index}] {s[:240]}" + (" ..." if len(s) > 240 else ""))

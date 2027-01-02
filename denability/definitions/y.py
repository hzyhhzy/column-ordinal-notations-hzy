"""Y sequence. Naruyoko's ordinary mountain rule, with integer arithmetic.
Cells on the same diagonal share their original column number. Missing
parents use -1. Forced parents arise only in recursive diagonal calls.
"""


def limit(n): return [1, n + 1]


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] > 1 else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    return grow(a, n, {}) if a else []


def mountain(values, forced):
    rows = []
    cells = dict(enumerate(values))
    while cells:
        parents = {}
        for i, x in cells.items():
            if not rows and i in forced:
                parents[i] = forced[i]
                continue

            def previous(j):
                return rows[-1][1][j] if rows else j - 1

            j = previous(i)
            while j in cells and (not rows or j + 1 in cells):
                if cells[j] < x:
                    break
                j = previous(j)
            else:
                j = -1
            parents[i] = j
        rows.append((cells, parents))
        cells = {i: cells[i] - cells[p] for i, p in parents.items() if p >= 0}
    return rows


def diagonal(rows):
    values, links, forced = [], [], {}
    for i in rows[0][0]:
        h = max(h for h, (v, _) in enumerate(rows) if i in v)
        x = rows[h][0][i]
        values.append(x)
        j = i
        while True:
            if h == 0:
                j = rows[0][1][j]
            else:
                j = rows[h - 1][1][j]
                if j not in rows[h][0]:
                    h -= 1
            if rows[h][1].get(j, -1) < 0:
                break
        links.append(j)
        while j >= 0 and values[j] >= x:
            j = links[j]
        near = next((p for p in range(i - 1, -1, -1) if values[p] < x), -1)
        if j != near:
            forced[i] = j
    return values, forced


def cut(rows):
    d, forced = diagonal(rows)
    if d[-1] != 1:
        return cut(mountain(d, forced))
    last = len(d) - 1
    h = max(k for k, (v, _) in enumerate(rows) if last in v)
    return rows[h - 1][1][last]


def grow(values, n, forced):
    rows = mountain(values, forced)
    end = len(values) - 1
    if rows[0][1][end] < 0 or not n:
        return values[:-1]
    depth = [max(h for h, (v, _) in enumerate(rows) if i in v) for i in range(end + 1)]
    d, links = diagonal(rows)
    root = cut(rows)
    width = end - root
    simple = d[-1] == 1
    if simple:
        seed = d[:-1] + d[root:-1] * n
        base = depth[end] - 1
        rise = 0
    else:
        seed = grow(d, n, links)
        base = depth[root]
        rise = depth[end] - base
    # Copy parent addresses first. Reconstruct values from the diagonal down.
    out = [{i: p for i, p in par.items() if i < end} for _, par in rows]
    for block in range(1, n + 1):
        for j in range(root, end):
            p = j
            while p > root:
                p = rows[base][1].get(p, -1)
            climbs = p == root
            head = j == root
            shift = block - int(head)
            high = depth[j] + (rise * block if climbs else 0)
            for h in range(high + 1):
                if h >= len(out):
                    out.append({})
                src = h
                if climbs and h >= base:
                    if h <= base + rise * shift:
                        src = base
                    elif head and h <= base + rise * block:
                        src = h - rise * shift
                    else:
                        src = h - rise * block
                col = end if head and (not simple or h < base) else j
                parent = rows[src][1][col]
                if parent >= root:
                    parent += width * shift
                out[h][j + width * block] = parent if parent in out[h] else -1
    above = {}
    for par in reversed(out):
        now = {}
        for i, p in par.items():
            now[i] = seed[i] if p < 0 else now[p] + above[i]
        above = now
    return list(above.values())

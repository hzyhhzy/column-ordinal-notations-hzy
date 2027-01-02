"""BTBMS, ordinary (strong) rule. Nested lists of columns of (parent, height).
Parent addresses count columns across all layers on the rightmost branch.
"""


def limit(n):
    if n == 0:
        return [[]]
    h = []
    for i in reversed(range(n)):
        h = [[(i, h)]]
    return [[], *h]


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    if not a or not a[-1]: return a[:-1]
    layers = [a]
    starts = [0]
    while True:
        h = layers[-1][-1][-1][1]
        if not h or not h[-1]:
            break
        starts.append(starts[-1] + len(layers[-1]))
        layers.append(h)
    depth = len(layers) - 1
    tip = layers[-1][-1]
    if depth and tip == [(starts[-1] - 1, [])]:
        col = layers[-2][-1]
        p, h = col[-1]
        smaller = col[:-1] + [(p, h[:-1])] * (n + int(len(col) == 1))
        return replace(a, 0, 0, depth - 1, [smaller])

    r = tip[-1][0]
    t = starts[-1] + len(layers[-1]) - 1
    k = max(i for i, x in enumerate(starts) if x <= r)
    root = layers[k][r - starts[k]]
    after = layers[k][r - starts[k] + 1 :]
    i = j = 0
    while i < len(root) and j < len(tip) - 1:
        x, y = key(root[i][1], r), key(tip[j][1], t)
        i += int(x <= y)
        j += int(x >= y)

    tail = []
    for w in range(n, 0, -1):
        delta = w * (t - r)
        col = replace([tip[:-1]], r, delta - (t - r))[0]
        for z in range(i, len(root)):
            p, h = root[z]
            splice = not after and z == len(root) - 1
            col.append((p, replace(h, r, delta, depth - k - 1 if splice else None, tail)))
        tail = [col] + replace(after, r, delta, depth - k, tail)
    return replace(a, 0, 0, depth, tail)


def key(height, origin):
    return [
        [(p >= origin, p - origin if p >= origin else p, key(h, origin)) for p, h in c]
        for c in height
    ]


def replace(a, r, delta, level=None, tail=None):
    """Translate addresses from r onwards. Optionally splice the last branch."""
    out = []
    for i, c in enumerate(a):
        last = i == len(a) - 1
        if last and level == 0:
            return out + tail
        col = []
        for j, (p, h) in enumerate(c):
            follow = level is not None and last and j == len(c) - 1
            col.append(
                (
                    p + delta if p >= r else p,
                    replace(h, r, delta, level - 1 if follow else None, tail),
                )
            )
        out.append(col)
    return out

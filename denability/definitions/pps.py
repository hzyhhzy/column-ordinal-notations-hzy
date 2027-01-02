"""PPS1. Pointer values start at one, with zero indicating a successor."""


def limit(n): return list(range(n))


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    if not a or not a[-1] or not n: return a[:-1]
    x = a[-1]
    b = a[x - 1]
    width = len(a) - x
    out = a[:-1] + [b if b in a[x:-1] else x - 1]
    for i in range(x, x + n * width - 1):
        v = out[i]
        out.append(v + width if v >= x else v)
    return out

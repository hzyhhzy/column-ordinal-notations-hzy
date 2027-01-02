"""LPrSS. The last digit 1 is a successor."""


def limit(n): return [1, n + 1]


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] > 1 else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    if not a or a[-1] == 1: return a[:-1]
    p = max(i for i, x in enumerate(a) if x < a[-1])
    gap = a[-1] - a[p] - 1
    return a[:-1] + [x + k * gap for k in range(1, n + 1) for x in a[p:-1]]

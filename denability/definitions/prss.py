"""PrSS. The index counts extra copies. The last digit 0 is a successor."""


def limit(n): return list(range(n))


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    if not a or a[-1] == 0: return a[:-1]
    p = max(i for i, x in enumerate(a) if x < a[-1])
    return a[:-1] + a[p:-1] * n

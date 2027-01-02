"""Section 2.2. Descendants of omega squared in digits 1 and 2."""


def limit(n): return "2" * n


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] == "2" else "successor"


def pred(a): return a[:-1]


def expand(a, n):
    return a[:-1] + ("1" * n if a.endswith("2") else "")

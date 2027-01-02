"""BMS. Each column lists zero-based parent addresses, bottom first."""


def limit(n): return [[], [0] * n]


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] else "successor"


def pred(a): return a[:-1]


def expand(A, n):
    if not A or not A[-1]: return A[:-1]
    for _ in range(n):
        last = A[-1]
        root = last[-1]
        tail = A[root + 1 :]
        head = last[:-1] + A[root][len(last) - 1 :]
        copies = [[p + len(tail) if p >= root else p for p in col] for col in tail]
        A = A[:-1] + [head] + copies
    return A[:-1]

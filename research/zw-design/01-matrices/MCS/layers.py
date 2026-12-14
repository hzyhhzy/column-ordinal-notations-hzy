"""Strict-root layers, realised in the original MCS. Pure Python, no imports outside this folder."""
import mcs


def chain(d, n):
    """The chain with n edges, repeated in d layers. Group 0 is empty."""
    return (((),) * d,) + tuple((((i, i),),) * d for i in range(n))


def control(a):
    for t in reversed(range(len(a[-1]))):
        if a[-1][t]:
            c, k = a[-1][t][-1]
            return t, c, k
    return None


def expand(a, n):
    if not a or not n or control(a) is None:
        return a[:-1]
    t, c, k = control(a)
    x = len(a) - 1
    span = x - c

    def move(row, b):
        return tuple((p + b * span if p >= c else p,
                      h + b * span if h > c else h) for p, h in row)

    result = list(a[:-1])
    for i in range(n):
        seam = [move(row, i) for row in a[-1][:t]]
        active = move(a[-1][t][:-1], i)
        if k and (not active or active[-1][1] < k - 1):
            active += ((c + i * span, k - 1),)
        active += tuple((p, h) for p, h in a[c][t] if h >= k)
        seam.append(active)
        seam.extend(a[c][t + 1:])
        result.append(tuple(seam))
        for col in a[c + 1:-1]:
            result.append(tuple(move(row, i + 1) for row in col))
    return tuple(result)


def chart(d, t, p, j):
    return tuple((d*p + u, d*j + u) for u in range(t + 1))


def matching_prefix(word, d, j, t, wanted):
    """The ignored suffix is completely arbitrary. Return prefix length."""
    if t:
        assert word[0] == (j*d + 1, ((j*d, j*d + t),))
    pos = int(t > 0)
    prev = -1
    for p, h in wanted:
        while True:
            g, pairs = word[pos]
            pos += 1
            u = pairs[0][0] // d
            assert u < j and pairs == chart(d, t, u, j)
            assert 0 <= g <= d*u
            if g > prev:
                assert (u, g) == (p, h*d), (j, t, p, h, u, g)
                prev = g
                break
    return pos


def covers(a, graph, d):
    assert len(graph) == d * len(a)
    for j, group in enumerate(a):
        for t, row in enumerate(group):
            assert all(0 <= k <= p < j for p, k in row)
            assert all(p > q and k < l for (p, k), (q, l) in zip(row, row[1:]))
            matching_prefix(graph[d*j + t], d, j, t, row)
    return True


def simulate(a, graph, n, d, replay=None):
    """Optional replay(old, target_prefix) checks the finite local decreases by true FS."""
    if not a or not n or control(a) is None:
        return graph[:-d]
    t, c, k = control(a)
    x = len(a) - 1
    cut = graph[:d*x + t + 1]
    last = cut[-1]
    s = matching_prefix(last, d, x, t, a[-1][t])
    h = 0 if not k else d*(k - 1) + 1
    word = last[:s-1] + ((h, last[s-1][1]),)
    if replay is not None:
        replay(cut, word)
    lowered = cut[:-1] + (word,)
    out = mcs.fs(lowered, n)
    return out[:len(out) - t]

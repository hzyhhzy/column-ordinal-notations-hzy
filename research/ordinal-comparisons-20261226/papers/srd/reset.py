"""Terminal SRPD histories with repeated upgrades of one price. python -B papers/srd/reset.py"""
from __future__ import annotations
from check import expose, srpd


def at(G, x, y, q):
    while y > x and len(G[y - 1]) > q:
        y = G[y - 1][q]
    return y == x


def paid(G, c, p, n=1, last=None):
    assert at(G, c, len(G), p)
    t = len(G)
    H = expose(G, c, p + 1) if t <= 85 else G[:-1] + [G[-1][:p] + [c]]
    Z = srpd.expand(H, n)
    assert last is None or last <= len(Z)
    return Z if last is None else Z[:last]


class Arms:
    def __init__(self, a):
        assert a >= 3
        B0, B1, c = a + 1, a + 4, a + 5
        L = [[] for _ in range(a)] + [[a], [a + 1] * (a + 1),
                                       [a + 2] * (a + 2), [a + 1] * (a + 1)]
        G = srpd.expand(srpd.expand(L, 1), 4)
        assert len(G) == c + 4
        T = c + len(G) - B0
        G = paid(G, B0, a - 1, last=T + 3)
        assert at(G, T + 2, T + 3, c + 1)
        self.G = paid(G, T + 2, c + 1, n=2)
        self.bag = [(c + 1, a - 1)]
        self.T, self.c, self.B1, self.a = T, c, B1, a
        self.pulses = 0
        self.check()

    def check(self):
        T, c, G = self.T, self.c, self.G
        assert T + 3 < len(G)
        assert at(G, T + 2, T + 3, c)
        assert at(G, c, T + 3, self.a - 2)
        assert all(c < y < T and at(G, c, y, self.B1 - 1) for y, q in self.bag)
        for j, (y, q) in enumerate(self.bag):
            assert 1 <= q < self.a and at(G, y, len(G), q - 1)
            assert all(y < z and at(G, y, z, q - 1) for z, _ in self.bag[j+1:])

    def split(self, n):
        y, q = self.bag.pop()
        assert q >= 2 and n >= 1
        d = len(self.G) - y
        self.G = paid(self.G, y, q - 1, n=n)
        self.T += (n - 1) * d
        self.bag.extend((y + j * d, q - 1) for j in range(n))
        self.check()

    def use(self):
        y, q = self.bag.pop()
        G, T, c = self.G, self.T, self.c
        t = len(G)
        G = paid(G, y, 0, last=t)
        assert at(G, c, t, self.B1 - 1)
        T += t - c
        G = paid(G, c, self.B1 - 1, last=T + 3)
        assert at(G, T + 2, T + 3, c + 1)
        self.T, self.G = T, paid(G, T + 2, c + 1, n=2)
        self.pulses += 1
        self.check()


class RowGraph:
    def __init__(self, a):
        state = Arms(a)
        self.a, self.c = a, state.c
        c = self.c
        self.G, self.T = state.G, state.T
        self.rows = [[], [0] * (a - 2)]
        self.slots = [(c + 1, c + 2), (c + 3, None)]
        self.check()

    def check(self):
        G, T, c = self.G, self.T, self.c
        assert len(self.rows) == len(self.slots)
        assert len(G) == T + 4
        assert at(G, T + 2, T + 3, c)
        assert at(G, c, T + 3, self.a - 2)
        seen = []
        for j, (z, w) in enumerate(self.slots):
            for y in [z] + ([w] if w else []):
                assert c < y < T and at(G, c, y, self.a + 3)
                assert all(x < y and at(G, x, y, 0) for x in seen)
                seen.append(y)
                assert at(G, y, len(G), 0)
                for p, i in enumerate(self.rows[j]):
                    assert at(G, self.slots[i][0], y, p+1)
                    if w is None:
                        assert at(G, self.slots[i][0], len(G), p+1)
            if w:
                assert at(G, z, w, self.a - 2)
            else:
                assert j == len(self.slots) - 1

    def play(self, n):
        G, T, c, cols, pts = self.G, self.T, self.c, self.rows, self.slots
        assert cols
        sequence, V = cols[:-1], pts[:-1]
        if n and cols[-1]:
            j, p = cols[-1][-1], len(cols[-1]) - 1
            s = pts[j][0]
            t = len(G)
            d = t - s
            G = paid(G, s, p+1, n=n+1, last=t + n*d)
            T += n*d
            k = len(cols) - 1 - j
            for h in range(1, n+1):
                def shift(i, v=h):
                    return i + k*v if i >= j else i
                prefix = [shift(i, h-1) for i in cols[-1][:p]]
                sequence.append(prefix + cols[j][p:])
                for R in cols[j+1:-1]:
                    sequence.append(list(map(shift, R)))
                V.extend((z + h*d, w + h*d) for z,w in pts[j:-1])
        if V:
            x, y = V[-1]
            V[-1] = (x, None)
        else:
            y = pts[0][0]
        t = len(G)
        G = paid(G, y, 0, last=t)
        assert at(G, c, t, self.a + 3)
        T += t - c
        G = paid(G, c, self.a + 3, last=T+3)
        assert at(G, T+2, T+3, c+1)
        self.G, self.T = paid(G, T+2, c+1, n=2), T
        self.rows, self.slots = sequence, V
        self.check()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    for a, script in ((3, [4,0,0,0,0]), (4, [2,2,0,0,0]), (5, [2,1,1,0,0])):
        s = Arms(a)
        for op in script:
            s.split(op) if op else s.use()
        assert not s.bag
        print('a', a, 'extra pulses', s.pulses, 'final width', len(s.G))
    for a, script in ((3,[0,0]), (3,[2,0,0]), (4,[1,2,0]), (5,[1,1,1]), (6,[2,1,0])):
        s = RowGraph(a)
        for n in script:
            s.play(n)
        print('B', a-2, 'ordinary indices', script, 'final width', len(s.G))

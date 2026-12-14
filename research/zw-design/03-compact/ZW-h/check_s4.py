"""Finite calculation for the S4 paper. No explorer uses this code.

State = height, number of native top positions, support size, native
lower names, actions.  An action is (cut, source state id, instantiation).
A negative cut ~t codes B_t, whose last argument is its subject.
"""
from typing import NamedTuple
from time import monotonic


class Frame(NamedTuple):
    h: int
    p: int
    size: int
    native: tuple
    actions: frozenset


class Projection:
    def __init__(self, version):
        assert version in ("h", "r")
        self.version = version
        self.frames, self.ids, self.value = [], {}, {}
        self.pending = set()
        self.deadline = monotonic() + 15
        self.work = 0

    def check(self, n=1):
        self.work += n
        if self.work > 4_000_000 or monotonic() > self.deadline:
            raise TimeoutError("S4 check exceeded its work or time limit")

    def frame(self, h, p, native, actions):
        """Restrict to the least support and intern; do not try permutations."""
        self.check(len(actions) + sum(len(f) for _, _, f in actions))
        keep = set(native)
        for i, key, f in actions:
            target = self.frames[key]
            assert len(f) == len(set(f))
            if i >= 0:
                assert i < p and len(f) == target.size
                keep.update(f)
            else:
                assert len(f) == target.native[~i] + 1
                assert target.native == tuple(range(target.size-target.p, target.size))
        last = -1
        while last < len(keep):
            last = len(keep)
            for i, _, f in actions:
                if i < 0 and f[-1] in keep:
                    keep.update(f)
        rename = {x: j for j, x in enumerate(sorted(keep))}
        packed = frozenset((i, key, tuple(rename[t] for t in f))
                           for i, key, f in actions if i >= 0 or f[-1] in keep)
        data = Frame(h, p, len(keep), tuple(rename[t] for t in native), packed)
        if data not in self.ids:
            if len(self.frames) >= 30_000:
                raise TimeoutError("frame cap")
            self.ids[data] = len(self.frames)
            self.frames.append(data)
        return self.ids[data]

    def seed(self, j):
        seeds = []
        for p in range(j + 1):
            rows = {(i, seeds[i+1], ()) for i in range(p-1)}
            seeds.append(self.frame(3, p, (), rows))
        return seeds[j]

    def grow(self, x):
        """One representative for every growth case, in order."""
        h, p, size, native, rows = self.frames[x]
        assert h == 3 and not native
        names = tuple(range(size, size+p))
        rows = set(rows)
        yield self.frame(2, p, (), rows)
        for i in range(p):
            y = self.frame(2, p, names[:i+1], rows)
            yield y
            rows.add((i, y, tuple(range(size+i+1))))
        y = self.frame(2, p, names, rows)
        yield y
        if self.version == "h":
            for t in range(p):
                rows.add((~t, y, tuple(range(size+t+1))))
                y = self.frame(2, p, names, rows)
                yield y

    def returns(self, x):
        h, p, size, native, rows = self.frames[x]
        assert h == 2
        for i, key, f in sorted(rows):
            g, q, m, slots, old = self.frames[key]
            if i < 0 and f[-1] not in native:
                continue
            fixed = f if i >= 0 else f[:-1]
            u = {v: k for k, v in enumerate(fixed)}
            out = set(old)
            for j, target, a in rows:
                if i < 0 or j < i:
                    out.add((j, target, tuple(u.get(v, m+v) for v in a)))
            yield self.frame(g, q, slots, out)

    def depth(self, x):
        """Count growth steps only. Check all cases including nonsaturated ones."""
        self.check()
        if x in self.value:
            return self.value[x]
        assert x not in self.pending, "cycle"
        if len(self.pending) > 650:
            raise TimeoutError("stack cap")
        self.pending.add(x)
        if self.frames[x].h == 3:
            vals = [self.depth(y) for y in self.grow(x)]
            assert vals == sorted(vals)
            v = 1 + max(vals)
        else:
            v = max((self.depth(y) for y in self.returns(x)), default=0)
        self.pending.remove(x)
        self.value[x] = v
        return v


def check():
    if not __debug__:
        raise RuntimeError("run without -O")
    for version, expected in (("r", [1, 1, 2, 4, 12, 516]), ("h", [1, 1, 2, 5])):
        m = Projection(version)
        for j, target in enumerate(expected):
            d = m.depth(m.seed(j))
            assert d == target
            print("ZW-"+version, "p =", j, "d =", d, "frames =", len(m.frames),
                  "checked =", len(m.value), "work =", m.work)


if __name__ == "__main__":
    check()

"""Tiny exhaustive reference for two-move.zh-CN.md. Python 3.10+.

Words are strings. None stands for the external top. A type is () for the
point, (i, t) for a symbol applied to a tree, or (a, b) for a binding fork.
Symbol 0 is the nearest binder. A template hole is None.
For order 2 every symbol has the dummy argument () and templates have no hole.
"""
from dataclasses import dataclass
from itertools import product


def walk(t, symbol, hole, depth=0, tick=None):
    """Replace symbol occurrences and holes under the correct number of forks."""
    if tick:
        tick()
    if t is None:
        return hole(depth)
    if t == ():
        return t
    a, b = t
    if isinstance(a, int):
        return symbol(a, walk(b, symbol, hole, depth, tick), depth)
    return tuple(walk(x, symbol, hole, depth + 1, tick) for x in t)


def lift(t, by, tick=None):
    return walk(t, lambda i, x, k: (i + by if i >= k else i, x), lambda k: None, tick=tick)


def instantiate(body, template, tick=None):
    def replace(i, x, k):
        if i != k:
            return (i if i < k else i - 1, x)
        # Insert the template under k inner forks. Insert the argument under
        # any additional forks introduced by the template itself.
        return walk(lift(template, k, tick), lambda j, y, l: (j, y),
                    lambda l: lift(x, l, tick), tick=tick)
    return walk(body, replace, lambda k: None, tick=tick)


@dataclass
class Game:
    order: int = 3
    remaining: int = 200_000

    def charge(self):
        self.remaining -= 1
        if self.remaining < 0:
            raise RuntimeError("example search budget exhausted, result unknown")

    def trees(self, m, names, template=False):
        self.charge()
        yield ()
        if template and self.order == 3:
            yield None
        if m:
            for i in range(names):
                args = self.trees(m-1, names, template) if self.order == 3 else [()]
                for x in args:
                    yield i, x
            yield from self.forks(m, names, template)

    def forks(self, m, names, template=False):
        if m:
            for a in self.trees(m-1, names+1, template):
                for b in self.trees(m-1, names+1, template):
                    yield a, b

    def batches(self, m, n, g, table, cap):
        # g has already been decremented. Each entry captures the prefix.
        self.charge()
        yield n, g, table
        if cap:
            for fork in self.forks(m, n):
                entry = (fork, (n, g, table, fork))
                yield from self.batches(m, n, g, table + (entry,), cap-1)

    def moves(self, m, n, g, table, cap):
        if g:
            yield from self.batches(m, n, g-1, table, cap)
        for label, data in table:
            if not label or isinstance(label[0], int) or data is None:
                continue
            saved_n, fuel, saved, (u, v) = data
            # A constant fork never reads its actual template.
            choices = [()] if label == ((), ()) else self.trees(m, n, template=True)
            for c in choices:
                self.charge()
                a, b = (instantiate(x, c, self.charge) for x in label)
                left = [raw for tag, raw in table if tag == a]
                right = [raw for tag, raw in table if tag == b]
                for x, y in product(left, right):
                    self.charge()
                    outer = tuple((lift(t, 1, self.charge), z) for t, z in saved)
                    inputs = tuple((t, z) for t, z in ((u, x), (v, y)) if t != ())
                    yield saved_n+1, fuel, outer + inputs

    def possible(self, capacity, caps):
        if self.order not in (2, 3) or min((capacity, *caps)) < 0:
            raise ValueError("invalid order or capacity")
        if capacity > 12 or len(caps) > 64 or sum(caps) > 100:
            raise RuntimeError("outside example size limits")
        def search(m, n, g, table, i):
            self.charge()
            if len(caps)-i <= g:  # empty batches suffice
                return True
            if not m:
                return False
            for state in self.moves(m, n, g, table, caps[i]):
                if search(m, *state, i+1):
                    return True
            return False
        return any(search(m, 0, capacity-m, (((), None),), 0)
                   for m in range(capacity+1))


def address(u):
    if not u.startswith("1") or set(u) - {"1","2"}:
        raise ValueError("expected a standard prefix before a 2")
    first, *rest = map(len, u[1:].split("1"))
    return first, rest


def standard(w, order=3):
    if w is None or not w:
        return True
    if w[0] != "1" or set(w) - {"1","2"}:
        return False
    last = w.rstrip("1")
    return not last or Game(order).possible(*address(last[:-1]))


def expand(w, n, order=3):
    """Expects a standard word. Standard words compare by ordinary string order."""
    if type(n) != int or not 0 <= n <= 4096:
        raise ValueError("example indices are 0 to 4096")
    if w is None:
        return "1" + "2"*(n-1) if n else ""
    u = w[:-1]
    if not w or not n or w[-1] == "1":
        return u
    if n == 1:
        return u + "1"
    first, caps = address(u)
    live = Game(order).possible(first, caps+[0])
    return u + "1" + ("2" if live else "1")*(n-1)


if __name__ == "__main__":
    for word in (None, "1", "12", "122", "1222", "12222", "1212", "12121"):
        print(word or "TOP", [expand(word, j) or "0" for j in range(6)])

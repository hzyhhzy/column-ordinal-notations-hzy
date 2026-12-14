"""Original MCS, factored through one fixed address set per expansion.

Use Plan(term).block(b) to query a distant block without materializing its
predecessors or the b equal consecutive letters. Inputs are standard terms.
The ordinary fs below materializes its output, just like mcs.fs.
"""
from typing import NamedTuple
from mcs import seed, level, end


def support(letter):
    h, graph = letter
    return {z for pair in graph for z in pair} | ({h-1} if h else set())


def rename(letter, image):
    h, graph = letter
    return (image[h-1]+1 if h else 0,
            tuple((image[x], image[y]) for x,y in graph))


class Column(NamedTuple):
    inherited: tuple
    added: tuple       # either empty or one letter
    copies: int
    tail: tuple

    def materialize(self):
        return self.inherited + self.added * self.copies + self.tail


class Plan:
    def __init__(self, a):
        self.h, graph = a[-1][-1]
        self.c, self.p, self.j = graph[0][0], *graph[-1]
        self.d = self.j-self.p
        self.steps = len(graph)-1
        self.first_stem = a[-1][:-1]
        self.donor_size = len(a[self.p])
        self.stable_from = max(2, self.steps+1, self.donor_size+1)
        # Only the finite input interval is stored. Every address >= p is live.
        self.live = set(range(self.c)) | set(dict(graph)) | set(range(self.p, self.j+1))
        self.active = sorted(z for z in self.live if self.c <= z < self.p)
        self.move = dict(graph)
        if not all(y in self.live for _,y in graph):
            raise ValueError("control does not satisfy the forward-closure invariant")

        def project(word):
            return tuple(t for t in word if support(t) <= self.live)

        self.stem = project(self.first_stem)
        self.body = tuple(project(w) for w in a[self.p+1:self.j])
        # Preserve row ends BEFORE projection in the donor.
        self.donor = []
        row = ()
        for t in a[self.p]:
            row = end(row,level(*t))
            if t[1][-1][0] < self.c and support(t) <= self.live:
                self.donor.append((row,t))

    def image(self, b):
        if b < 0:
            raise ValueError("negative iterate")
        result = {}
        for z in self.live:
            if z < self.c:
                result[z] = z
                continue
            w, k = z, 0
            while k < b and w < self.p:
                w = self.move[w]
                k += 1
            result[z] = w+(b-k)*self.d
        return result

    def block(self, b):
        """Return a run-length form of block b (one-based)."""
        if b < 1:
            raise ValueError("block index must be positive")
        prev, now = self.image(b-1), self.image(b)
        stem = self.first_stem if b==1 else tuple(rename(t,prev) for t in self.stem)
        out = []
        for i in range(self.p,self.j):
            inherited = stem if i==self.p else tuple(
                rename(t,now) for t in self.body[i-self.p-1])
            added = tail = ()
            if self.h:
                graph = tuple((prev[z],now[z]) for z in self.active+list(range(self.p,i+1)))
                added = ((prev[self.h-1],graph),)
            if i==self.p and self.donor:
                row = ()
                # Threshold comparisons only see donor rows of length <= donor_size.
                for t in stem+added*min(b,self.donor_size+1):
                    row = end(row,level(*t))
                tail = tuple(rename(t,now) for old,t in self.donor if old > row)
            out.append(Column(inherited, added, b if added else 0, tail))
        return tuple(out)


def fs(a,n):
    if a is None:
        return seed(n)
    if not a or not n or not a[-1]:
        return a[:-1]
    plan = Plan(a)
    return a[:-1]+tuple(w.materialize() for b in range(1,n+1) for w in plan.block(b))

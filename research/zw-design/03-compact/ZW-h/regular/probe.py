"""Optional random access to a ZW-r word, even with enormous indices.
Only evaluates requested columns. This module is NOT used by zwr.py.
"""
from functools import lru_cache


def image(path, x):
    for move in path:
        x = move.forward(x)
    return x


def preimage(path, length, x):
    for move in reversed(path):
        x = move.backward(x)
        if x is None:
            return None
    return x if 0 <= x < length else None


class Table:
    def __init__(self, parts=()):
        self.parts = parts
        if len(parts)>20000:
            raise OverflowError("probe segment limit")
        self.size = sum(n for _,n,_ in parts)

    def locate(self, x):
        if 0 <= x < self.size:
            for cohort, length, path in self.parts:
                if x < length:
                    return cohort, x, path
                x -= length
        raise IndexError(x)

    def mark(self, x):
        c, j, _ = self.locate(x)
        return c.base.size+j == x, c.h

    def wire(self, x):
        c, j, path = self.locate(x)
        h, V = c.at(j)
        return h, V, c.pointer(j), path

    def lookup(self, x):
        g,V,i,path = self.wire(x)
        if i>=0 and image(path,i)==i:
            native,q = V.mark(i)
            if native:
                return g,V,Move(self.size,V,path,i,q)
        return g,V,None

    def returned(self, x):
        g,V,move = self.lookup(x)
        if move is None:
            return g,V
        spans=tuple((c,n,p+(move,)) for c,n,p in self.parts)
        return g,Table(V.parts + spans)


class Move:
    def __init__(self, size, V, path, i, q):
        self.size, self.V, self.path, self.i, self.q = size, V, path, i, q

    @lru_cache(maxsize=32768)
    def forward(self, x):
        if x < self.i:
            return x
        j = preimage(self.path,self.V.size,x)
        if j is not None and j>=self.i and self.V.mark(j)[1]<self.q:
            return j
        return self.V.size+x

    @lru_cache(maxsize=32768)
    def backward(self, y):
        if y < self.i:
            return y
        if y < self.V.size:
            return image(self.path,y) if self.V.mark(y)[1]<self.q else None
        x = y-self.V.size
        return x if x<self.size and self.forward(x)==y else None


class Cohort:
    def __init__(self, h, W):
        self.h = h
        self.base = W

    def pointer(self, j):
        if j == 0: return -1
        last = self.base.size+j-1
        offset = 0
        for c,count,path in self.base.parts:
            if c.base.size == offset:
                if j <= count: return offset+j-1
                j -= count
            offset += count
        return last

    def at(self, j):
        if not j:
            return self.h,self.base
        return self.h,Table(self.base.parts + ((self,j,()),))


def seed(j):
    return j+1,Table()


def cycle(W):
    def at(j):
        k = j % (1+W.size)
        return W.returned(k-1) if k else (1,Table())
    return at


class Word:
    def __init__(self, height):
        self.parts = []
        self.width = self.steps = 0
        self.push(height,seed)

    def push(self, n, at):
        if type(n) is not int or n < 0:
            raise ValueError(n)
        if n:
            self.parts.append((n,at))
            self.width += n

    def at(self, i):
        if i<0:
            i+=self.width
        if 0<=i<self.width:
            for size,get in self.parts:
                if i<size: return get(i)
                i-=size
        raise IndexError(i)

    def step(self, n):
        if type(n) is not int or n<0:
            raise ValueError(n)
        if not self.width: return self
        if self.steps>=128:
            raise OverflowError("probe step limit")
        size,get = self.parts[-1]
        h,W = get(size-1)
        self.parts.pop()
        self.width -= size
        self.push(size-1,get)
        if h>2: self.push(n,Cohort(h-1,W).at)
        if h==2: self.push(n*(W.size+1),cycle(W))
        self.steps += 1
        return self


def probe(height, *indices):
    a=Word(height)
    for n in indices:
        a.step(n)
    return a


if __name__=="__main__":
    n=10**100
    a=probe(6,n,n,n,n,n,n)
    print("width =",a.width)
    print("width == 12*n**2-7*n:",a.width==12*n**2-7*n)
    print("last eight digits:",[a.at(i)[0] for i in range(-8,0)])

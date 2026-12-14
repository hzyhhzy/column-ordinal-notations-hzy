"""A lossless grouped MCS. Same tuple syntax, TOP and seeds as mcs.py.
Only the creation of new matching tables is restricted.
Use this on descendants of seed(n) under *this* FS.
"""
from mcs import end, key, level, seed, show


def anchored(word, c):
    """Does this column begin with the open pointer from the group head c?"""
    return bool(word) and word[0][0] == c+1 and word[0][1][0][0] == c


def row_ends(word):
    row = ()
    for t in word:
        row = end(row, level(*t))
        yield row, t


def carry(letter, c, shift):
    h, f = letter
    def move(z):
        return z if z < c else z + shift
    return (h if h <= c else h + shift,
            tuple((move(u), move(v)) for u,v in f))


def fs(a, n):
    if a is None:
        return seed(n)
    out = list(a[:-1])
    if not n or not a or not a[-1]:
        return tuple(out)
    h, f = a[-1][-1]
    c = f[0][0]
    p, j = f[-1]
    d = j-p
    assert f == tuple((z,z+d) for z in range(c,p+1))
    for b in range(1,n+1):
        now, prev = b*d, (b-1)*d
        for i in range(p,j):
            if i == p:
                word = [carry(t,c,prev) for t in a[j][:-1]]
            else:
                word = [carry(t,c,now) for t in a[i]]
            # Creation stops at the end of c's group. Inheritance never stops.
            if h and (i==c or anchored(a[i],c)):
                g = tuple((z+prev,z+now) for z in range(c,i+1))
                grade = h-1 if h<=c else c+prev
                word.extend([(grade,g)]*b)
            if i == p:
                H = ()
                for item in word:
                    H = end(H, level(*item))
                for old,t in row_ends(a[p]):
                    if old>H and t[1][-1][0]<c:
                        word.append(carry(t,c,now))
            out.append(tuple(word))
    return tuple(out)


if __name__=="__main__":
    import sys
    a=None
    indices = [int(s) for s in sys.argv[1:]]
    if len(indices)>80 or any(n<0 or n>80 for n in indices):
        raise ValueError("demo limit: up to 80 indices, each at most 80")
    for n in indices:
        if a and (len(a)*(n+1)>600 or sum(len(f) for w in a for _,f in w)*(n+1)>20000):
            raise ValueError("demo size limit")
        a=fs(a,n)
    print(show(a))

"""Grouped MCS using just pairs (last source, superscript).
The top is None. Empty words and terms are both (). No map lookup is needed.
"""


def seed(n):
    return ((),) + (((0, 1),),) * n


def head(a, j):
    """A group starts with a closed column followed by its private open links."""
    if a[j]:
        p, h = a[j][0]
        if h == p + 1:
            return p
    return j


def row_ends(word):
    row = ()
    for p,h in word:
        k = float("inf") if h == p + 1 else h
        while row and row[-1] < k:
            row = row[:-1]
        row += (k,)
        yield row, (p,h)


def fs(a, n):
    if a is None:
        return seed(n)
    out = list(a[:-1])
    if not n or not a or not a[-1]:
        return tuple(out)
    j = len(a)-1
    p, h = a[j][-1]
    c, d = head(a,p), j-p

    def move(t, offset):
        q,k = t
        return (q if q<c else q+offset, k if k<=c else k+offset)

    for b in range(1,n+1):
        prev, now = (b-1)*d, b*d
        for i in range(p,j):
            if i==p:
                word = [move(t,prev) for t in a[j][:-1]]
            else:
                word = [move(t,now) for t in a[i]]
            if h and head(a,i)==c:
                grade = h-1 if h<=c else c+prev
                word.extend([(i+prev,grade)]*b)
            if i==p:
                limit = max((e for e,_ in row_ends(word)),default=())
                word.extend(move(t,now) for e,t in row_ends(a[p])
                            if t[0]<c and e>limit)
            out.append(tuple(word))
    return tuple(out)


def tables(a):
    """Recover every pair in each table. This is for inspection only."""
    def letter(j,p,h):
        c = head(a,p)
        return h, tuple((u, u+j-p) for u in range(c,p+1))
    return tuple(tuple(letter(j,p,h) for p,h in w) for j,w in enumerate(a))

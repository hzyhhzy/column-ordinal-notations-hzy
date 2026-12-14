"""Map Column System. The top is None. Every other term is a tuple of words.
A letter is (h, graph). A positive superscript h names column h-1.
A graph is an increasing tuple of pairs, including the final pair p -> j.
"""


def seed(n):
    return ((),) + tuple(((1, ((0, j),)),) for j in range(1, n + 1))


def level(h, graph):
    """All references to the first source tie for the highest level."""
    return float("inf") if h == graph[0][0] + 1 else h


def end(row, h):
    """Compressed ordinal sum: append one interval of size omega^h."""
    while row and row[-1] < h:
        row = row[:-1]
    return row + (h,)


def carry(word, image):
    for h, graph in word:
        if h:
            if image[h - 1] is None:
                continue
            h = image[h - 1] + 1
        if all(image[x] is not None and image[y] is not None for x, y in graph):
            yield h, tuple((image[x], image[y]) for x, y in graph)


def seam(stem, donor, c, image):
    row = ()
    for h, graph in stem:
        row = end(row, level(h, graph))
    old = ()
    for h, graph in donor:
        old = end(old, level(h, graph))
        if old > row and graph[-1][0] < c:
            yield from carry(((h, graph),), image)


def fs(a, n):
    if a is None:
        return seed(n)
    result = list(a[:-1])
    if not n or not a or not a[-1]:
        return tuple(result)
    h, f = a[-1][-1]
    c, p, j = f[0][0], *f[-1]
    d = j - p
    move = dict(f)

    def step(z):
        if z is None or z < c:
            return z
        return z + d if z >= p else move.get(z)

    image = list(range(j + 1))
    for b in range(1, n + 1):
        prev, image = image, [step(z) for z in image]
        for i in range(p, j):
            block = tuple(carry(a[-1][:-1], prev) if i == p else carry(a[i], image))
            if h and image[c] is not None:
                g = tuple((prev[z], image[z]) for z in range(c, i + 1) if image[z] is not None)
                block += ((prev[h - 1], g),) * b
            if i == p:
                block += tuple(seam(block, a[p], c, image))
            result.append(block)
    return tuple(result)


def key(a):
    if a is None:
        return (1,)
    return (0, tuple(tuple((f[-1][0], level(h, f), f) for h, f in w) for w in a))


def show(a):
    def letter(h, f):
        body = ",".join([f"{x}>{y}" for x, y in f[:-1]] + [str(f[-1][0])])
        return body + (f"^{h}" if h else "")
    if a is None:
        return "TOP"
    return "".join("[" + ";".join(letter(*t) for t in w) + "]" for w in a) or "0"

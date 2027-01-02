"""SRD. Parent lists start at column 1. Column 0 is an implicit root."""


def limit(n): return expand([[0]], n)


def kind(a):
    if not a: return "zero"
    return "limit" if a[-1] else "successor"


def pred(a): return a[:-1]


def expand(graph, n):
    if not graph or not n or not graph[-1]: return graph[:-1]
    result = graph.copy()
    for _ in range(n):
        column = result[-1]
        parent = column[-1]
        span = len(result) - parent
        source = result[parent - 1] if parent else []

        def move(source):
            moved = [p + span if p >= parent else p for p in source]
            return moved[:parent] + moved[parent : parent + 1] * span + moved[parent:]

        copies = [move(column) for column in result[parent:]]
        result[-1] = column[:-1] + source[len(column) - 1 :]
        result.extend(copies)
    return result[:-1]

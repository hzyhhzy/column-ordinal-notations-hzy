"""StepMS (staircase matrix system), default fundamental sequences.

A word is a list of columns. A column is a list of (parent, endpoint) pairs.
Parents are zero-based absolute addresses on the current path. Words returned
by the kernel may share unchanged lists with the input; treat them as values.
"""
from __future__ import annotations

import argparse
from math import inf
from typing import TypeAlias

Column: TypeAlias = list[tuple[int, "Word"]]
Word: TypeAlias = list[Column]
LIMIT = inf


def _order(left, right):
    return (left > right) - (left < right)


def compare(left, right, left_base=0, right_base=0):
    """Compare whole words, or compare endpoints relative to different owners."""
    if left == LIMIT or right == LIMIT:
        return _order(left == LIMIT, right == LIMIT)

    def parent_key(parent, base):
        return (0, parent) if parent < base else (1, parent - base)

    for a, b in zip(left, right):
        i = j = 0
        while i < len(a) and j < len(b):
            p, top = a[i]
            q, other = b[j]
            order = _order(parent_key(p, left_base), parent_key(q, right_base))
            if order:
                return order
            order = compare(top, other, left_base, right_base)
            if order <= 0:
                i += 1
            if order >= 0:
                j += 1
        order = _order(i < len(a), j < len(b))
        if order:
            return order
    return _order(len(left), len(right))


def _fix(column: Column, owner: int) -> Column:
    result: Column = []
    for parent, top in column:
        previous = result[-1][1] if result else []
        if compare(top, previous, owner, owner) > 0:
            if result and result[-1][0] == parent:
                result.pop()
            result.append((parent, top))
    return result


def seed(n: int) -> Word:
    if type(n) is not int or n < 0:
        raise ValueError("the index must be a natural number")
    if n == 0:
        return [[]]
    top: Word = [[]]
    for parent in reversed(range(n)):
        top = [[(parent, top)]]
    return [[], *top]


def expand(word, n: int) -> Word:
    """The default [n] step, including the external limit and the empty word."""
    if type(n) is not int or n < 0:
        raise ValueError("the index must be a natural number")
    if word == LIMIT:
        return seed(n)
    if not word or not word[-1]:
        return word[:-1]

    levels = [word]
    bases = [0]
    owners = []
    while levels[-1][-1]:
        owner = bases[-1] + len(levels[-1]) - 1
        owners.append(owner)
        bases.append(owner + 1)
        levels.append(levels[-1][-1][-1][1])

    level = len(owners) - 1
    active = levels[level]
    t = owners[level]
    last = active[-1]
    root, top = last[-1]
    row = top[:-1]
    previous = last[-2][1] if len(last) > 1 else []
    lower = last[:-1]
    if compare(row, previous, t, t) > 0:
        lower = lower + [(root, row)]

    root_level = level
    while bases[root_level] > root:
        root_level -= 1
    root_list = levels[root_level]
    index = root - bases[root_level]
    stride = t - root

    def move(parent, offset):
        return parent + offset if parent >= root else parent

    def shift_column(column, offset):
        if not offset:
            return column
        return [(move(p, offset), shift(height, offset)) for p, height in column]

    def shift(columns, offset):
        return [shift_column(col, offset) for col in columns] if offset else columns

    def upper(column):
        return [(p, h) for p, h in column if compare(h, row, root, t) > 0]

    def seam(donors, offset):
        return _fix(shift_column(lower, offset - stride) + shift_column(donors, offset),
                    root + offset)

    def close(column, inner, owner, offset):
        return _fix(shift_column(column[:-1], offset) +
                    [(move(column[-1][0], offset), inner)], owner + offset)

    copies: Word = []
    if root_level == level:
        block = active[index:-1]
        donors = upper(block[0])
        for i in range(1, n + 1):
            offset = i * stride
            copies.append(seam(donors, offset))
            copies.extend(shift(block[1:], offset))
    else:
        # Each new copy has one open slot on its right. Fill the slots inside out.
        for i in range(n, 0, -1):
            offset = i * stride
            inner = shift(active[:-1], offset) + copies
            for k in range(level - 1, root_level, -1):
                segment = levels[k]
                inner = shift(segment[:-1], offset) + [
                    close(segment[-1], inner, owners[k], offset)]
            opened = root_list[-1]
            if index < len(root_list) - 1:
                copies = [seam(upper(root_list[index]), offset)]
                copies.extend(shift(root_list[index + 1:-1], offset))
                copies.append(close(opened, inner, owners[root_level], offset))
            else:
                inherited = upper(opened[:-1])
                parent, endpoint = opened[-1]
                if compare(endpoint, row, root, t) > 0:
                    column = shift_column(lower, offset - stride) + shift_column(inherited, offset)
                    copies = [_fix(column + [(parent, inner)], root + offset)]
                else:
                    copies = [seam(inherited, offset)] + inner

    result = active[:-1] + copies
    for k in reversed(range(level)):
        enclosing = levels[k]
        result = enclosing[:-1] + [close(enclosing[-1], result, owners[k], 0)]
    return result


def display(word) -> str:
    """NER pointer view. Displayed parents start at one."""
    if word == LIMIT:
        return "Limit"
    if not word:
        return "0"

    def segment(parent, top):
        base = str(parent + 1)
        if any(top):
            return base + "^" + display(top)
        return base if len(top) == 1 else base + "^" + str(len(top))

    return "".join("(" + (",".join(segment(p, h) for p, h in col) or "0") + ")"
                   for col in word)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Expand Limit along a sequence of natural indices.")
    parser.add_argument("indices", metavar="n", nargs="*", type=int)
    args = parser.parse_args()
    term = LIMIT
    for index in args.indices:
        if index < 0:
            parser.error("indices must be nonnegative")
        term = expand(term, index)
    print(display(term))

"""Bounded tests, Python 3.10+. Print the optional NER cross-check to a fresh file."""
import argparse
import hashlib
import json
from random import Random
from time import monotonic

from gwc_matrix import TOP, counts, seed, expand, options


def listing(A):
    pos, items = {}, []
    for j, c in enumerate(A):
        if not c.h:
            base = j
        pos[c] = j
        data = [c.h]
        if c.d:
            data.append(c.d)
        if c.r:
            data.extend((c.r, c.g))
        if c.k:
            data.append(c.k)
        item = ','.join(map(str, data))
        if c.slots:
            item += ';' + ','.join(map(str, c.slots))
        for t, s, f in sorted(c.wires, key=lambda e: (pos[e[0]], e[1], e[2])):
            item += ';' + str(pos[t]-base) + '^' + str(s) + ':' + '.'.join(map(str, f))
        items.append('[' + item + ']')
    return ''.join(items) or '0'


def via(n, *steps):
    A = seed(n)
    for m in steps:
        A = expand(A, m)
    return A


def landmarks():
    for d in range(1, 7):
        for r in range(1, 8):
            S = via(d+2, r+2)
            A = expand(S, 4)
            h = 1 + max(2, d) + r
            assert counts(A) == counts(S)[:-1] + tuple(range(h, h+4))
            X = expand(A[:-1], 2)
            for n in range(1, 8):
                assert counts(expand(X, n)) == counts(X)[:-1] + (h,) + (h+2,)*(n-1)
            bar = expand(X, 2)
            assert counts(expand(bar, 3)) == counts(bar)[:-1] + (h+1,h+3,h+2,h+4,h+3,h+5)
    assert counts(via(3, 3, 4, 2, 2, 2, 1)) == (1,2,4,4,5,6,6,5,4,5,8,7)
    assert counts(via(4, 2)) == (1,3,4)
    assert counts(via(4, 3)) == (1,3,4,5)
    assert counts(expand(TOP, 7)) == (1, 7)


def affordable(A):
    if not A or len(A) > 84:
        return False
    if any(len(t.slots)>480 or len(t.wires)>90 for t in A):
        return False
    if A[-1].g != -1:
        return True
    cost = 0
    for t, s, f in options(A[-1]):
        cost += 10 + (1+len(A[-1].wires)) * (1+len(t.slots)+len(A[-1].slots))
        if cost > 100000:
            return False
    return True


def check(n, out=None):
    landmarks()
    rng = Random(7603)
    total = branches = raises = records = 0
    high, width, digests, seen = 0, 0, hashlib.sha256(), set()
    start = monotonic()
    for _ in range(2*n):
        if total >= n or monotonic()-start > 90:
            break
        d, r = rng.choice((1,1,2,3,5,8)), rng.choice((1,1,2,3,7,11))
        A = via(d+2, r+2, rng.randint(3, 12))
        if rng.random()<0.16:
            A = seed(rng.randrange(2, 19))
        for step in range(130):
            if total >= n or not affordable(A):
                break
            a = counts(A)
            x = A[-1]
            m = rng.choice((2,2,2,2,3)) if x.g==1 else rng.choice((1,1,2,2,2,3,4)) if x.g>1 else rng.choice((0,1,1,1,2,2,3))
            if x.g == -1 and x.wires and A[-2].g == 0:
                m = 1
            if x.g == 0 and len(A)>25:
                m = rng.randrange(2)
            B = expand(A, m)
            C = expand(A, m+1)
            b = counts(B)
            assert not x.h or not m or (b[len(a)-1] == a[-1]-1)
            assert expand(A, 0) == A[:-1] and b < a
            # Reconstructing two fresh copies gives different Python addresses.
            assert b == counts(C[:len(B)])
            assert len(B) == len(A)-1 + m*(len(C)-len(B))
            if x.g == -1 and x.wires and A[-2].g == 0:
                visits = len(set(options(x)))
                high += sum(t.g>1 for t, s, f in options(x) if s>0)
                branches += visits>1
                raises += 1
                width = max(width, visits)
            total += 1
            if (a,m) not in seen and len(b)<180:
                seen.add((a,m))
                line = json.dumps([a,m,b,listing(A) if records%4==0 else None],
                                  separators=(',',':'))+'\n'
                digests.update(line.encode('ascii'))
                records += 1
                if out:
                    out.write(line)
            if not B:
                break
            if x.g == -1 and x.wires and A[-2].g == 0:
                k = rng.randrange(len(A)-1, len(B)) if rng.random()<0.45 else len(B)-1
                B = B[:k+1]
            elif len(B)>68 and len(B)>len(A) or rng.random()<0.15:
                B = B[:rng.randint(max(1,len(A)-1), len(B))]
            A = B
    assert total == n, 'time limit'
    print(dict(steps=total, returns=raises, multiple=branches, most=width,
               transferred=high, records=records, sha256=digests.hexdigest()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--cases', type=int, default=50000)
    parser.add_argument('--export', help='new JSONL file for check_matrix.cjs')
    args = parser.parse_args()
    if not 0 < args.cases <= 160000:
        parser.error('choose 1 to 160000')
    if args.export:
        with open(args.export, 'x', encoding='ascii', newline='\n') as stream:
            check(args.cases, stream)
    else:
        check(args.cases)

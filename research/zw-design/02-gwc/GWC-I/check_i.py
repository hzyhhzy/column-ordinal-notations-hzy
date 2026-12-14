"""Finite, bounded regression checks for GWC-I, Python 3.10+."""
import argparse
import hashlib
import json
from random import Random
from time import monotonic

from gwc_i import TOP, Col, base, receiver, direct, counts, expand, seed, faces


def via(d, *steps):
    A = seed(d)
    for n in steps:
        A = expand(A, n)
    return A


def listing(A):
    labels = []
    for digit, x in zip(counts(A), A):
        fields = [x.h, x.d, x.r, x.m, x.k, x.p, x.b, x.j, x.hold]
        while len(fields) > 1 and fields[-1] == (-1 if len(fields) == 4 else 0):
            fields.pop()
        s = str(digit)+'|' + ','.join(map(str, fields))
        if x.slots:
            s += ';' + ','.join(map(str, x.slots))
        for i, (t, a, f) in enumerate(x.wires):
            s += ';'+('*' if i in x.picked else '')+str(t)+'^'+str(a)+':'+'.'.join(map(str, f))
        labels.append('[' + s + ']')
    return ''.join(labels) or '0'


def landmarks():
    for d in range(1, 9):
        for r in range(1, 9):
            S = via(d+2, r+2)
            A = expand(S, 6)
            h = 1 + max(2, d) + r
            assert counts(A) == counts(S)[:-1] + (h, h+2, h+3, h+4, h+5, h+6)
            for j in range(2, 5):
                B = expand(A[:len(S)+j+1], 6)
                expected = tuple(h+j+1+i*(j-1) for i in range(6))
                assert counts(B)[-6:] == expected
    assert counts(via(4, 2)) == (1, 3, 4)
    assert counts(via(4, 2, 1, 1)) == (1, 3, 2)
    assert counts(via(4, 3)) == (1, 3, 4, 5)
    assert counts(via(3, 3, 4, 4)) == (1, 2, 4, 4, 6, 7, 7, 8, 9, 10)
    assert counts(via(3, 3, 5, 4)) == (1, 2, 4, 4, 6, 7, 8, 8, 10, 12, 14)
    assert counts(via(4,3,6,2,2,2,2)) == (1,3,4,4,6,7,8,9,9,11,12,17,28)
    assert counts(via(4,3,7,2,2,1,1,3)) == (1,3,4,4,6,7,8,9,10,10,13,17,28,39)
    assert counts(expand(TOP, 8)) == (1, 8)


def safe(A):
    if not A or len(A) > 88:
        return False
    if any(len(x.slots) > 350 or len(x.wires) > 64 for x in A):
        return False
    x = A[-1]
    if x.m == 1:
        H = head(A)
        return (len(x.wires)+1)*(len(x.slots)+1) < 13500
    return True


def head(A):
    j = len(A)-1
    while A[j].m >= 0:
        j -= 1
    return A[j:]


def inspect(A):
    for x in A:
        if x.m < 0:
            H = [x]
            continue
        assert x.r and (x.d,x.h,x.r,x.k) == (H[0].d,H[0].h,H[0].r,H[0].k)
        assert not x.b or (H[x.b].m == 1)
        assert not x.hold or H[x.hold].m >= 2
        assert all(i < len(x.wires) for i in x.picked)
        assert tuple(sorted(set(x.picked))) == x.picked
        if x.m == 1 and base(x):
            t = receiver(H, x)
            y = direct(H, x)
            if t:
                assert H[t].m > H[base(x)].m and y.hold == base(x)
            else:
                assert y.m == H[base(x)].m
        assert not x.p or H[x.p].m >= 1
        assert x.m or not (x.wires or x.slots or x.b)
        assert len(set((t, f) for t, _, f in x.wires)) == len(x.wires)
        for t, s, f in x.wires:
            assert 0 <= s <= x.r+2 and H[t].m >= 2
            v = H[t].slots
            assert len(f) == len(set(f)) == len(v)
            assert all(0 <= j < len(x.slots) and abs(v[i]) == abs(x.slots[j])
                       for i, j in enumerate(f))
        H.append(x)


def core(x):
    """Ignore orphaned slots. They are always erased before they can matter."""
    return (x.m, x.p, x.b, x.j, x.picked, x.hold, x.slots if x.wires else (), x.wires)


def adjacent(A, i, target):
    """Check a real leftmost path from a new tag to its predecessor."""
    target = core(A[target])
    B = A[:i+1]
    for _ in range(350):
        if core(B[-1]) == target:
            return True
        if B[-1].m <= 0:
            raise AssertionError((counts(A),i,target))
        if not safe(B):
            return False
        B = expand(B,1)[:i+1]
    return False


def run(N, out=None):
    landmarks()
    rnd, start = Random(176138), monotonic()
    seen, digest = set(), hashlib.sha256()
    steps = active = routed = cases = most = paths = 0
    for _ in range(3*N):
        if steps >= N or monotonic()-start > 115:
            break
        d = rnd.choice((1,1,2,2,3,4,7))
        r = rnd.choice((1,1,2,3,6,10))
        A = via(d+2, r+2, rnd.randint(2,16))
        if rnd.randrange(7) == 0:
            A = seed(rnd.randrange(2,18))
        for _ in range(95):
            if steps >= N or not safe(A) or monotonic()-start > 115:
                break
            a, x = counts(A), A[-1]
            if x.m == 1 and x.wires:
                n = rnd.choice((1,1,1,2,2))
            elif x.m >= 2:
                n = rnd.choice((1,1,2,2,2,3,4))
            else:
                n = rnd.choice((0,1,1,2,2,3)) if len(A) <= 28 else rnd.randrange(2)
            B = expand(A,n)
            C = expand(A,n+1)
            assert expand(A,0) == A[:-1] and B == C[:len(B)]
            b = counts(B)
            i = len(A)-1
            assert b < a and (not x.h or not n or b[i] == a[i]-1)
            assert len(B) == i + n*(len(C)-len(B))
            if x.m>0 and n>=2:
                D=counts(C)[i:]
                assert len(D)==n+1 and all(D[j]==D[0]+j*(D[1]-D[0]) for j in range(n+1))
            if steps%27 == 0:
                inspect(A)
            if x.m == 1 and x.wires:
                active += 1
                width = len(C)-len(B)
                most = max(most,width)
                assert width == 1
                routed += bool(receiver(head(A), x))
            if n >= 1 and steps%4 == 0:
                w=len(C)-len(B)
                if x.m>=2 or x.m<0 and x.r>1 and not x.k:
                    j=len(C)-1
                    if C[j-1].m>=0:
                        paths+=adjacent(C,j,j-1)
                if x.m==1 and (x.b or base(x)):
                    j=i+rnd.randrange(w)+n*w
                    paths+=adjacent(C,j,j-w)
            steps += 1
            if (a,n) not in seen and len(B)<135 and max(a,default=0)<3000:
                seen.add((a,n))
                line = json.dumps((a,n,b,listing(A) if cases%4==0 else None),
                                  separators=(',',':'))+'\n'
                cases += 1
                digest.update(line.encode('ascii'))
                if out:
                    out.write(line)
            if not B:
                break
            if len(B)>i+1 and (len(B)>65 or rnd.random()<(0.42 if x.m==1 else 0.14)):
                B=B[:rnd.randrange(i+1,len(B)+1)]
            A=B
    assert steps == N, f"time limit at {steps} steps"
    print(dict(steps=steps, active=active, routed=routed, maxPacket=most,
               paths=paths, records=cases, sha256=digest.hexdigest()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--cases', type=int, default=30000)
    parser.add_argument('--export', help='a fresh JSONL file for the JS cross-check')
    args = parser.parse_args()
    if not 0<args.cases<=120000:
        parser.error('choose 1 to 120000')
    if args.export:
        with open(args.export, 'x', encoding='ascii', newline='\n') as f:
            run(args.cases, f)
    else:
        run(args.cases)

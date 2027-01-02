"""Shared initial edge of iBLP, repeated X and actual address tests.

python -B papers/ard/shared.py [--save]
The physical equalities use the original starred interpreter. Only the
address checks assert that specific composites occur in the standard tree.
"""
from argparse import ArgumentParser
from pathlib import Path
from random import Random
import json

from decor import add, check, load, Pattern, stats, step
from gaps import control, graft

X = load("03011")
EDGE = load("020000")
EMPTY = load("0200000")
TARGET = "030120000"+"1"*12


def common(t):
    """Append X without its first edge. All blocks share 0 and 1."""
    n = len(t.rows)-1
    assert n and t.rows[1] == [0,1]
    at = lambda j: j if j <= 1 else n-1+j
    return Pattern([t.rows[0] + X.rows[0][1:]]
                   + t.rows[1:] + [list(map(at, r)) for r in X.rows[2:]],
                   t.mask + [set(map(at, r)) for r in X.mask[2:]])


def share(ys):
    t = EDGE
    for y in ys:
        a = len(t.rows)
        t = graft(common(t), a, y)
    return t


def address():
    target = load(TARGET)
    assert target.rows[-1] == [0,1,2,7] and target.rows[0][-1] == 2
    check(step(target, 0), X, "address")
    check(step(target, 1), control(X,[2],1), "address")
    x = X
    for k in range(2,16):
        x = graft(X,2,x)
        check(step(target, k), x, "address")
        check(step(step(target, 1), k), share([EMPTY]*k), "common_edge")


def extended(t, seats, payload):
    """X blocks with independent p-like rows after U, all over the same a."""
    a = len(t.rows)
    out = common(t)
    for y in seats:
        s = len(out.rows)
        out = graft(control(out,[0,1,a],2),s,y)
    return graft(out,a,payload)


def verify_extension(t, seats, y):
    a = len(t.rows)
    w = extended(t,seats,EMPTY)
    s = len(w.rows)
    z = control(w,[0,1,a],2)
    check(step(z,1),control(w,[a],1),"seat_empty")
    zchain = w
    for n in (2,3,4):
        zchain = graft(w,a,zchain)
        check(step(z,n),zchain,"seat_empty")
    root = control(y,[0],1)
    for n in (2,3,4):
        inner = extended(t,seats+[root],EMPTY)
        check(step(inner,n),extended(t,seats+[y]*n,EMPTY),"seat_root")
        check(step(inner,1),control(extended(t,seats+[y],EMPTY),[0,1,a],2),"seat_root")
        outer = extended(t,seats,root)
        q = t
        for _ in range(n):
            q = extended(q,seats,y)
        check(step(outer,n),q,"extended_root")
    if not y.is_zero() and not y.is_succ():
        for n in (0,1,2,3):
            u = step(y,n)
            check(step(extended(t,seats+[y],EMPTY),n),
                  extended(t,seats+[u],EMPTY),"seat_positive")
            check(step(extended(t,seats,y),n),
                  extended(t,seats,u),"extended_positive")
    assert z.rows[s] == [0,1,a,s]


def target2():
    key = "030120000"+"1"*11+"2001"
    q = control(X,[0,1,2],2)
    z = load(key)
    check(z,control(q,[0,1,2,7],3),"second_address")
    check(step(z,0),q,"second_address")
    check(step(z,1),control(q,[7],1),"second_address")
    chain = q
    for n in range(2,16):
        chain = add(q,chain)
        check(step(z,n),chain,"second_address")


def test(t, y):
    a = len(t.rows)
    d = common(t)
    root = control(y, [0], 1)
    w = graft(d, a, root)
    prev = graft(d, a, y)
    check(step(w, 0), prev, "root")
    check(step(w, 1), control(prev,[0,1],1), "root")
    for n in (2,3,5):
        out = prev
        for _ in range(1,n):
            out = graft(common(out),len(out.rows),y)
        check(step(w,n),out,"root")

    if not y.is_zero() and not y.is_succ():
        for n in (0,1,2,3):
            check(step(prev,n),graft(d,a,step(y,n)),"positive")

    q = step(d,0)
    check(step(d,1),control(q,[len(q.rows)-1],1),"empty")
    chain = q
    for n in (2,3,4):
        chain = add(chain,q)
        check(step(d,n),chain,"empty")


def first_edge(y):
    # Suffix after visible root z.  P is the first new positive point.
    s = load("022")
    z = 2
    x = graft(s,z,y)
    p = len(s.rows)
    for n in (2,3):
        u = x
        for _ in range(1,n):
            u = graft(u,z,y)
        check(step(control(x,[p],1),n),u,"first_fixed")
        u = x
        j = p
        for _ in range(1,n):
            u,j = graft(u,j,y), len(u.rows)
        check(step(control(x,[z,p],1),n),u,"first_moved")


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--save",action="store_true")
    args = p.parse_args()
    address()
    target2()
    rng = Random(1302030)
    seeds = ("02","022","023","0222","03011","030112","0301122","03012")
    for seed in seeds:
        y = load(seed)
        for _ in range(6):
            if len(y.rows)>140:
                break
            t = share([load(rng.choice(seeds)) for _ in range(rng.randrange(0,4))])
            test(t,y)
            verify_extension(t,[load(seed),load('022')],y)
            first_edge(y)
            if y.is_zero() or y.is_succ():
                break
            y = step(y,rng.choice((0,1,2,3)))
    result = json.dumps(dict(stats),sort_keys=True,indent=2)
    print(result)
    if args.save:
        Path(__file__).with_name("shared-results.json").write_text(result+"\n",encoding="utf8")


if __name__ == "__main__":
    main()

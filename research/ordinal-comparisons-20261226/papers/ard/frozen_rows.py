"""A frozen (x,i,a) in the original iBLP. Positive cuts must commute with
erasure, including the actual star lists. Run with --save for the report."""
from __future__ import annotations
from argparse import ArgumentParser
from pathlib import Path
from random import Random
import json

from decor import Pattern, check, load, stats, step
from gaps import control, graft
from iblp import Line, scan
from iblp_original import _tr

ADDR = '030120000' + '1'*11 + '2002'
D = load(ADDR)
Q = load('03011')
Q = control(Q, [0,1,2], 2)


def project(x, z, b=None):
    """0 maps to z; local positive j to b+j. Frozen labels are kept separately."""
    b = z if b is None else b
    assert 0 <= z <= b < len(x.rows)
    rows, mask, tags = [x.rows[0][b:]], [set()], {}
    def inv(u):
        assert u == z or u > b
        return 0 if u == z else u - b
    for j in range(b+1, len(x.rows)):
        r = x.rows[j]
        if r[0] < z:
            assert len(r) == 5 and x.rows[0][j-1] == 3 and not x.mask[j]
            v,i,a,p,t = r
            assert v < i < a < z and x.rows[a][-2] == i and p >= z and t == j
            rows.append([inv(p),inv(t)])
            rows[0][j-b-1] = 1
            tags[j-b] = (v,i,a)
        else:
            rows.append(list(map(inv,r)))
        mask.append(set(map(inv,x.mask[j])))
    return Pattern(rows,mask),tags


def stars(x,y,tags,z,b):
    for j in range(1,len(y.rows)):
        for v in y.mask[j]:
            assert v
            path = _tr(y,j,y.rows[j].index(v)+1)
            real = _tr(x,j+b,x.rows[j+b].index(v+b)+1)
            assert path and real == [t+b if t else z for t in path]
            assert not any(t in tags for t in path[:-1])
            stats['chases'] += 1
            stats['chase_rows'] += len(path)-1


def compare(x,z,b,n):
    y,tags = project(x,z,b)
    assert tags and len(y.rows)-1 not in tags and not y.is_succ()
    stars(x,y,tags,z,b)
    r = step(x,n)
    p,q = project(r,z,b)
    w = step(y,n)
    check(w,p,"ordinary_cut")
    sites = []
    geom,phi = scan([None]+[Line(d,tuple(r)) for r,d in zip(y.rows[1:],y.rows[0])],n,sites=sites)
    assert [(g.p,g.pts) for g in geom[1:]] == list(zip(w.rows[0],map(tuple,w.rows[1:])))
    prev = y.rows[-1][-1-y.rows[0][-1]]
    pred = dict(tags)
    if n == 1:
        sites = [phi]
    for f in sites:
        for j,tag in tags.items():
            if j >= prev and j in f:
                assert w.rows[f[j]] == [f[y.rows[j][0]],f[j]]
                pred[f[j]] = tag
                stats['moved_tags'] += 1
    assert pred == q
    if len(pred) > len(tags):
        stats['cuts_moving_tags'] += 1
    if b > z:
        stats['with_gap'] += 1
    return r


def chain(n):
    t = Q
    for i in range(1,n+1):
        root = 7*(i-1)
        t = control(t,[root,root+1,root+2,root+7],3)
        if i < n:
            for row, stride in zip(Q.rows[2:],Q.rows[0][1:]):
                t = control(t,[root+7+k for k in row[:-1]],stride)
    return t


def addr():
    assert D.rows[-1] == [0,1,2,7,8,9] and D.mask[-1] == {8}
    check(step(D,0),chain(1),"seed")
    x = chain(2)
    while len(x.rows)>10:
        x.cut()
    check(step(D,1),x,"seed")
    for n in range(2,25):
        out = step(D,n)
        check(out,chain(n),"address")
        for j in range(1,n+1):
            v,t = project(out,7*j)
            assert t == {1:(7*j-7,7*j-6,7*j-5)}
            if j == n:
                assert v.rows == [[1],[0,1]]
            else:
                check(v,chain(n-j),"nested")
        u = 7*(n-2)
        check(step(out,1),control(step(out,0),[u,u+1,u+2,n*7],3),"restart_one")
    for j in range(2,11):
        x = chain(j)
        u,b = project(x,7*(j-1))
        assert u.rows[-1] == [0,1,2,7,8]
        p = step(u,0)
        z = p
        for n in (2,3,4,5):
            z = graft(p,7,z)
            check(z,step(u,n),"inner_restart")
        # This is a virtual restart. The outer native index still depends
        # on the frozen prefix unless j=1.
    v = chain(1)
    p = step(v,0)
    z = p
    for n in range(2,9):
        z = graft(p,7,z)
        check(z,step(v,n),"native_restart")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--batch',type=int,default=130)
    ap.add_argument('--save',action='store_true')
    args = ap.parse_args()
    addr()
    rng = Random(716220)
    for _ in range(args.batch):
        n = rng.randint(3,9)
        z = 7*rng.randint(1,n-1)
        cur = chain(n)
        for j in range(80):
            if len(cur.rows) <= z+2 or len(cur.rows)>165:
                break
            y,t = project(cur,z)
            if not t or len(y.rows)-1 in t or y.is_succ():
                break
            k = rng.choice([0,0,0,1,1,2,2,3])
            result = compare(cur,z,z,k or 2)
            cur = result if k else step(cur,0)
    # Additional synthetic fixtures with a literal gap between root and suffix.
    # Only the preceding run through descendants of D asserts reachability.
    for gap in ("02","0222","03011","0301112"):
        pre = graft(Q,7,load(gap))
        b = len(pre.rows)-1
        for j in range(1,7):
            nxt = graft(pre,7,chain(j))
            nxt.rows[b+1] = [0,1,2,7,b+1]
            nxt.rows[0][b] = 3
            for i in (1,2,3,4):
                compare(nxt,7,b,i)
    result = json.dumps(dict(stats),sort_keys=True,indent=2)
    print(result)
    if args.save:
        Path(__file__).with_name("frozen_rows-results.json").write_text(result+"\n",encoding="utf8")


if __name__ == "__main__":
    main()

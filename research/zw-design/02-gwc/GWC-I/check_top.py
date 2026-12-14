"""Check the full block correspondence in the top parameter theorem."""
from collections import Counter
from random import Random
from time import monotonic

from check_future import typ, viable
from gwc_i import faces, counts, expand, seed

rng = Random(93992)
end = monotonic()+50.0


def project(x, u):
    # Keep the first low row and the last u individual rows.
    b = x.d - u
    if x.d:
        assert b >= 2
    slots = x.slots
    cut = {i for i,k in enumerate(slots) if 1 < abs(k) <= b}
    for i,k in enumerate(slots):
        if abs(k)==1:
            sign=1 if k>0 else -1
            assert slots[i:i+b] == tuple(sign*j for j in range(1,b+1))
    assert len(cut)==sum(abs(k)==1 for k in slots)*(b-1)
    keep = tuple(i for i in range(len(slots)) if i not in cut)
    to = {a:j for j,a in enumerate(keep)}
    values = tuple((1 if slots[i]>0 else -1)*(max(1,abs(slots[i])-b+1)) for i in keep)
    return keep,to,values


def trace(A, n, u, positive):
    global_attrs=[]
    for x in A:
        if x.m<0:
            cols = []
        keep, to, v = project(x,u)
        def mapped(t,f):
            return tuple(to[f[i]] if f[i]>=0 else -1 for i in cols[t][0])
        w = tuple((t,a,mapped(t,f)) for t,a,f in x.wires)
        for t,a,f in x.wires:
            for i,k in enumerate(cols[t][3].slots):
                if abs(k)==1:
                    assert f[i:i+x.d-u]==tuple(range(f[i],f[i]+x.d-u))
        if x.m==1 and x is A[-1] and positive:
            down, there,_ = project(x,u+1)
            tests=tuple((t,a,tuple(there[f[i]] if f[i]>=0 else -1
                                   for i in project(cols[t][3],u+1)[0]))
                        for k,a,f in faces([c[3] for c in cols],x)
                        for t in (x.wires[k][0],))
        else:
            tests=()
        cols.append((keep,to,v,x))
        global_attrs.append((x.h, x.d-n if x.d else None, x.r, x.m, x.k, x.p, x.b, x.hold, x.picked, x.j, v, w, tests))
    return (tuple(global_attrs),tuple(c-(n if x.d else 0) for c,x in zip(counts(A),A)))


def run(steps):
    lo = 2*len(steps)+4
    ns = lo,lo+1,lo+6
    words=[seed(n) for n in ns]
    u=0
    for j,v in enumerate([*steps,0]):
        if any(A and not viable(A,v) for A in words) or monotonic()>end:
            return None
        # Identifying the complete shape at each step checks both the
        # frontier visible before and the new packet after an actual return.
        shapes=[trace(A,n,u,v>0) for A,n in zip(words,ns)]
        assert shapes[0]==shapes[1]==shapes[2],(steps,j)
        if j==len(steps):
            return u
        if words[0] and words[0][-1].m==1 and v>0:
            u+=1
        words=[expand(A,v) for A in words]


if __name__=='__main__':
    tally = Counter()
    for attempt in range(4500):
        if tally.total()>=1800 or monotonic()>end:
            break
        start=rng.choice(([],[2],[3,6,2,2,1],[3,6,3,2,1,1],[4,7,2,2,2,1,1],[3,7,2,2,2,1,1]))
        steps=start+[rng.choice((0,0,1,1,1,2,2,3,5)) for _ in range(rng.randint(1,9))]
        u=run(steps)
        if u is not None:
            tally[u]+=1
    print('top samples',tally.total(),'by number of returns',dict(sorted(tally.items())))
    assert tally.total()==1800

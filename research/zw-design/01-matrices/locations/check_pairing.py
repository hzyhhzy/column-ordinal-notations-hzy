"""Finite checks of the two-step WBM-C return formulas. Python 3.10+.

Latest comparison is of complete ordered lists (target, inverse table, carry).
Only the fixed starting segment uses links() in the predictor. All longer lists
are predicted by adding identity wires alone, then checked against wbm_c.py.
Pass the directory containing wbm_c.py as an optional argument.
"""
from collections import defaultdict, deque, Counter
from time import monotonic
from a3_oracle import concrete as C


def old_families(prefix):
    # Work with forward tables until the last moment, exactly as in the rule.
    raw = defaultdict(dict)
    for t, M, p in C.links(prefix):
        raw[t][M] = min(p, raw[t].get(M,p))
    basis = []
    for t, rows in sorted(raw.items()):
        for M,p in sorted(rows.items(), key=lambda item: sorted(item[0])):
            if p and any(M < N for N in rows):
                continue
            inverse = tuple((a,j,i) for a,i,j in sorted(M))
            covered = {(a,j) for a,i,j in M}
            missing = tuple(j for j in C.spine(prefix,len(prefix)-1)
                            if any((a,j) not in covered for a in range(1,prefix[-1].d+1)))
            basis.append((t,inverse,p,missing))
    return basis


def predict(W, pos, ell, basis, totals):
    q,d = W[pos[ell]].q,W[pos[ell]].d
    if q < 2 or d < 2:
        return []
    forced, pairs, extra = 0,0,0
    answer = []
    for t,M,p,missing in basis:
        if W[t].q < q:
            continue
        if p:
            forced += 1
            answer.append((t,M,p))
        else:
            forced += len(missing)
            pairs += 1
            if not missing and not ell:
                extra += 1
            carry = missing + tuple(pos[1:ell+1])
            answer.extend((t,M,z) for z in (carry or (pos[0],)))
    v = list(C.spine(W,pos[0]))
    for i in range(ell):
        if W[pos[i]].q >= q:
            M = tuple((a,j,j) for a in range(1,d+1) for j in v)
            answer.extend((pos[i],M,z) for z in pos[i+1:ell+1])
        v.append(pos[i+1])
    formula = forced + pairs*ell + extra + sum(
        ell-i for i in range(ell) if W[pos[i]].q >= q)
    assert len(answer) == formula
    totals['fallback'] += extra
    return answer


def check(A, copies, totals, deadline):
    x,d = len(A)-1,A[-1].d
    if x < 2 or d<2 or A[-1].p == (0,):
        return
    b = x-A[-1].p[-1]
    first = C.expand(A,1,stop=42)
    width = len(first)-x
    if x+width*copies > 41 or width > 12:
        return
    W = C.expand(A,copies)
    assert len(W) == x+width*copies
    pos = [x+j*width+u for j in range(copies) for u in range(b)]
    basis = old_families(W[:x+1])
    totals['parents'] += 1
    for u in range(width):
        counts = []
        initial = None
        for j in range(copies):
            if monotonic() >= deadline or totals['tips'] > 30000:
                raise TimeoutError(dict(totals))
            y = x+j*width+u
            B = W[:y+1]
            real = list(C.returns(B))
            if u < b:
                expected = predict(W,pos,j*b+u,basis,totals)
                assert expected == real, (C.counts(A),j,u,real,expected)
                totals['matrix tips'] += 1
            else:
                normal = [(t, tuple((h,v if v!=y else -1,w) for h,v,w in M),
                           z if z!=y else -1) for t,M,z in real]
                if j == 0:
                    initial = normal
                assert normal == initial,(C.counts(A),u,j,normal,initial)
                totals['return tips'] += 1
            counts.append(len(real))
            totals['tips'] += 1
            totals['entries'] += len(real)
        if u>=b:
            assert len(set(counts)) == 1
        elif W[x+u].q < 2:
            assert max(counts) == 0
        else:
            q = W[x+u].q
            assert all(a<b0 for a,b0 in zip(counts,counts[1:]))
            second = b*sum(W[x+i].q>=q for i in range(b))
            assert all(counts[j+2]-2*counts[j+1]+counts[j]==second
                       for j in range(int(u==0),copies-2))
            totals['nonconstant offsets'] += 1


def main():
    totals = Counter()
    deadline = monotonic()+25
    todo = deque([C.from_counts(w) for w in
        [(1,3,4,7),(1,3,4,8,15,25),(1,3,4,8,16,31)]])
    todo.extend(C.expand(C.seed(d+2),k) for d in range(2,5) for k in range(3,8))
    seen = set()
    while todo and len(seen) < 640:
        W = todo.popleft()
        if W in seen:
            continue
        if monotonic()>deadline:
            raise TimeoutError(dict(totals))
        seen.add(W)
        check(W,6,totals,deadline)
        if len(W) < 12 and W[-1].q>=2 and W[-1].p != (0,):
            U = C.expand(W,2,stop=12)
            for i in range(len(W),len(U)+1):
                if U[i-1].q>=2 and len(todo)<2500:
                    todo.append(U[:i])
    print("sampled",len(seen), dict(totals))


if __name__ == "__main__":
    main()

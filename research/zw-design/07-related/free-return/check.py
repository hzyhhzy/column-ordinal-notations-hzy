"""Small, bounded checks of free.py. Never run the default F(2)."""
from itertools import islice
from math import factorial
from random import Random
from types import FunctionType
from free import F
from children import children


def direct(n, h):
    left = 2000
    def bounded(x, t, A):
        nonlocal left
        left -= 1
        assert left >= 0 and len(A) <= 200 and x <= 2000
        return body(x, t, A)
    body = FunctionType(F.__code__, {"F": bounded})
    y = bounded(n, h, [])
    assert y - n == 2000 - left
    return y


def check_table(A):
    assert len(A) <= 2950
    for l, (s, B, f) in enumerate(A):
        assert len(B) == len(f) == len(set(f)) <= l
        assert all(0 <= x < l and A[x][0] == B[j][0] for j, x in enumerate(f))
        if len(B) == l:
            assert all(x == j for j,x in enumerate(f))
            assert all(a is b for a,b in zip(B,A))


def returns(A):
    for l, (_, B, f) in enumerate(A):
        for i, (_, C, _) in enumerate(B):
            if i == len(C) == f[i]:
                yield l, i


def specification(X, choice):
    h, A = X
    if isinstance(choice, int):
        assert h and 0 <= choice <= 18
        for j in range(choice):
            A = A + [(h-1, A, range(len(A)))]
        return (h-1, A), lambda x:x
    l, i = choice
    k, B, f = A[l]
    assert len(B[i][1]) == f[i] == i
    assert all(a is b for a,b in zip(A[:i+1], B))
    r = B[i][0]
    M = {x:x for x in range(i)}
    for j, (s, _, _) in enumerate(B):
        if s < r:
            assert M.get(j, f[j]) == f[j]
            M[j] = f[j]
        if s <= r and j < i:
            assert f[j] == j
    assert len(M) == len(set(M.values()))
    u = [len(B) + x for x in range(len(A))]
    for j,x in M.items():
        u[x] = j
    assert len(set(u)) == len(A)
    Y = B + [(s, P, [u[x] for x in p]) for s, P, p in A]
    return (k, Y), u.__getitem__


# Invoke the exact body, but replace its immediate recursive calls by a spy.
# It follows the chosen child and never descends into unselected subtrees.
class Found(Exception):
    pass


def step(X, choice):
    h, A = X
    assert len(A) <= 1400
    assert sum(len(f) for _,_,f in A) <= 20000
    (k,B), u = specification(X, choice)
    count = 0
    for tag in returns(A):
        if tag == choice:
            break
        count += 1
    else:
        assert isinstance(choice, int)
        count += choice
    assert count <= 2500
    def compare(s,P):
        assert s == k and len(P) == len(B)
        for (a,V,p), (b,W,q) in zip(P,B):
            assert a == b and list(p) == list(q)
            if isinstance(choice, int) and len(V) >= len(A):
                assert len(V) == len(W)
            else:
                assert V is W
    compare(*next(islice(children(h,A),count,count+1)))
    def spy(n,s,P):
        nonlocal count
        if count:
            count -= 1
            return n+1
        compare(s,P)
        raise Found(P)
    try:
        FunctionType(F.__code__, {"F": spy})(20,h,A)
    except Found as caught:
        actual, = caught.args
        check_table(actual)
        return (k,actual), u
    raise AssertionError("the selected call did not take place")


def declared_afterwards():
    X, _ = step((4,[]), 11)
    X, _ = step(X, 3)                 # D=11, pack=12, unpack=13
    X, _ = step(X, 1)                 # Y=14, strictly after D
    X, _ = step(X, 2)                 # receivers 15,16
    trace = [14]
    for choice in [(12,4), 1, (28,0), (13,5), (58,11), (57,0)]:
        X, u = step(X, choice)
        trace.append(u(trace[-1]))
    assert trace == [14,26,26,14,27,26,14]
    return trace


def induct(m):
    X,_ = step((4,[]), 6)             # ordinary pivots 0..3, entry pivot 4
    X,_ = step(X, 0)
    X,_ = step(X, 3)                  # X=6, step command=7, final receiver=8
    X,u = step(X, (5,4))             # return to the entry at height 3
    x = u(6)
    L = len(X[1])
    X,_ = step(X,m)                   # m receivers sharing one pivot
    def call(row, i, position):
        nonlocal X
        k,B,f = X[1][row]
        assert f[position] == x and f[i] == i
        X,u0 = step(X,(row,i))
        assert u0(x) == position
        return len(B), position
    nxt = L+m-1 if m else 5+8
    for j in range(m):
        a,x = call(nxt,0,5+6)
        saved = a-1 if j+1 < m else 5+8
        recv = len(X[1])
        X,_ = step(X,1)               # d_i
        a,x = call(5+7,3,6)          # f
        fun = len(X[1])
        X,_ = step(X,1)               # f produces an implication command
        b,x = call(a+recv,2,5+6)     # d_i receives it
        c,x = call(b+fun,1,6)        # implication receives next continuation
        nxt = c+saved
    a,x = call(nxt,0,6)
    assert x == 6
    return len(X[1])


def mass(X, tags):
    h, A = X
    total = 0
    for j, (k,B,f) in enumerate(A):
        if len(B) == j:
            assert k >= h
            if k == 0:
                total += factorial(tags[j]+1)
        for q, (s,C,p) in enumerate(B):
            if s == 0 and q == len(C):
                assert k == 0 and tags[f[q]] >= len(B)
                assert all(t == 0 and len(U) == i for i,(t,U,v) in enumerate(B[q:], q))
    return total


def transfer(X, tags, action):
    h,A = X
    before = mass(X,tags)
    Y,u = step(X,action)
    bottom = False
    if isinstance(action, int):
        tag = len(A)+action if h == 1 else None
        out = tags + [tag]*action
    else:
        row,i = action
        _,B,f = A[row]
        bottom = B[i][0] == 0
        if bottom:
            prefix = tags[:i] + [len(B)-1]*(len(B)-i)
        else:
            prefix = [tags[x] for x in f]
        out = prefix + tags
        assert all(out[u(x)] == tags[x] for x in range(len(A)))
    after = mass(Y,out)
    if bottom:
        assert after < before
    return Y,out,bottom


def samples():
    r = Random(175)
    R = G = Z = 0
    for _ in range(160):
        X, tags = (r.randrange(1,6),[]), []
        for _ in range(8):
            h,A = X
            if len(A)>30:
                break
            choices = list(islice(returns(A), 50))
            if h and (not choices or r.randrange(2)):
                tag = r.randrange(6)
                G += 1
            elif choices:
                tag = r.choice(choices)
                R += 1
            else:
                break
            X,tags,z = transfer(X,tags,tag)
            Z += z
    return R,G,Z


if __name__ == '__main__':
    assert all(direct(0,h)==1 and direct(1,h)==h+2 for h in range(7))
    row = [direct(x,1) for x in range(6)]
    assert row == [1,3,5,8,18,168]
    print("height 1:", row)
    print("packing and opening:", declared_afterwards())
    print("induction (0..3), final table lengths:", [induct(m) for m in range(4)])
    print("additional returns, growths, bottom returns (subset):", samples())

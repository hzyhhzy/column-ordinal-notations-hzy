"""A finite MCS-omega replay of the mixed third-order query, no long descent.

A slot stores a main star-2 edge and optional low auxiliary tables.  The two
local simplifications use the suffix and grade lemma of well-order.zh-CN.md.
Use --check to check degree drops on both sides of the level boundary. Suffix clearing is
batched by the proved suffix lemma, to avoid long fixed-width descents.
"""
import sys
from time import monotonic
import mcs_omega as m

W, H = (10, 8) if "--pi" in sys.argv else (8, 6)
CHECK = "--check" in sys.argv
START = monotonic()
STEPS = 0
MICRO = 0
PEAK = [0, 0]


def limit(a, n):
    global STEPS
    STEPS += 1
    if STEPS > 15000 or not 0 <= n <= 24 or monotonic() - START > 15:
        raise RuntimeError("test bound")
    size = sum(len(f) for col in a for _, f in col)
    PEAK[0] = max(PEAK[0], len(a))
    PEAK[1] = max(PEAK[1], size)
    if (size + len(a)) * (n+1) > 1_500_000:
        raise RuntimeError("copy bound")
    if n and a[-1] and a[-1][-1][0] and len(a) ** 2 * (n+1)**2 > 15_000_000:
        raise RuntimeError("size bound")
    b = m.expand(a, n)
    PEAK[0] = max(PEAK[0], len(b))
    PEAK[1] = max(PEAK[1], sum(len(f) for col in b for _, f in col))
    return b


def trim(a, count):
    assert count <= len(a)
    return a[:count]


def main_edge(a, i, k):
    hits = [(j, f) for j, cell in enumerate(a[i*W+k]) for _, f in [cell]
            if m.level(cell) == (1, 2)]
    if not hits:
        return None
    assert len(hits) == 1
    j, f = hits[0]
    p = f[0][0] // W
    assert f == tuple((p*W+l, i*W+l) for l in range(k+1))
    return j, p


def parent(a, i, k):
    hit = main_edge(a, i, k)
    return None if hit is None else hit[1]


def ancestors(a, i, k):
    path = []
    while (j := parent(a, i, k)) is not None:
        assert j < i
        path.append(j)
        i = j
    return path


def select(a, i, k, grade):
    global MICRO
    a = trim(a, i*W + k + 1)
    j, p = main_edge(a, i, k)
    old = a[-1]
    assert grade <= old[j][0]
    goal = old[:j] + ((grade, old[j][1]),)
    if CHECK:
        a = a[:-1] + (old[:j+1],)
        for h in sorted({old[j][0], old[j][0]-1, old[j][0]-2, grade+1}, reverse=True):
            if h <= grade:
                continue
            a = a[:-1] + (old[:j] + ((h, old[j][1]),),)
            b = limit(a, 1)
            assert b[len(a)-1][:j+1] == old[:j] + ((h-1, old[j][1]),)
            a = a[:-1] + (b[len(a)-1][:j+1],)
            MICRO += 1
        assert a[-1] == goal
        return a
    return a[:-1] + (goal,)


def invoke(a, i, k, p, copies=1, grade=0, end=None):
    """Expose p on row k. The last copy can register the full correspondence."""
    assert p in ancestors(a, i, k)
    while parent(a, i, k) != p:
        before = parent(a, i, k)
        a = trim(limit(select(a, i, k, 0), 1), (i+1)*W)
        assert parent(a, i, k) == parent(a, before, k)
    prepared = select(a, i, k, grade)
    b = limit(prepared, copies)
    stop = i + copies*(i-p) if end is None else end+1
    return trim(b, stop*W)


def reserve(a, i, n, spare=0):
    """Allocate n occupied slots plus one new active slot, using one H edge."""
    p = parent(a, i, H)
    assert p is not None
    marks = [i + j*(i-p) for j in range(n+1)]
    b = invoke(a, i, H, p, copies=n+1+spare, end=marks[-1]+spare)
    for index, u in enumerate(marks):
        for k in range(H):
            path = ancestors(b, u, k)
            assert all(v in path for v in marks[:index])
            assert set(ancestors(a, i, k)).issubset(path)
    return b, marks


def replay():
    # H+1 is only needed to manufacture the initial H-chain.
    a = limit(limit(m.seed(6), W), 1)
    a = invoke(a, 1, H+1, 0, copies=3, end=3)
    # One block of allocations: family F(Y) = [[Y]], Z := e,
    # X := [[[Z]]], receiver kF, reader, value f : [[X]], ticket F(X).
    guard = "--plain" not in sys.argv
    inline = "--inline" in sys.argv
    late = "--formal" in sys.argv or inline
    if late:
        # The reader precedes its input and gets the actual receiver as an
        # argument. A rank-2 call restores the reader's high ancestors.
        a, (c, reader, z, b, k, kx, f, ticket, t0) = reserve(a, 3, 8, spare=int(inline))
        if inline:
            # Check access to every saved record, the saved H-chain and inputs.
            for r in range(H+1):
                assert set(ancestors(a, reader, r)) <= set(ancestors(a, t0, r))
            assert len(a) >= (t0+2)*W
            a = trim(a, (t0+1)*W)
        else:
            a = invoke(a, t0, 2, reader, end=t0)
        assert kx in ancestors(a, t0, 1)
        assert ticket in ancestors(a, t0, 0)
        a, (kf, t) = reserve(a, t0, 1)
        assert kx in ancestors(a, kf, 1)
        assert ticket in ancestors(a, kf, 0)
        common = sorted(set(ancestors(a, t, 4)) & set(ancestors(a, ticket, 3)))
        print("formal argument X at", b, "shared", common)
        assert c in common
        if not inline:
            assert max(common) < b
            assert f not in ancestors(a, t, 2)
    elif guard:
        a, (c, z, b, kf, reader, f, ticket, t) = reserve(a, 3, 7)
    else:
        a, (c, z, b, f, ticket, kf, t) = reserve(a, 3, 6)
        reader = None
    assert z == b-1
    if guard and not late:
        # Save f out of the reader's reach. Only its rank-0 ticket gets in.
        a = invoke(a, t, 1, reader, end=t)
        assert f not in ancestors(a, t, 2)
        assert ticket in ancestors(a, t, 0)
    assert c in ancestors(a, ticket, 4)
    assert f in ancestors(a, ticket, 2)
    assert b in ancestors(a, f, 5)
    assert kf in ancestors(a, t, 3)
    if inline or ("--later" in sys.argv and not late):
        anchors = sorted(set(ancestors(a, t, 4)) & set(ancestors(a, ticket, 3)))
        anchors = [p for p in anchors if p > b]
        print("shared anchors above X:", anchors)
        c1 = anchors[0]
        q = lambda i: i if i < c1 else i+t-c1
        active = q(ticket)
        a = invoke(a, t, 4, c1, grade=2, end=active)
        assert kf in ancestors(a, active, 3)
        assert q(f) in ancestors(a, active, 2)
        assert b in ancestors(a, q(f), 5)
        a = invoke(a, active, 3, kf, end=active)
        if not late:
            a, (k, kx, active) = reserve(a, active, 2)
        else:
            assert kx in ancestors(a, active, 1)
            assert ticket in ancestors(a, active, 0)
        a = invoke(a, active, 2, q(f), end=active)
        a, (v, token, active) = reserve(a, active, 2)
        assert b in ancestors(a, token, 5)
        assert v in ancestors(a, token, 3)
        a = invoke(a, active, 1, kx, end=active)
        assert b in ancestors(a, active, 5)
        assert k in ancestors(a, active, 4)
        assert token in ancestors(a, active, 0)
        tr = active - b
        out = invoke(a, active, 5, b, end=token+tr)
        assert v+tr in ancestors(out, token+tr, 3)
        assert k in ancestors(out, token+tr, 4)
        done = invoke(out, token+tr, 4, k, end=token+tr)
        assert v+tr in ancestors(done, token+tr, 3)
        print("pivot", c1, "retains X =", b, "new token", token, "opened at", token+tr,
              "payload", v+tr, "reached receiver", k)
        return done
    delta = t-c
    u = b + delta
    moved_f = f + delta
    active = ticket + delta
    # Open F(X) and register the simultaneous shift at *all* slots of X.
    a = invoke(a, t, 4, c, grade=2, end=active)
    for k in range(W):
        w = tuple((j, j+delta*W) for j in range(c*W, b*W+k+1))
        assert a[u*W+k][-1] == (1, w)
    assert kf in ancestors(a, active, 3)
    assert moved_f in ancestors(a, active, 2)
    # kF receives f. Its body creates the real receiver and a callback.
    a = invoke(a, active, 3, kf, end=active)
    if not late:
        a, (k, kx, active) = reserve(a, active, 2)
    assert kx in ancestors(a, active, 1)
    if late:
        assert ticket in ancestors(a, active, 0)
    assert b in ancestors(a, kx, 5)
    assert k in ancestors(a, kx, 4)
    assert moved_f in ancestors(a, active, 2)
    # f gets kX. Only NOW does it construct the payload and seal it.
    a = invoke(a, active, 2, moved_f, end=active)
    a, (v, token, active) = reserve(a, active, 2)
    assert u in ancestors(a, token, 5)
    assert v in ancestors(a, token, 3)
    assert kx in ancestors(a, active, 1)
    assert b not in ancestors(a, token, 5)
    # kX sees its original X and the token owned by the moved X.
    a = invoke(a, active, 1, kx, end=active)
    assert b in ancestors(a, active, 5)
    assert k in ancestors(a, active, 4)
    assert token in ancestors(a, active, 0)
    assert b < k < active
    print("F Z X kF reader f F(X) t =", c, z, b, kf, reader, f, ticket, t)
    print("moved-X k kX payload token T =", u, k, kx, v, token, active)
    print("marker row of token:", ancestors(a, token, 5))
    print("marker row of reader:", ancestors(a, active, 5))
    # Try the ordinary opening. Its transported W has a real, unfillable gap.
    d = active - b
    y = u + d
    out = invoke(a, active, 5, b, end=token+d)
    assert v+d in ancestors(out, token+d, 3)
    assert k not in ancestors(out, token+d, 4)
    for j in range(W):
        w = tuple((s, s+delta*W) for s in range(c*W, b*W+j+1))
        shift = lambda p: p if p < b*W else p+d*W
        transported = tuple((shift(l), shift(r)) for l, r in w)
        assert (1, transported) in out[y*W+j]
        assert transported[(b-c)*W-1] == (b*W-1, y*W-1)
        assert transported[(b-c)*W] == (active*W, y*W)
    print("at physical slot", y*W, "tight pairs:",
          (b*W-1, y*W-1), (active*W, y*W), "missing caller", k*W)
    return out


def pi_case():
    """F(Y) := forall G. (G(Y) -> Y). This uses the restricted grammar."""
    inline = "--inline" in sys.argv
    a = limit(limit(m.seed(6), W), 1)
    a = invoke(a, 1, H+1, 0, copies=3, end=3)
    a, (c, reader, z, b, k, kx, f, ticket, t0) = reserve(a, 3, 8, spare=int(inline))
    assert b-1 == z
    if inline:
        for r in range(H+1):
            assert set(ancestors(a, reader, r)) <= set(ancestors(a, t0, r))
        assert len(a) >= (t0+2)*W
        a = trim(a, (t0+1)*W)
    else:
        a = invoke(a, t0, 2, reader, end=t0)
    assert kx in ancestors(a, t0, 1)
    assert ticket in ancestors(a, t0, 0)
    a, (ka, kf, t) = reserve(a, t0, 2)
    assert kx in ancestors(a, ka, 1) and ticket in ancestors(a, ka, 0)
    assert ka in ancestors(a, kf, 3) and kf in ancestors(a, t, 5)
    assert c in ancestors(a, ticket, 6) and f in ancestors(a, ticket, 4)
    common = sorted(set(ancestors(a, t, 6)) & set(ancestors(a, ticket, 5)))
    print("F read Z X k kX f F(X) kA kF t =", c, reader, z, b, k, kx, f, ticket, ka, kf, t)
    print("common:", common, "f immediately available:", f in ancestors(a, t, 4))
    if inline:
        p = min(x for x in common if x > b)
    else:
        assert c in common and max(common) < b and f not in ancestors(a, t, 4)
        p = c
    shift = t-p
    q = lambda x: x if x < p else x+shift
    qb = q(b)
    active = q(ticket)
    a = invoke(a, t, 6, p, grade=2, end=active)
    assert q(f) in ancestors(a, active, 4) and kf in ancestors(a, active, 5)
    a = invoke(a, active, 5, kf, end=active)
    assert ka in ancestors(a, active, 3)
    # Instantiate the formal G by F itself and pass kA. The body returns
    # its closure g : G(X) -> X without needing a G declaration.
    a = invoke(a, active, 4, q(f), end=active)
    a, (g, active) = reserve(a, active, 1)
    assert qb in ancestors(a, g, 7)
    assert ka in ancestors(a, active, 3)
    a = invoke(a, active, 3, ka, end=active)
    assert ticket in ancestors(a, active, 0)
    assert kx in ancestors(a, active, 1)
    assert g in ancestors(a, active, 2)
    a = invoke(a, active, 2, g, end=active)
    a, (v, token, active) = reserve(a, active, 2)
    assert qb in ancestors(a, token, 7)
    assert v in ancestors(a, token, 5)
    assert kx in ancestors(a, active, 1)
    a = invoke(a, active, 1, kx, end=active)
    print("pivot moved-X g v token T =", p, qb, g, v, token, active)
    assert token in ancestors(a, active, 0)
    assert k in ancestors(a, active, 6) and b in ancestors(a, active, 7)
    assert (b in ancestors(a, token, 7)) == inline
    d = active - b
    y = qb + d
    out = invoke(a, active, 7, b, end=token+d)
    assert v+d in ancestors(out, token+d, 5)
    assert (k in ancestors(out, token+d, 6)) == inline
    if inline:
        print("both references delivered:", v+d, k, "at", token+d)
    else:
        for j in range(W):
            move = lambda x: x if x < b*W else x+d*W
            graph = tuple((move(s), move(s+shift*W)) for s in range(c*W, b*W+j+1))
            assert (1, graph) in out[y*W+j]
            assert graph[(b-c)*W-1:(b-c)*W+1] == ((b*W-1, y*W-1), (active*W, y*W))
        print("gap:", (b*W-1, y*W-1), (active*W, y*W), "K:", k*W)
    return out


if __name__ == "__main__":
    result = pi_case() if "--pi" in sys.argv else replay()
    print("peak cols/pairs", PEAK, "calls", STEPS, "microsteps", MICRO,
          "final width", len(result), "grade check", CHECK)

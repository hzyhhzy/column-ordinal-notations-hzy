"""The fixed A[1] realizes T_(b,n) with bounded depth of earlier pieces."""
from __future__ import annotations
from random import Random
from check import moves, prepare
from check_y import START, boot, expose, invariant, linked, round_y, rows, stats, step


def start(b, n, k):
    assert b >= 2 and n >= 1 and k >= 0
    G = step(START, 1)
    G = step(expose(G, 13, 0), 1)[:15]
    G = step(G, k + 1)
    D = [11 + 3*j for j in range(k + 2)]
    assert G[D[-1]][0][1] == D[-2]
    a = D[-1]+2
    G = step(expose(G, 7, 2), 1)[:a+4]
    assert G[a] == ((a-1, D[-1]), None)
    G = step(G, 1)
    G = step(expose(G, a+2, 0), 1)[:len(G)]
    span = len(G)-1-a
    G = step(G, b+n)
    g = a + span*b
    f = [None]*b + [g-span] + [g+span*j for j in range(1,n+1)]
    Q = [None]*b + [v+1 for v in f[b:]]
    bank = {g: (1,g+1,g+2,g+3)}
    G = G[:Q[-1]+1]
    M = boot(b,n)[0]
    state = M, G, f, Q, bank, b
    # At depth zero the rightmost anchor D_(k+1) is still available.
    donors = D[1:]
    invariant(*state, donors=donors)
    assert linked(G, donors[-1], g+3, 1)
    assert not linked(G, f[b], g+3, 1)
    return state, donors


def active_signature(state):
    M,G,f,Q,bank,b = state
    active = sorted(bank)
    indices = sorted(active+f[b:])
    # Positions of roots and representatives, real control rows, and weights.
    return (M,
        [(indices.index(g),len(G[g][0]),bank[g][0]) for g in active],
        [[(q,indices.index(g) if g in active else None,r)
          for q,g,r in rows(G,x,bank)] for x in f[b:]])


def transition(S, R, D, script, keep=None):
    assert active_signature(S) == active_signature(R)
    S = round_y(S,script,keep,donors=D)
    R = round_y(R,script,keep)
    assert active_signature(S) == active_signature(R)
    stats['common_transitions'] += 1
    return S,R


def run():
    for b in range(2,8):
        for n in range(1,5):
            S,D = start(b,n,0)
            R = boot(b,n)
            for move in moves(S[0]):
                transition(S,R,D,[move])
    for k in (1,2):
        for c in (2,3,4):
            S,D = start(2,3,k)
            S,R = transition(S,boot(2,3),D,[(2,4,1),(5,6,2)])
            try:
                S,R = transition(S,R,D,[(c,7,0),(13-c,14-c,c)])
            except ValueError as e:
                assert k == 1 and c < 4 and "budget" in str(e)
                stats['refusals'] += 1
            else:
                assert k > 1 or c == 4
    rng = Random(172934)
    for _ in range(50):
        b,n = rng.randint(2,5),rng.randint(2,4)
        S,D = start(b,n,6)
        R = boot(b,n)
        for _ in range(3):
            M = S[0]
            if not list(moves(M)) or len(S[1]) > 1000:
                break
            script = []
            for _ in range(rng.randint(1,2)):
                m = rng.choice(list(moves(M)))
                script.append(m)
                M,_ = prepare(M,*m)
            S,R = transition(S,R,D,script,rng.randint(b+1,len(M)-1))
    assert stats['refusals'] == 2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    run()
    print(dict(stats))

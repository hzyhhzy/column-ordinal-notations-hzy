"""A reduced critical event for A, checked on a fully explicit history."""
from __future__ import annotations
from check_y import START, step, linked
from fan import family, trace, blocked, tip
from event import project
from single_live import costly


def owner(G,g,y):
    h=len(G[g][0])
    if G[y][1]==g or not linked(G,g,y,h):
        return False
    while y>g:
        if tip(G,y) and G[y][1]==g:
            return True
        if not G[y][0]:
            return False
        y=G[y][0][0]
    return False


def critical(G,L):
    if not blocked(G,L):
        return False
    g=G[G[-1][0][0]][1]
    return any(owner(G,g,y) for y in range(g+1,len(G)-1))


def advance(G,L,n):
    return step(G,n),trace(G,L,n)


def expose(G,L,p):
    for _ in range(100):
        if G[-1]==(p,None):
            return G,L
        length=len(G)
        G,L=advance(G,L,1)
        G,L=G[:length],L[:length]
    raise AssertionError("No same-width exposure")


def one(G,L,n,at=None):
    A,B=advance(G,L,n)
    if at is not None:
        assert len(A)>at
        A,B=A[:at+1],B[:at+1]
    return A,B


def path():
    G=step(START,0)
    L=family(G)
    for n in (1,0,1):
        G,L=one(G,L,n)
    G,L=expose(G,L,(10,3))
    G,L=one(G,L,1,11)
    G,L=one(G,L,1)
    assert costly(G,L) and not critical(G,L)
    G,L=one(G,L,1,11)
    G,L=one(G,L,1,11)
    assert G[-1][1]==7 and G[-1][0][0]==8
    G,L=one(G,L,1,12)
    assert G[11][0]==(8,7,7) and G[12][1]==11
    G,L=one(G,L,1)
    G,L=expose(G,L,(11,3))
    G,L=one(G,L,1,12)
    assert G[-1][0]==(11,)
    G,L=one(G,L,1,12)
    G,L=expose(G,L,(8,3))
    G,L=one(G,L,1,12)
    assert G[-1][0]==(8,)
    G,L=one(G,L,1,14)
    assert G[-1]==((13,3),None)
    assert not costly(G,L) and critical(G,L)
    assert owner(G,7,11)
    F,_,_=project(G,L,8)
    A,B=one(G,L,1)
    K,_,_=project(A,B,12)
    assert len(F)==1 and len(K)>1
    print('Before, 0-based',G)
    print('Sizes of the earlier and later projection:',len(F),len(K))
    # Keep a nontrivial part of the newly closed child when exposing
    # the next high second tip, with the earlier owner still charged.
    A,B=A[:19],B[:19]
    assert A[-1]==((14,14),None)
    for n in (1,1,1):
        A,B=one(A,B,n,18)
    assert A[-1]==((12,7,7),7)
    assert owner(A,7,11)
    after,H=one(A,B,1)
    M,_,_=project(after,H,12)
    assert len(M)==5
    print('Size still present after true activation:',len(M))
    return G,L


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    path()

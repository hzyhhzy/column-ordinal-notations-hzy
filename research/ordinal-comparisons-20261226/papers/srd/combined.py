"""Simultaneously witness an arbitrarily large distance and failure of (*-avoidance)."""
from grade import begin,advance,truncate,verify,expose,ancestors,owners,second,hurdle


def witness(m,keep_full=True):
    assert m>=2
    S=truncate(advance(begin(0),1),12)
    assert S[0][10]==((9,3),None)
    S=expose(S,(9,))
    S=truncate(advance(S,1),12)
    assert second(S[0],11)
    S=advance(S,m)
    y=7+4*m
    x=y-4
    S=truncate(S,y+1)
    for p in range(m+1,2,-1):
        S=expose(S,(x+1,)+(x,)*p)
        S=truncate(advance(S,1),y+1+int(p==3))
        verify(S)
        assert S[2][x][y]>=m+3-p
    S=expose(S,(8,))
    S=truncate(advance(S,1),y+4)
    u,v,t=y+1,y+2,y+3
    assert S[0][t]==((v,3),None)
    S=advance(S,1)
    # Preserve the copy of the old prefix from R through y.
    w=y+1+(t-3) if keep_full else t+1
    S=truncate(S,w+1)
    S=expose(S,(v,))
    S=truncate(advance(S,1),w+1)
    G,L,D=S
    assert second(G,w) and G[w][0][0]==u and G[w][1]==7
    assert G[y][0][2]==x and 7 in owners(G,y) and D[x][y]>=m
    assert G[9][1]==7 and G[10]==((9,3),None)
    assert not any(G[z][0][0]==9 for z in range(11,len(G)))
    assert G[t]==((v,),None)
    for j in range(t+1,w):
        assert t in ancestors(G,j,0)
    assert hurdle(S)>=m
    # Projection on U=8 is a single blank root. Projection on u after
    # deleting the final blank root is v plus [t,w).
    verify(S)
    return m,D[x][y],1,1+w-t


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    for m in range(2,7):
        print(witness(m))

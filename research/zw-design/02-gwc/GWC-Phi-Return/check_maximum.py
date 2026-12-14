"""Independent certificates for the Φ-interval rule and prefix construction."""
import sys
from random import Random
from time import monotonic
from gwc_phi import expand, counts
from check_lift import cap, equal
from phi_index import diagonal, maximum, enclosing, boundaries, change


def sample(N, seed=33016):
    """Bounded actual walks. Yield the word and the whole boundary certificate
    obtained by following exactly the same expansions one level higher.
    """
    rng = Random(seed)
    tested = 0
    stop = monotonic()+140
    while tested<N:
        if monotonic()>stop:
            raise RuntimeError("test time limit")
        d = rng.randint(2,5)
        r = rng.randint(1,4)
        mode = rng.randrange(5)
        m = (2,3,3,rng.randint(4,6),rng.randint(6,10))[mode]
        F = diagonal(m,d,r)
        W = diagonal(m+1,d,r)
        for t in range(50):
            if not F or tested>=N or len(F)>66 or not cap(F,4) or not cap(W,3):
                break
            n = rng.choice([0,0,1,1,2,2,3,4])
            if mode==0 and t==0:
                n = rng.randint(2,16)
            if mode in (1,2) and t<2:
                n = 1 if t==0 else rng.randint(2,8)
            x = F[-1]
            if not x.a and x.wires:
                n = rng.choice([1,1,1,2])
            G = expand(F,n,compact=True)
            if len(G)>180:
                break
            if not n or not x.rows:
                # Use zero steps until the last controller is the shortest
                # length covering G, then use the first child to trim it.
                if G:
                    U = W
                    while len(U)>1 and len(U[-2].a)>=len(G):
                        U = expand(U,0,compact=True)
                    if len(U[-1].a)>len(G):
                        # Skip internal first steps in one go. These emit
                        # no new column. The other checks reconstruct from G.
                        U = enclosing(G,[len(z.a) for z in U[:-1]]+[len(G)],d,r)
                else:
                    U = diagonal(1,d,r)
            else:
                U = expand(W,n+int(not x.a),compact=True)
            yield d,r,F,W,n,G,U
            F,W = G,U
            tested += 1


def check(N):
    k = exact = equal_one = ignored = inside = terminals = thick = gaps = repeated = 0
    max_ratio = 0
    max_e = None
    for d,r,F,W,n,G,U in sample(N):
        k += 1
        ids = [len(x.a) for x in W]
        ids2 = [len(x.a) for x in U]
        x = F[-1]
        terminals += bool(x.wires and not x.a)
        thick += any(z.wires for z in F)
        w = (len(G)+1-len(F))//n if n and x.rows else 0
        assert ids2 == change(ids,F,n,w)
        assert equal(W,enclosing(F,ids,d,r)) and equal(G,U[-1].a)
        new = boundaries(F,d,r,compact=True)
        assert ids==new,(d,r,counts(F),ids,new)
        assert ids==sorted(ids) and ids[0]==0 and ids[-1]==len(F)
        gaps += any(a+1<b for a,b in zip(ids,ids[1:]))
        repeated += len(set(ids))!=len(ids)
        depth=[]
        for j,z in enumerate(F):
            if j<4:
                assert not z.wires
            depth.append(depth[z.rows[0]]+1+bool(z.wires) if z.rows else 0)
        from bisect import bisect_right
        assert all(bisect_right(ids,i)+g <= 1+2*i+max(0,i-3)
                   for i,g in enumerate(depth))
        if len(ids)/len(F)>max_ratio:
            max_ratio = len(ids)/len(F)
            max_e = counts(F),ids
        P,hit = maximum(F)
        if hit:
            exact += 1
            assert equal(F,enclosing(P,boundaries(P,d,r,compact=True),d,r))
        if G:
            Q,hit2 = maximum(G)
            if not hit:
                ignored += 1
                assert equal(P,Q)
            elif not P[-1].rows:
                inside += 1
                assert equal(Q,P[:-1])
            elif n:
                expected = expand(P,n-int(not P[-1].a),compact=True)
                assert equal(Q,expected)
                if n>=2 or P[-1].a:
                    assert hit2
                else:
                    equal_one += int(not hit2)
        if k%29==0:
            assert boundaries(W,d,r,compact=True)==list(range(len(W)+1))
            assert boundaries(W[:-1],d,r,compact=True)==list(range(len(W)))
    print(dict(steps=k,record=exact,first_tie=equal_one,plain=ignored,
               successor=inside,terminal=terminals,has_wire=thick,
               gaps=gaps,ties=repeated,longest_relative=max_ratio))
    print("ratio witness",max_e)
    assert k==N and min(exact,equal_one,ignored,inside,thick,terminals,gaps,repeated)


def sharp(top):
    for m in range(1,top+1):
        if m<=4:
            D = expand(diagonal(2),m-1)
        else:
            D = expand(expand(expand(diagonal(3),1),2),m-3)
        assert len(D)==m
        assert boundaries(D)==list(range(m+1))
        F = D[:-1]+diagonal(1)
        ids = boundaries(F)
        assert len(ids)==2*m+max(0,m-4)
        assert ids==list(range(m))+[m-1]*(len(ids)-m-1)+[m]
    print("largest sizes attained, widths 1 through",top)


if __name__=='__main__':
    sharp(64)
    check(int(sys.argv[1]) if len(sys.argv)>1 else 15000)

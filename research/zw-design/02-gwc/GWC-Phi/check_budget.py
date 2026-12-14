"""Local checks for 固定指标 and the P+2 path. Does not compute a large SGH."""
from random import Random
from time import monotonic
from gwc_phi import Col, counts, expand, offers, restore, via
from phi_index import diagonal
from check_lift import cap, equal
from check_maximum import sample


def successor_path(d,r):
    """From A through P, explicitly reach the physical word P+2."""
    A = via(d+2,r+1)
    P = expand(expand(A,3),1)
    Q = expand(expand(A,3),2)
    assert equal(Q[:-1],P) and counts(Q)[-1]==12

    def lower(B,u):
        w = len(B)
        for a in range(counts(B)[-1],u,-1):
            B = expand(B,1)
            for _ in range(len(B)-w):
                B = expand(B,0)
            assert len(B)==w and counts(B)[-1]==a-1
        return B

    U = lower(Q,2)
    assert U[-1].rows==(0,)
    V = expand(U,1)
    assert counts(V)==counts(P)*2
    for _ in range(len(P)-2):
        V = expand(V,0)
    assert equal(lower(V,1),P+(Col(),Col()))


def trace(F,b,adapt,limit=200):
    roots = steps = active = flat = 0
    while F:
        if steps>=limit or not cap(F,4):
            return None
        x=F[-1]
        n=b-int(adapt and not x.a)
        prev=len(F)
        F=expand(F,n,compact=True)
        active+=bool(x.a)
        steps+=1
        roots+=not x.rows
        flat=flat+1 if len(F)==prev else 0
        assert flat<=3
    assert active<=roots and steps<=8*roots
    return roots


# For positive base B, work with exact small numbers and residues above 96.
# For every prime power p^e dividing M, the unit period divides M, and
# B^x vanishes mod p^e for p|B and x>=96. This works through nested powers.
M = 2**26 * 3**11 * 5**5 * 7**3 * 11**3 * 13**3 * 17**2 * 19**2
Z = 96
def red(z):
    return z if z<Z else Z+(z-Z)%M


def power(B,e):
    if e<Z:
        return red(B**e)
    return red(pow(B,e,M)+M)


def atom(F,x):
    """Arbitrary positive values for unchanged frozen records; copies agree."""
    if not x.r:
        return 1
    keys=[]
    for t,s,f in x.wires:
        y=F[t]
        keys.append((s,f,counts(y.a),y.slots))
    return 2+hash((x.d,x.r,counts(x.a),x.slots,tuple(sorted(keys))))%83


def read(F,B,override=None):
    kids=[0]*len(F)
    total=0
    for i in range(len(F)-1,-1,-1):
        x=F[i]
        w=override if i==len(F)-1 and override is not None else atom(F,x)
        v=red(w*power(B,kids[i]))
        if not x.rows:
            total+=v
        else:
            p,=x.rows
            kids[p]=red(kids[p]+v)
    return red(total)


def identity(F,b,adapt):
    c=b-int(adapt)
    x=F[-1]
    n=b if x.a else c
    G=expand(F,n,compact=True)
    override=None
    B=c+1
    if x.a:
        # The new subchain obeys parent order. Independently check the
        # exact innermost clock selected from the old controller.
        w=0
        for j in range(len(G)-1,len(F)-2,-1):
            y=G[j]
            assert y.rows==((j-1,) if j>=len(F) else x.rows)
            w=red(atom(G,y)*power(B,w))
        override=w
        k=b-int(not x.a[-1].a)
        nxt=expand(x.a,k,compact=True)
        assert equal(nxt,G[-1].a)
    elif x.wires:
        w=sum(atom(F,restore(F,x,*z,compact=True)) for z in offers(F,x))
        override=red(c*power(B,w))
    assert read(F,B,override)==red(read(G,B)+int(not x.rows))


def check(N):
    rng=Random(521)
    seen=clocks=plain=terminals=roots=0
    end=monotonic()+100
    for i in range(2,11):
        for r in (1,2,5,12):
            successor_path(i,r)
    assert trace(diagonal(2),2,False)==27
    assert trace(diagonal(2),2,True)==4
    for d,r,F,W,_,_,_ in sample(N,6419):
        if monotonic()>end:
            raise RuntimeError("test time limit")
        b=rng.randint(2,4)
        for flag in (True,False):
            identity(F,b,flag)
        seen+=1
        x=F[-1]
        clocks+=int(bool(x.a))
        plain+=int(bool(x.rows and not x.r))
        terminals+=int(bool(x.wires and not x.a))
        roots+=int(not x.rows)
    print(dict(forests=seen,identities=2*seen,active=clocks,ordinary=plain,
               terminals=terminals,roots=roots,bounded_paths=36))
    assert seen==N and min(clocks,plain,terminals,roots)>0


if __name__=='__main__':
    check(9000)

"""Both embeddings below A = 1,2,4.  Exponential widths, for small examples.
No generation of expressions outside the standard domains. The top of each
interval is A. Positive row numbers start at 1. Columns start at 0.
"""
from dataclasses import dataclass, field
from time import monotonic
from mcs import key, fs as binary
from mcs_fan import fs as fan

A = ((), ((0, ((0, 1),)),), ((1, ((1, 2),)),))


def parent(x, j, r):
    assert 0 < r <= len(x[j])
    h, ((p,v),) = x[j][r-1]
    assert h == 0 and v == j
    return p


def choose(x, a, fs):
    """Minimal child weakly above a. Assumes a < x is reachable."""
    for k in range(len(a)+2):
        y = fs(x, k)
        if key(y) >= key(a):
            return k, y
    raise ValueError("Not in the claimed source interval")


@dataclass
class Budget:
    deadline: float = field(default_factory=lambda:monotonic()+10.0)
    steps: int = 50000
    width: int = 480
    letters: int = 65000

    def spend(self, w=0, size=0):
        if (self.steps <= 0 or monotonic() > self.deadline
                or w > self.width or size > self.letters):
            raise RuntimeError("bounded demonstration limit")
        self.steps -= 1


def translate(a, *, reverse=False, budget=None, trace=None, verify=False):
    """Old -> fan by default. reverse=True for fan -> old.
    Returns the reached native expression. trace accumulates target FS indices.
    Optional limits bound only this finite demonstration.
    """
    if budget is None:
        budget = Budget()
    budget.spend(len(a),sum(map(len,a)))
    if not a or a==A or key(a)<=key(A[:-1]):
        if trace is not None and a!=A:
            x=A
            while x!=a:
                budget.spend()
                b,x=choose(x,a,binary)
                trace.append(b)
        return a
    assert key(a)<key(A)
    src,dst = (fan,binary) if reverse else (binary,fan)
    n,x = choose(A,a,src)
    assert n>=1
    if reverse:
        q=list(range(n,2*n+2))
        row=lambda r:r
    else:
        if n>budget.width.bit_length():
            raise RuntimeError("exponential address limit")
        q=[0]+[1<<r for r in range(n+1)]
        row=lambda r:1<<(r-1)
    k=q[-1]-1
    budget.spend(k+2,1+k*(k+1)//2)
    y=dst(A,k)
    if trace is not None:
        trace.append(k)

    def crop(w):
        nonlocal y
        assert 0<=w<=len(y)
        if trace is not None:
            trace.extend([0]*(len(y)-w))
        y=y[:w]

    def local():
        nonlocal y
        w=len(y)
        budget.spend(2*w,sum(map(len,y))*2)
        if trace is not None:
            trace.append(1)
        y=dst(y,1)
        crop(w)

    def covering():
        assert len(x)==len(q) and q[-1]==len(y)-1
        for j,w in enumerate(x):
            for r in range(1,len(w)+1):
                u=q[j]
                v=q[parent(x,j,r)]
                assert v<u
                while v<u:
                    u=parent(y,u,row(r))
                assert u==v

    while True:
        if verify:
            covering()
        if x==a:
            return y
        budget.spend()
        b,z=choose(x,a,src)
        if not b:
            q.pop()
            crop(q[-1]+1 if q else 0)
        else:
            j=len(x)-1
            h=len(x[j])
            p=parent(x,j,h)
            P,J=q[p],q[j]
            r=row(h)
            while len(y[-1])!=r or parent(y,J,r)!=P:
                assert len(y[-1])>=r
                local()
            D=J-P
            newq=q[:j]+[u+t*D for t in range(1,b+1) for u in q[p:j]]
            budget.spend(J+b*D,sum(map(len,y))*(b+1))
            if trace is not None:
                trace.append(b)
            y=dst(y,b)
            q=newq
            crop(q[-1]+1)
        x=z

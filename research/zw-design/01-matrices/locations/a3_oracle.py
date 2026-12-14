"""Bounded cross-check of a3_control against the published WBM-C expander.
Run next to a3_control.py. An optional CLI argument is the directory
containing the repository's wbm_c.py. No large descent is attempted.
"""
from pathlib import Path
import sys
from time import monotonic
import a3_control as abstract

def source():
    if len(sys.argv) > 1:
        return Path(sys.argv[1])
    for base in Path(__file__).resolve().parents:
        for folder in ('column-wbm', 'ordinal-notations', ''):
            test = base / folder / 'notations' / 'WBM-C'
            if (test / 'wbm_c.py').is_file():
                return test
    raise FileNotFoundError("Pass the path to the WBM-C directory")

sys.path.insert(0,str(source()))
import wbm_c as concrete


def check(m, *, seconds=12, max_states=3500, max_edges=30000, width_limit=5000):
    seed = concrete.from_counts((1,3,4,8))
    pending = [(abstract.initial(m), concrete.expand(seed,m))]
    visited = {pending[0][0]}
    deadline = monotonic()+seconds
    edges = 0
    while pending:
        S, A = pending.pop()
        if monotonic()>deadline or len(visited)>max_states or edges>max_edges:
            raise TimeoutError((m,len(visited),edges))
        x = len(A)-1
        row = list(abstract.returns(S))
        expected = [(t,frozenset((r,u,0 if v==x else v) for r,v,u in M),
                     0 if z==x else z) for t,M,z in concrete.returns(A)]
        if expected != row:
            raise AssertionError((m,S,expected,row))
        if not row:
            continue
        # The first copy starts at x. Omit the interior between x and a
        # chosen return y when storing the next witness. Its a,b closure
        # does not depend on any omitted record. Rename only y to x+1.
        y = 2*x-A[-1].p[-1]
        if y+len(row)>width_limit:
            raise TimeoutError('width limit')
        B = concrete.expand(A,1)
        assert len(B)==y+len(row)
        for j,R in enumerate(row):
            edges+=1
            child=abstract.advance(S,R)
            if child in visited:
                continue
            visited.add(child)
            col=B[y+j]
            assert col.a==x and col.b==R[0] and col.q==2
            wires=tuple((r,u,x+1 if v==y+j else v) for r,u,v in col.m)
            assert all(u<=x and v<=x+1 for r,u,v in wires)
            pending.append((child,B[:x+1]+(col._replace(m=wires),)))
    return m,len(visited),edges


if __name__=='__main__':
    for m in range(6):
        print(check(m))

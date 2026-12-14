"""Compare parent arrays, not only digits, with the WBM-C distribution."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys
from time import monotonic
from gwc_phi import Col, counts, expand, via
from check_lift import lift

limit = monotonic()+150
w = int(sys.argv[2]) if len(sys.argv)>2 else 7
if w<2 or w>8:
    raise ValueError('width 2 to 8')
src = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[2]/'01-matrices/WBM-CNF/wbm_c.py'
spec=spec_from_file_location("wbm_c",src)
wb=module_from_spec(spec)
spec.loader.exec_module(wb)


def parent(A):
    b=0
    result=[]
    for i,t in enumerate(A):
        if not t.p:
            b=i
        result.append(Col(rows=tuple(b+j for j in t.p)))
    return tuple(result)


def main():
    left = wb.expand(wb.seed(3),w-1)
    right = via(3,w-1)
    P = via(3)
    states = children = seams = 0
    while left and states<100000 and monotonic()<limit:
        assert parent(left)==right
        assert wb.counts(left)==counts(right)
        states+=1
        x = lift(P,right)
        for j in (0,1,2,3,6):
            c = wb.expand(left,j)
            d = expand(right,j)
            assert parent(c)==d
            assert wb.counts(c)==counts(d)
            children+=1
            if right[-1].rows:
                assert expand(x,j)==lift(P,d)
                seams+=1
        n=w+1-len(left)
        left=wb.expand(left,n)[:w]
        right=expand(right,n)[:w]
    print(dict(max_width=w,states=states,children=children,lifts=seams))
    assert left==right==()
    for j in (1,2,5,10,65,101):
        for q in (0,1,2,7):
            left=wb.expand(wb.expand(wb.seed(3),j),q)
            right=via(3,j,q)
            assert parent(left)==right and wb.counts(left)==counts(right)


if __name__=='__main__':
    main()

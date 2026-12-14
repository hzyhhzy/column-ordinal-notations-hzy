"""Force marked cuts with shared slots at arbitrary d and r."""
from gwc_e import Col, counts, chosen, expand
from check_product import pack
from rule import expand as compact


def path(d, r, m=14):
    # Capture an older target and an argument. Use the last argument's cut.
    return ([d+2,2*r+1,m+1,2,2,2]+[1]*(m-12)+[2,2]+[1]*4+
            [2,1,1]+[1]*(m-13)+[2,2]+[1]*7+[2,1])


def cases():
    for d in (2,3,5,11):
        for r in (1,2,3,6):
            for m in (14,16,19,29):
                yield d,r,m


def test():
    e = 0
    for d,r,m in cases():
        ns = path(d,r,m)
        A = B = None
        for n in ns:
            A, B = expand(A,n),compact(B,n)
            assert B==pack(A)
        i=len(A)-1
        while A[i].m>0:
            i-=1
        H=A[i:]
        x = H[-1]
        assert x.m==1 and x.hold
        k,s,f = chosen(H,x)
        assert s==r+2 and x.wires[k][1]==r+1
        assert k==4 and H[x.wires[k][0]].m==m-2
        assert f==tuple(-1 if (a+1)%d==0 else a for a in range(2*d))
        for n in (1,2,4):
            C = expand(A,n)
            assert pack(C)==compact(B,n)
            assert C[-1].m==m-2
            assert counts(C)[len(A)-1]==counts(A)[-1]-1
            assert any(w[1]==s-1 for w in C[-1].wires)
            e+=1
    print('genuine cut cases',e)


if __name__=='__main__':
    test()

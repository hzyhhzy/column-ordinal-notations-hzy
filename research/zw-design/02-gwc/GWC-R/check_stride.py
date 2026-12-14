"""Witness for the internal stride in GWC-R. Traces actual standard words."""
from check_r import head, via
from gwc_r import choices, counts, expand, returns


def main():
    A=via(3,3,6,2,2,1,2,1,0,1,0,0,1)
    assert counts(A)==(1,2,4,4,6,7,8,9,9,10,10,12,16,16,19,23,27,30,33,36,38,43)
    H=head(A)
    Z,Y,x=H[5],H[6],H[-1]
    assert (Z.m,Z.slots,Z.wires)==(3,(1,),())
    assert (Y.m,Y.slots,Y.wires)==(2,(1,1),((5,3,(0,)),))
    assert (x.m,x.slots,x.wires)==(3,(1,-1,-1,-1,-1,-1),((6,1,(1,2)),))
    for i in range(1,33):
        B=expand(A,i)
        J=head(B)
        C=J[-1]
        assert counts(B)[-i:]==tuple(range(42,42+i))
        F=list(returns(J,C))
        if i==1:
            assert F==[Y]
            continue
        P=J[-2]
        assert F[:2]==[P,Y] and len(F)==3
        U=F[-1]
        wire=(len(J)-2,0,(2,0,1,3,4,5,6))
        assert U.wires==Y.wires+(wire,)
        G=list(returns(J,U))
        assert len(G)==2 and G[0]==Z
        V=G[-1]
        assert V.slots==(1,)+(-1,)*6 and V.wires==(wire,)
        assert not choices(J,V)
        L=expand(J[:-1]+(V,),8)
        assert not list(returns(L,L[-8]))
        for r in range(1,8):
            assert list(returns(L,L[-8+r]))==[L[-9+r]]
    print('internal stride: 32 steps of n, plus all 8 local checks')


if __name__=='__main__':
    main()

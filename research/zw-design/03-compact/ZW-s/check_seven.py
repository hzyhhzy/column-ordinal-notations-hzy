"""Exercise the two-label construction at the boundary height H=7.
All jumps use unmodified zws.fs, including the necessary [0] steps."""
from time import perf_counter
from zws import fs, key
from stream import decode, image


def active(t,i,f):
    g,V=t
    return bool(V and f[i]==i==len(V[i][2]) and V[i][1]<g)


def main():
    a = None
    history = []
    start = perf_counter()
    sizes = []

    def W(): return a[-1][1]
    def step(n):
        nonlocal a
        if perf_counter()-start>75 or len(history)>12000 or n>100 or (a and len(a)>8000):
            raise TimeoutError
        if a and n and a[-1][0]==2:
            L=len(W())
            count=sum(active(*e) for e in W())
            cells=count*sum(len(f) for _,_,f in W())
            sizes.append((L,count,cells))
            if cells>18000000 or count*L>700000: raise MemoryError(sizes)
        b = fs(a,n)
        assert key(b)<key(a)
        history.append(n)
        a=b

    def jump(j,pivot):
        for _ in range(a[-1][0]-2): step(1)
        t,i,f=W()[j]
        assert i==pivot and active(t,i,f)
        base=len(t[1])
        size=len(W())
        step(1)
        for _ in range(size-1-j): step(0)
        assert a[-1][0]==t[0] and len(W())==base+size
        assert all(u is v for u,v in zip(t[1],W()))
        rows, log = decode(key(a)[1])
        assert len(rows)==len(W())
        for pos in {0,j,base-1,base,base+j,len(rows)-1}:
            slot = rows[pos]
            src,ptr,f0 = W()[pos]
            assert a[slot.wire.origin] is src and slot.wire.pointer==ptr
            assert image(slot,pos,log)==list(f0)
        return base

    step(7)
    step(8)
    step(8)                      # preinstall labels at 5 and 6
    early,root=12,13
    jump(root,6)
    assert a[-1][0]==5
    L=len(W())
    F=L+1                        # F(Y) means Y(0)
    step(6)
    ff,fo=L+3,L+4                # public fold and unfold
    assert W()[F][1]==1
    z=jump(early,5)
    ff+=z
    fo+=z
    assert W()[ff][2][F]==F+z
    L=len(W())
    H=L+2                        # H(0) means true
    B,hf,ho=L+1,L+3,L+4
    A,G,R=range(2*L,2*L+3)
    step(L+4)
    assert W()[H][1]==2

    k=jump(hf,3)
    step(H+2)                    # seal H(0), g=3 just above q=2
    eH=len(W())-1
    assert a[-1][0]==3 and W()[eH][1]==H
    r=jump(k+R,0)
    assert W()[r+eH][2][H]==H
    v=jump(ff,3)                 # substitute later H as argument of F
    Y=v+H
    payload=v+r+eH
    assert W()[payload][2][H]==Y
    step(F+2)                    # seal F(H)
    eF=len(W())-1
    u=jump(v+G,0)
    assert W()[u+eF][2][F]==F+z and W()[u+eF][2][Y]==H
    o=jump(fo,4)
    assert W()[o+u+eF][2][F]==F and W()[o+u+eF][2][Y]==o+H
    s=jump(o+u+eF,F)             # open F(H), realign the input of A
    assert W()[s+o+A][2][H]==Y
    j=jump(s+o+A,0)
    assert W()[j+payload][2][H]==H
    q=jump(ho,4)
    src=jump(q+j+payload,H)      # open H(0)
    assert a[-1][0]==3
    jump(src+q+B,1)
    print("Parameter", [H,Y,H,Y,H], "steps",len(history),"width",len(a))
    print("(slots, active, copied cells)",sizes)
    print("elapsed %.2f s" % (perf_counter()-start))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    main()

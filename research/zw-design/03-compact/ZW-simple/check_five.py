"""Height-5 example. Two label calls, a second-order predicate K(Y)
whose body is 'for every n, Y(n)', and later H defined as always true.
K(H) is opened, the stored command gets a receiver, and H(0) is unpacked.
"""
from time import perf_counter
from zw import fs,key

start=perf_counter()
trace=[]
a=None
sizes=[]


def step(n):
    global a
    if perf_counter()-start>60 or len(trace)>2300:
        raise TimeoutError("macro test limit")
    if a and (len(a)>2700 or len(a[-1][1])>(800 if n else 1620)):
        raise RuntimeError("input size")
    if a and n and a[-1][0]==2:
        lines=W()
        possible=sum(r>0 or (r<0 and f[-r-1]==-r-1) for _,r,f in lines)
        if possible*sum(len(f) for _,_,f in lines)>20000000:
            raise RuntimeError("temporary cell limit")
    assert 0<=n<=120
    b=fs(a,n)
    trace.append(n)
    assert key(b)<key(a)
    a=b


def W():
    return a[-1][1]


def call(j,rank):
    for _ in range(a[-1][0]-2):
        step(1)
    t,r,f=W()[j]
    if rank>0: assert r>=rank
    else: assert rank==r<0 and f[-r-1]==-r-1
    base=len(t[1])
    size=len(W())
    step(1)
    for _ in range(size-j-1):
        step(0)
    assert a[-1][0]==t[0]
    assert len(W())==base+size
    assert all(x is y for x,y in zip(t[1],W()))
    sizes.append((a[-1][0],len(W())))
    return base


if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    step(5)
    step(7)
    call(5,4)
    # Introduce K and the two rank <= 3 commands together.
    L=len(W())
    step(L+3)
    K=L+1
    assert W()[K][1]==-2
    fold,unfold=2*L,2*L+1
    p=call(4,4)
    fold+=p
    unfold+=p
    assert W()[fold][1]==3 and W()[unfold][1]==3
    assert W()[unfold][2][K]==K+p
    # In the earlier label introduce H and then four commands.
    H=len(W())
    step(H+5)
    end,U,D,R=range(2*H,2*H+4)
    assert W()[H][1]==-1
    z=call(fold,3)
    Y=z+H
    assert W()[z+D][1]==2 and W()[z+D][2][H]==Y
    step(K+2)
    assert a[-1][0]==2
    atom=len(W())-1
    g=call(z+R,1)
    atom+=g
    assert W()[atom][2][K]==K+p and W()[atom][2][Y]==H
    # The public opener gets the receiver U as an input of the body D.
    v=call(unfold,2)
    atom+=v
    assert W()[atom][2][K]==K and W()[atom][2][Y]==v+H
    source=call(atom,-K-1)
    u_at_source=source+v+U
    assert a[-1][0]==2 and W()[u_at_source][1]==1
    assert W()[u_at_source][2][H]==Y
    first=call(z+D,2)
    assert W()[first+u_at_source][2][H]==H
    # D receives a numerical input and seals the true instance H(0).
    step(H+2)
    atomH=len(W())-1
    receiver=call(first+u_at_source,1)
    seal=call(receiver+atomH,-H-1)
    assert W()[seal+end][1]==1
    call(seal+end,1)
    print("Passed. Restored height and slot count:",sizes)
    print("actual steps =",len(trace),"width =",len(a))

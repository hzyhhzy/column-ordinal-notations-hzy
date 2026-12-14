"""Create consecutive equal tables in unrestricted multicolumn MCS from P1.

Set trace=[] to also expand every use of the local prefix lemma by native [1]
and [0]. Bounds protect the demonstration only, not the mathematical rule.
"""
from time import monotonic
from mcs_fan import fs, seed
from mcs import show


def build(k, h, r, n, copies=1, trace=None, seconds=5):
    """At each of 'copies' seams, a block of r tables of length k+1
    and grade h occurs n+1 consecutive times. k>=2, h>=0, r,n,copies>=1.
    Return the native final expression and the list of those seam addresses.
    """
    x=h+3
    s=lambda i:x+2*k*i
    t=lambda i:s(i)+k
    J=s(r+n+1)
    D=J-t(r)
    if k<2 or h<0 or min(r,n,copies)<1:
        raise ValueError("invalid parameters")
    if J+copies*D>640 or J>320 or x>26:
        raise RuntimeError("demonstration size limit")
    deadline=monotonic()+seconds
    steps=0
    a=seed(1)

    def tick(count):
        nonlocal steps
        steps+=count
        if steps>260000 or monotonic()>deadline:
            raise RuntimeError("native demonstration limit")

    def take(b, stop=None):
        nonlocal a
        tick(1)
        a=fs(a,b)
        if trace is not None:trace.append(b)
        if stop is not None:
            assert len(a)>stop
            extra=len(a)-1-stop
            if trace is not None:
                tick(extra)
                trace.extend([0]*extra)
            a=a[:stop+1]

    def crop(size):
        nonlocal a
        assert 0<=size<=len(a[-1])
        if trace is None:
            a=a[:-1]+(a[-1][:size],)
        else:
            want=a[-1][:size]
            while len(a[-1])>size:take(1,len(a)-1)
            assert a[-1]==want

    def lower_then_use(b):
        height,graph=a[-1][-1]
        length=len(a[-1])
        for grade in reversed(range(height)):
            take(1,len(a)-1)
            crop(length)
            assert a[-1][-1]==(grade,graph)
        take(b,J+(b-1)*D)

    def item(i,z):
        return (h,tuple((s(i)+v,z-k+v) for v in range(k+1)))

    def L(z):
        return ((x-1,((z-k,z),)),)+tuple((u,((u,z),)) for u in reversed(range(x-1)))

    def W(z):
        return tuple(item(i,z) for i in reversed(range(r)))

    # Peel the first source from x+k-1 down to x at fixed width.
    take(t(0))
    if trace is None:
        a=a[:-1]+(((x,((x,t(0)),)),),)
    else:
        crop(1)
        for u in range(t(0)-1,x,-1):
            for _ in range(u):
                take(1,t(0))
                crop(1)
            take(1,t(0))
            crop(1)
        assert a[-1]==((x,((x,t(0)),)),)

    take(1,t(0)+1)
    take(2)
    assert a[-1][-1]==(x-2,item(0,t(1))[1])
    take(r,s(r+1)+1)
    crop(x+3)
    assert a[-1][-1]==(x-2,((s(r),s(r+1)),(s(r)+1,s(r+1)+1)))
    take(n,J)
    crop(x+1)
    assert a[J]==L(J)+((x-2,tuple((s(r+n)+v,t(r+n)+v) for v in range(k+1))),)
    for i in range(r,r+n+1):
        z=t(i)
        marker=tuple((t(r-1)+v,s(i)+v) for v in range(k))+((s(i),z),)
        chain=tuple(item(a0,z) for a0 in reversed(range(r,i)))
        assert a[z]==L(z)+((x-2,marker),)+W(z)+chain

    for stage in range(n+1):
        assert a[-1][-1][1][-1][0]==t(r+n-stage)
        lower_then_use(1 if stage<n else copies)
        chain=tuple(item(i,J) for i in reversed(range(r,r+n-stage)))
        assert a[J]==L(J)+W(J)*(1+stage)+chain
        if stage<n:crop(x+r*(stage+1)+1)
    seams=[J+b*D for b in range(copies)]
    for z in seams:
        assert a[z]==L(z)+W(z)*(n+1)
    return a,seams


def ladder(k,h,n,branches=(3,2,1)):
    """Re-use the last repeated table. Each activation loses one copy,
    carries the others to every seam and slides the source to the previous one.
    Follow the last seam, using the word-prefix lemma to remove other tails.
    """
    a,seams=build(k,h,1,n)
    x=h+3
    D=seams[0]-k-x
    if len(branches)>n or len(branches)>10 or not all(1<=b<=6 for b in branches):
        raise RuntimeError("finite ladder limit")
    if len(a)+sum(branches)*D>720:raise RuntimeError("demonstration width limit")
    for used,b in enumerate(branches,1):
        j=len(a)-1
        left=n+1-used
        a=fs(a,b)
        for t in range(b):
            z=j+t*D
            L=((x-1,((z-k,z),)),)+tuple((u,((u,z),)) for u in reversed(range(x-1)))
            g=tuple((z-D-k+s,z-k+s) for s in range(k+1))
            assert a[z][:x+left]==L+((h,g),)*left
        a=a[:z]+(a[z][:x+left],)
    return a


def test():
    end=monotonic()+12
    count=seams=0
    for k in range(2,7):
        for h in range(4):
            for r in (1,2,3):
                for n in (1,2,4):
                    assert monotonic()<end
                    a,indices=build(k,h,r,n,2)
                    count+=1
                    seams+=len(indices)
    print(count,"constructions,",seams,"seams")
    for k in range(2,6):
        for h in range(4):
            ladder(k,h,4,(4,2,3,1))
    print("16 ladders, 64 repeated controls, 160 seam prefixes")
    for args in ((2,0,1,2,2),(2,1,1,3,1),(3,1,2,2,2)):
        path=[]
        a,indices=build(*args,trace=path,seconds=3)
        b=seed(1)
        for op in path:
            assert monotonic()<end
            b=fs(b,op)
        assert a==b==build(*args)[0]
        print(args,len(path),"native steps from P1",indices,show(a[-1:])[:150])


if __name__=="__main__":test()

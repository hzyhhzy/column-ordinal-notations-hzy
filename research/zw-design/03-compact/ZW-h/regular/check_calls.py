"""Inspect real ZW-r descents. A run of k zero indices is replayed by slicing."""
from time import perf_counter
from stream import fs, decode, image


class Run:
    def __init__(self,H):
        self.a = fs(None,H)
        self.started = perf_counter()
        self.steps = 1
        self.jumps = 0
        self.max_width = H

    def rows(self):
        return decode(self.a)

    def size(self):
        return len(self.rows()[0])

    def natives(self):
        return [j for j,e in enumerate(self.rows()[0]) if e.wire.base.size==j]

    def value(self,pos,x):
        rows,log = self.rows()
        return image(rows[pos],pos,log)[x]

    def step(self,n):
        if (self.steps>600000 or perf_counter()-self.started>35 or
            n>400 or len(self.a)>90000 or n<0): raise TimeoutError
        b = fs(self.a,n)
        assert b<self.a and len(b)<180000
        self.a=b
        self.max_width=max(len(b),self.max_width)
        self.steps+=1

    def jump(self,pos,i):
        for _ in range(self.a[-1]-2): self.step(1)
        rows,log=self.rows()
        slot = rows[pos]
        h,V,k,_=slot.wire
        assert k==i and i>=0 and image(slot,pos,log)[i]==i
        assert rows[i].wire.base.size==i
        L=len(rows)
        self.step(1)
        drop = L-1-pos
        if drop:
            self.a=self.a[:-drop]
            self.steps+=drop
        assert self.a[-1]==h and self.size()==V.size+L
        self.jumps+=1
        return V.size

    def show(self,*args):
        print(*args, 'steps',self.steps,'jumps',self.jumps,
              'width',len(self.a),'peak',self.max_width)


def induction(n):
    assert 0<=n<=6
    a=Run(5)
    a.step(11)                 # entry pivot 8, growth index 9
    X=10
    a.step(2)                  # fresh grade 3 slot
    X+=a.jump(9,8)
    L=a.size()
    # First an end receiver, then the step function and its forall.
    end,fn,forall = L+1,L+3,L+7
    r=len(a.natives())
    assert 9<=r<=L
    a.step(2+r+n)              # k[n-1],...,k[0] at j=r+1,...,r+n
    for s in reversed(range(1,n+1)):
        assert a.value(L+r+s,X)==X
        a.jump(L+r+s,L+r+s-1)
        env=a.size()
        a.step(7)              # public wrapper at j=1, h at j=5
        wrap,h=env+1,env+5
        u=a.jump(forall,6)
        assert a.value(u+h,X)==X
        v=a.jump(u+h,4)
        assert a.value(v+fn,X)==X
        w=a.jump(v+fn,2)
        assert a.value(w+wrap,X)==X
        a.jump(w+wrap,0)       # restores the next private command
    a.jump(end,0)
    a.show('batch',n)


def nested():
    a=Run(6)
    a.step(11)
    a.jump(9,8)                # F(Y) means Y(0)
    F=a.size()
    a.step(8)
    fold,openF=F+5,F+6
    assert a.a[-1]==4
    r=a.jump(8,7)              # H(0) means true
    a.step(1)
    H=a.size()
    a.step(8)
    assert a.a[-1]==3
    hf,ho=H+5,H+6
    z=a.jump(7,6)              # create four receivers
    fold+=r+z
    openF+=r+z
    hf+=z
    ho+=z
    F0,H0=F+r+z,H+z
    L=a.size()
    a.step(6)
    B,A,G,R=range(L+1,L+5)
    k=a.jump(hf,4)
    a.step(a.natives().index(H)+3)
    assert a.a[-1]==2
    eH=a.size()-1
    b=a.jump(k+R,3)
    assert a.value(b+eH,H)==H0
    v=a.jump(fold,4)
    Y,payload=v+H0,v+b+eH
    assert a.value(payload,H)==Y
    a.step(a.natives().index(F)+3)
    assert a.a[-1]==3
    eF=a.size()-1
    c=a.jump(v+G,2)
    assert a.value(c+eF,F)==F0 and a.value(c+eF,Y)==H0
    o=a.jump(openF,5)
    assert a.value(o+c+eF,F)==F and a.value(o+c+eF,Y)==o+H0
    s=a.jump(o+c+eF,F)
    assert a.value(s+o+A,H0)==Y
    j=a.jump(s+o+A,1)
    assert a.value(j+payload,H)==H0
    q=a.jump(ho,5)
    src=a.jump(q+j+payload,H)
    assert a.a[-1]==2
    a.jump(src+q+B,0)
    a.show('parameter', [H,H0,Y,H0,o+H0,Y,H0,H])


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O.')
    nested()
    for n in (0,1,3,5): induction(n)

"""Small, bounded, native replay of the order embeddings on both cones."""
from fan_zero import A, key, binary, fan, translate, Budget
from time import monotonic
from random import Random

deadline=monotonic()+18

for reverse in (False,True):
    rng=Random(32891+int(reverse))
    src,dst=(fan,binary) if reverse else (binary,fan)
    states={A,(),A[:-1],A[:1]}
    for k in range(1,5):
        states.add(src(A,k))
        for i in range(40):
            x=src(A,k)
            for depth in range(7):
                if not x or len(x)>13:break
                x=src(x,rng.choice([0,1,1,1,2,2,3]))
                if len(x)<=20:states.add(x)
                assert monotonic()<deadline
    prev=None
    steps=0
    longest=0
    example=None
    for x in sorted(states,key=key):
        trace=[]
        y=translate(x,reverse=reverse,verify=True,trace=trace,
                    budget=Budget(deadline,20000,1200,85000))
        a=A
        assert len(trace)<50000
        for b in trace:
            assert monotonic()<deadline and a
            a=dst(a,b)
        assert y==a
        if prev is not None:assert key(prev)<key(y)
        prev=y
        steps+=len(trace)
        if len(trace)>longest:
            longest=len(trace)
            example=len(y)
    print("fan->old" if reverse else "old->fan",len(states),steps,longest,example)

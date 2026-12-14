"""Boundary and interval checks for the two bands of the sixth version."""
import sys,hashlib
from collections import Counter
from rule import seed
from support import counts,read,fs,gen
from bands import image,forward,inverse,Above,locate
import recursive as q
from shortness import band_size
from tbms import LimitError

if not __debug__:raise RuntimeError('run without -O')
H=hashlib.sha256()
full='--full' in sys.argv
C=(1,5,10,15,20,26,33,45,66,101,156,239,361,538,794,1166,1712,2524,3749,5623,8526,13071,20248,31657,49885,79116,126119,201853)
for i,z in enumerate(((1,5),(1,5,10),C,C+(324087,))):
    x=q.omega_fixed(i)
    assert forward(z)==q.parse(q.text(x))==x
    assert inverse(x)==q.inverse(x)==z and band_size(x)==i+2
    print('Fw+'+str(i),len(z),z[-1],flush=True)
    H.update(str(z).encode())
Q=Counter()
B=set()
bound=7 if full else 6
for A in gen(bound,5):
    c=counts(A)
    if (1,5)<=c<=(1,5,11):B.add(c)
B.update([C,C+(324087,),(),(1,),(1,4),(1,6),(1,7)])
m=[()]*6
for c in sorted(B):
    A=read(c)
    if A and A[-1]:
        for i in range(1,6):
            t=counts(fs(A,i))
            assert m[i]<t,(m[i],c,i,t)
            Q['intervals']+=1
            H.update(str((c,i,t,m[i])).encode())
    try:y=forward(c)
    except Above:Q['above']+=1;continue
    assert q.forward(c)==y and q.parse(q.text(y))==y
    Q['below']+=1
    if c[1:2]==(5,) and Q['below']%5==0:
        assert inverse(y)==c
        Q['inverse']+=1
    for i in range(band_size(y),6):m[i]=c
print(dict(Q))
print(H.hexdigest())

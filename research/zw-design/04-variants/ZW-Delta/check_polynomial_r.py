"""Independent check of the quotient-state translation using uncompressed wires."""
from multiples import seed,polynomial,parse_delta,index,triangular,old_multiple
from polynomial_r import old_polynomial,parse_old,trace_old,C,degree,ATOM,U,plus
from check_multiples import old,base
import random,itertools,time,sys
def record(h,x):
    g,W=x
    if g==1:return ATOM
    if g==h:
        assert not W
        return U
    assert g==2
    return [(-1 if t[0]==h else len(t[1])-1,i>=0 and f[i]==i) for t,i,f in W]

def verify(h,e,R):
    out=old_polynomial(h,e)
    assert parse_old(h,out)==e
    p=index(e[0]+1)
    q=triangular(p)
    assert len(out)<=h+1+p+(len(e)+q)*(q+p+1)
    z=polynomial(h+1,e)
    assert parse_delta(h+1,z)==e
    assert len(z)<=h+2+e[0]+2*len(e)
    assert len(e)<=len(out) and e[0]<=triangular(max(0,len(out)-h-1))
    if len(set(e))==1:assert old_multiple(h,e[0],len(e))==out
    if e==[0]:return len(out)
    _,seen=trace_old(h,out)
    # Read each digit using genuine FS. A new stream starts at a lower
    # first digit, hence we do not need to allocate a long initial batch.
    a=R(base(R,h),p+1)
    for i,expected in enumerate(seen,h+1):
        if a[i][0]!=out[i]:
            assert a[i][0]==2 and out[i]==1
            width=1+len(a[i][1])
            a=R(a[:i+1],(len(out)-i+width-1)//width)
        assert a[i][0]==out[i] and record(h,a[i])==expected
    return len(out)

def main(R):
    t0=time.monotonic()
    r=random.Random(19343)
    samples=[list(reversed(t)) for k in range(1,8)
             for t in itertools.combinations_with_replacement(range(9),k)]
    records=words=0
    for e in samples:
        records+=verify(r.choice([3,4,5,6,9,14]),e,R); words+=1
        if words%1000==0:assert time.monotonic()-t0<140
    for j in range(80):
        for c in range(1,6):
            records+=verify(6,[j]*c,R);words+=1
    for _ in range(260):
        e=sorted([r.randrange(72) for _ in range(r.randrange(1,22))],reverse=True)
        records+=verify(r.choice([3,5,6,8]),e,R);words+=1
    print('general samples',words,'digits',records,flush=True)
    for p in range(3,13):
        j=triangular(p-1)
        t=triangular(p)
        for c in [1,2,p*p]:
            e=list(range(j+p-2,j,-1))+[j]*c
            n=verify(6,e,R)
            assert n==6+t+2*p-2+c*(t+p)
            assert len(polynomial(7,e))==7+t+2*p+2*c-8
            records+=n
            words+=1
    print('words',words,'total digits',records,'seconds',round(time.monotonic()-t0,3))
    for e in [[4,3,3,1,0],[16,3,2,0],[3,2,1,0]]:
        print(e,old_polynomial(6,e),polynomial(7,e))
if __name__=='__main__':
    R=old
    if len(sys.argv)>1:
        sys.path.insert(0,sys.argv[1])
        from zwr import fs as R
    main(R)

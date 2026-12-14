"""Check the actual column rules at arbitrarily high seeds.
Optional argument: directory containing the user's original zwr.py.
"""
from multiples import *
import time,itertools,random
from collections import Counter
import zw_delta as d, zw_delta0 as d0
from check_delta import ordinary

def old(a,n):
    return [(j,[]) for j in range(1,n+1)] if a is None else ordinary(a,n)
def base(R,h):
    x=R(R(None,h+1),2)
    for _ in range(h-3):x=R(x,1)
    return x
def old_digits(a):return [h for h,w in a]

def check_r(h,P,R):
    z=base(R,h)
    assert old_digits(z)==seed(h)+[h,3]
    a=R(z,P+1)
    U=a[h]
    assert U==(h,[])
    Q=a[h+1:]
    def info(x):
        g,W=x
        assert g==2
        active=set()
        row=[]
        for t,i,f in W:
            if t[0]>2:
                assert t==U and i==-1
                row.append(-1)
                continue
            j=len(t[1])-1
            row.append(j)
            assert t==Q[j] and i==(-1 if j==0 else 0 if j==1 else j)
            assert all(v>=l for l,v in enumerate(f))
            if len(f)>1:assert f[1]==1
            if i>=0 and f[i]==i:active.add(j)
        assert active==set(range(1,1+max(active,default=0)))
        return max(row),len(active)
    for p,x in enumerate(Q):
        assert info(x)==(p-1,max(0,p-1))
        assert old_digits(a[:h+2+p])==old_power(h,triangular(p))
        B=R([x],1)
        assert B[:2]==[(1,[]),U]
        if p:assert B[2]==Q[0]
        for i in range(1,p):
            assert info(B[2+i])==(p-1,i-1)
            j=triangular(p-1)+i
            assert old_digits(a[:h+1+p]+B[:3+i])==old_power(h,j)
            stats['interior']+=1
        stats['short']+=1
    # For small p, calculate finite heights by recursion on every returned
    # column. No use of the formula being checked in this computation.
    def height(x,depth=0):
        if x[0]==h:return 0
        if x[0]==1:return -1
        assert x[0]==2 and depth<40
        stats['visits']+=1
        return 1+max(height(y,depth+1) for y in R([x],1))
    if h in (3,6,10):
        for p in range(6):
            t=height(Q[p])
            assert t==triangular(p)
            assert [height(y) for y in R([Q[p]],1)[3:]]==list(range(triangular(p-1)+1,t))
    for j in range(triangular(P)+1):
        rawcode=old_power(h,j)
        assert parse_old_power(h,rawcode)==j
        stats['power']+=1
    def deg(x):
        if x[0]==1:return -1
        if x[0]==h:return 0
        k,t=info(x)
        return (triangular(k) if k>=0 else 0)+1+t
    # For j+1, generate one real return and then repeat its actual block.
    # Stop at each successive ordinal multiple of M*omega^j.
    for j in range(triangular(min(P,14))):
        w=old_power(h,j+1)
        b=a[:h+1+w[h+1:].count(2)] if 1 not in w[h+1:] else None
        if b is None:
            p=w.index(1,h+1)-h-1
            b=R(a[:h+2+p],1)[:len(w)]
        assert old_digits(b)==w and deg(b[-1])==j+1
        u=b[:-1]
        v=R([b[-1]],1)
        e=[deg(t) for t in v]
        r=[0]+[deg(t) for t in u[h:]]
        assert max(e)==j and max(r)<=j
        c=r.count(j)
        if c and r[-1]==j:
            assert old_digits(u)==old_multiple(h,j,c)
        assert old_double(h,j)==old_multiple(h,j,2)
        out=old_digits(u)
        for k in range(9):
            for col,dg in zip(v,e):
                out.append(col[0])
                if dg==j:
                    c+=1
                    assert old_multiple(h,j,c)==out,(h,j,c,out)
                    stats['multiples']+=1
                if c>=9:break
            if c>=9:break
        assert c==9
    for p in range(5,P+1):
        w=h+p+2
        samples=[j for j in range(1,triangular(P)+1) if len(old_power(h,j))==w]
        assert {len(old_double(h,j))-w for j in samples}=={p+8,*range(4,4+(p-3)//2)}
        stats['spectra']+=1

def check_d(h,R,N,bank):
    z=base(R.fs,h)
    assert R.key(z)[1]==seed(h)+[h,3]
    a=R.fs(z,N)
    for i in range(1,N+1):
        b=a[:h+1+i]
        assert R.key(b)[1]==delta_power(h,i)
        assert R.key(R.fs(b,3))[1]==R.key(b[:-1])[1]+[i,h]*3
        stats['delta powers']+=1
    # Read the actual columns beginning at the three-column mother. A
    # candidate stream is changed by FS only. No reconstruction of hidden
    # row tables is taken from the conversion algorithm.
    for e in bank:
        target=polynomial(h,e)
        assert parse_delta(h,target)==list(e)
        if target==seed(h):continue
        b=R.fs(z,e[0]+1)
        for k in range(h+1,len(target)):
            while R.key(b[:k+1])[1][-1]!=target[k]:
                assert 2<=b[k][0] and R.key(b[:k+1])[1][-1]>target[k]
                b=R.fs(b[:k+1],len(target)-k)
        b=b[:len(target)]
        assert R.key(b)[1]==target
        # Sum each contribution in units of M. A digit 1 is smaller than M
        # and is absorbed at the next M column.
        value=[0,0]
        small=False
        offsets={}
        for k,(g,W,p) in enumerate(b[h+1:],h+1):
            if g==1:small=True;continue
            if g==h:
                assert W==() and p==-1
                j=0
            else:
                assert g==2 and len(W)==1 and W[0][1]==-1
                assert b[W[0][0]]==(h,(),-1)
                j=1+(offsets[p] if p>=0 else 0)
            offsets[k]=j
            while value and value[-1]<j:value.pop()
            value.append(j)
            small=False
        assert not small and value==list(e),(e,target,value)
        stats['polynomials']+=1
    stats['polynomials']+=1

if __name__=='__main__':
    R=old
    if len(sys.argv)>1:
        sys.path.insert(0,sys.argv[1])
        from zwr import fs as R
    stats=Counter()
    bank=[tuple(reversed(t)) for k in range(1,7)
          for t in itertools.combinations_with_replacement(range(7),k)]
    rand=random.Random(15817)
    bank+= [tuple(sorted((rand.randrange(20) for _ in range(rand.randrange(4,16))),reverse=True))
             for i in range(75)]
    begin=time.monotonic()
    for h in [3,4,5,6,7,10,14]:
        check_r(h,32,R)
        for rule in (d,d0):check_d(h,rule,96,bank)
        assert time.monotonic()-begin<135
    print(dict(stats))
    print('OK',round(time.monotonic()-begin,3),'s')

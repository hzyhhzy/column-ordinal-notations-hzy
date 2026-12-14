"""Same ordinal in the earlier max rule and the current ordered-stack rule.
The old calculation is isolated here. Only controls 2,3,4 in family (1,1).
"""
from zw_theta import one,fs
from support import counts,read,walk
from veblen import plus_power,value,phi,fmt

def legacy_returns(R,V,W):
    for A,P,L,s,f in W:
        k,options = (P[-1] if s==R else 0), [(s,f)] if s else []
        for j in reversed(range(len(P))):
            if P[j]>k and V[f[j]]>0:
                k = P[j]
                M = tuple(i if i<j else f[i] if abs(v)<k else -1 for i,v in enumerate(P))
                options.append((R,M))
        for a,M in options:
            u = {v:i for i,v in enumerate(M) if v>=0}
            U = ((B,Q,J,min(c,a-1),tuple(u.get(i,len(P)+i) for i in e))
                 for B,Q,J,c,e in W if Q is not P)
            yield A,P+tuple(-abs(v) for v in V),L+tuple(U)

def legacy_groups(S,n):
    parts=[()]*(n+1)
    for A,V,W in S:
        assert A==one*len(A) and 2<=len(A)<=4
        P,L=V+(1,),W
        for i in range(n+1):
            if A==one*2:parts[i]+=tuple(legacy_returns(3,V,W))
            else:
                Y=A[:-1],P,L
                parts[i]+=(Y,)
                L=W+((*Y,3,tuple(range(len(P)))),)
    return parts

def legacy_degree(S):
    def rank(A,V,W):
        if A==3*one and not W:return (1,)
        assert A==2*one
        return legacy_degree(tuple(legacy_returns(3,V,W)))+(0,)
    return max([rank(*x) for x in S],default=())

def legacy_value(K):
    I=((),)
    for M in K:
        m=()
        for S in M:m=plus_power(m,legacy_degree(S))
        I=plus_power(I,m)
    return phi(I)

def legacy(k):
    # All earlier columns are the increasing prefixes of K, possibly repeated
    # by popping. The final appended index strictly exceeds each of them.
    M=((),)+tuple(((i*one,(),()),) for i in range(2,5))
    K=tuple(M[:i] for i in range(1,5))
    C=(1,3,5,7,9,11)
    def expand(K,n):
        u=K[-1][:-1]
        ys=tuple(legacy_groups(K[-1][-1],n))
        return K[:-1]+tuple(u+ys[:j+1] for j in range(n+1))
    for n in (1,1,0,0,k,0):
        K=expand(K,n)
        C=C[:-1]+tuple(C[-1]-1+2*j for j in range(n+2))
    return C,legacy_value(K),lambda n:legacy_value(expand(K,n))

def modern(k):
    return walk([2,1,3,1,1]+[1,0]*4+[k,1,0])

def expected(k,i=None,count=1):
    # w^(w^(w+1)*(k+1)+w^i*count), or the mother when i is None.
    g=(1,) if i is None else (0,)*i
    h=((1,0),)*(k+1)+(g,)*count
    return phi((h,))

def check(ks=range(1,21),verbose=10):
    total=0
    for k in ks:
        c,before,seq=legacy(k)
        y=modern(k)
        assert c==(1,3,5,7,9,10,12,13,15,16,17)+tuple(range(18,19+2*k,2))+(19+2*k,21+2*k)
        assert counts(y)==(1,3,5,7,9,10,12,13,15,16,17,18,19,20)+tuple(range(22,21+2*k,2))+(21+2*k,23+2*k)
        assert len(c)==k+14 and len(y)==k+16
        assert before==value(y)==expected(k)
        other=value(read(c))
        assert other==phi(( ((1,1),)*k+((1,0,0),), ))
        if verbose==k:
            print('old counts',c)
            print('new counts',counts(y))
            print('mother',fmt(before))
        for i in range(1,k+3):
            a=seq(i)
            b=fs(y,i)
            assert a==(expected(k,k-1,i+1) if i<=k-2 else expected(k,i+1))
            assert value(b)==expected(k,i+1)
            for j in (1,2,5):
                assert value(fs(b,j))==expected(k,i,j+2)
            if k==verbose and (i<=2 or k-3<=i<=k):
                print(f'[{i}]',fmt(a),'=>',fmt(value(b)))
            total+=1
    print('matched mothers',len(ks),'pairs of first steps',total,'second steps',total*3)

if __name__=='__main__':check()

"""Structural tests of U and independent Cantor computations. Python 3.10+."""
from collections import Counter
import sys,hashlib
import indices as u
import recursive as q
from support import index_batch,index_zero,shadow,counts,read,fs,fixed_depth
from rule import step,prev,child,key
if not __debug__:raise RuntimeError('run without -O')
full='--full' in sys.argv
C=Counter()
D=Counter()
examples={}
H=hashlib.sha256()

def norm(S):
    return tuple(('e',norm(x)) if type(x)==list else x for x in S if type(x)==list or shadow(x,{}))

def depth(S):
    m={}
    return sum(shadow(x,m) for x in S)

def edge(h,S,k):
    # Start with actual steps on the stack, with no calls to next_block or next_power.
    v=u.right(h)
    T=index_batch(v)
    d=depth(T)-depth(S)
    assert d>=0
    A=[]
    while d:
        A.append((v,T))
        v=v+(0,)
        T=step(T,0);d-=1
    assert norm(T)==norm(S),(h,v)
    assert v==u.next_block(h)
    a=u.next_power(h)
    if not A:
        assert a==h[:-1]
        assert norm(index_batch(a+(1,)))==norm(S)
        assert norm(index_batch(a+(2,)))==norm(S)
    else:
        z,Z=A[-1]
        F=step(Z,1)
        if norm(F)==norm(S):
            assert a==z
            assert norm(step(Z,2))==norm(S)
        else:
            J=norm(F)
            assert len(J)==len(norm(S))+1 and J[:-1]==norm(S) and J[-1][0]=='e'
            z=z+(1,)
            while norm(step(F,0))!=norm(S):
                z=z+(0,)
                F=step(F,0)
            assert z==a
            assert norm(F)==norm(S)+(('e',()),)
    assert norm(index_batch(a+(0,)))==norm(index_batch(a+(2,)))
    assert u.width(v)==u.width(h)+1
    diff=u.width(a)-u.width(h)
    assert diff<=2
    D[diff]+=1
    examples.setdefault(diff,(h,a))
    C['block and power']+=1
    if k<=2 or C['block and power']%47==1:
        A=u.code(h)
        c=counts(A)
        for j in range(1,4):
            w=counts(u.code(v))
            assert w==c+(c[-1]+1+fixed_depth(v),)
            assert read(w)==u.code(v)
            C['block counts']+=1
            c=w
            v=u.next_block(v)
        probe(h)

def probe(h):
    i=u.at(h)
    A=u.code(h);c=counts(A)
    assert u.width(h)==len(c) and read(c)==A and q.image(A)==q.fixed(i)
    z=u.next_index(i)
    b=counts(u.code(u.address(z)))
    assert b==c+(c[-1]+2+fixed_depth(h),) and u.lower(z)==i
    x=q.fixed(i)
    C['next']+=1
    if C['next']%13==1 or len(h)<3:
        assert q.inverse(x)==c and q.from_text(q.text(x))==c
        C['inverse']+=1
    if u.limit(i):
        for j in range(4):
            assert q.image(fs(A,j+1))==q.fixed(u.item(i,j))
            C['limit terms']+=1
    for j in range(1,5):
        y=q.image(fs(u.code(u.address(z)),j))
        assert y==(q.seed(x*2) if j==1 else q.tower(q.product(x,x),j))
        C['successor terms']+=1
    H.update(str((h,c,b)).encode())

def exact(h,S):
    X=u.cnf_path(h)
    E=u.rank(S)
    if h!=(2,):
        assert u.exponent(X[-1])==E
    assert u.read_cnf(u.show_cnf(X))==X
    assert u.address(u.from_cnf(X))==h
    if X!=u.END:assert u.cnf_path(u.next_block(h))==u.plus(X,u.exp(E))
    if X!=u.END:assert u.cnf_path(u.next_power(h))==u.plus(X,u.exp(u.plus(E,u.ONE)))
    C['CNF paths']+=1
    if not u.limit(u.at(h)):return
    first=u.rank(step(S,0))
    prevX=()
    for j in range(4):
        T=step(S,j)
        t=u.rank(T)
        assert t<E
        Y=u.cnf_path(child(h,j))
        assert Y<X and (j==0 or prevX<Y)
        if j:assert Y==u.plus(prevX,u.exp(t))
        if u.plus(first,u.ONE)==E:
            assert t==first
            base=X[:-1]+u.times((X[-1][:2]+(1,),),X[-1][2]-1)
            Z=u.plus(base,u.exp(first))
            d=u.width(h)-u.width(u.address(u.from_cnf(Z)))
            assert 0<=d<=2
            assert Y==u.plus(base,u.times(u.exp(first),d+j+1)),(h,j,d,X,Y)
            C['power coefficients']+=1
        else:
            assert t>first or j==0
            base=X[:-1]+u.times((X[-1][:2]+(1,),),X[-1][2]-1)
            if j:assert Y==u.plus(base,u.exp(t)),(h,j)
            elif h==(3,):assert Y==()
            else:
                assert any(Y==u.plus(base,u.times(u.exp(t),a)) for a in range(1,3)),(h,Y,t)
            C['limit exponents']+=1
        prevX=Y

def scan(g,L):
    stack=[((g,),[(g,[],[])],L)]
    while stack:
        h,S,l=stack.pop()
        k=L-l
        z=depth(S)
        assert z==index_zero(h) and norm(S)==norm(index_batch(h))
        C['nodes']+=1
        if h!=(2,):edge(h,S,k)
        if key(h)<=key((4,1)):exact(h,S)
        if not z:
            assert step(S,1) is None
            C['leaves']+=1
            continue
        assert depth(step(S,0))==z-1
        C['nonleaf']+=1
        for i in range(l,-1,-1):
            if len(h)==1 and not i:continue
            T=step(S,i)
            stack.append((child(h,i),T,l-i))
    print('root',g,'budget',L,'nodes',C['nodes'],flush=True)

def formulas():
    for k in range(1,13 if full else 5):
        h=(3,k)
        assert u.cnf_path(h)==u.monomial(0,k)
        assert q.inverse(q.fixed(u.at(h)))==tuple([1]+[1+2*j+j*(j+1)*(j+2)//6 for j in range(1,k+2)])
        for n in range(1,10):
            assert u.cnf(u.item(u.at(h),n-1))==u.monomial(0,k-1,n+(k>1))
        a=u.from_cnf(u.monomial(1,k))
        c=counts(u.code(u.address(a)))
        assert len(c)==(3 if k==1 else k+3)
        print('w^(w+'+str(k)+')',c)
        for n in range(1,10):
            assert u.cnf(u.item(a,n-1))==u.monomial(1,k-1,n+1+(k==2))
        C['powers']+=2
    for v in ('w^w','w^(w*2+1)','w^(w^2)','w^(w^w)','w^(w^(w^w))','e0','e0+1','e1','e(w)','e(w+1)','e(w*2)','e(w^2)'):
        a=u.parse('F{'+v+'}')
        assert u.parse(u.display(a,True))==a
        A=u.code(u.address(a))
        assert q.from_text('F{'+v+'}')==counts(A)
        print(v,counts(A),flush=True)
        C['special']+=1

if __name__=='__main__':
    for g in (2,3,4,5,6,7,10):
        scan(g,(6 if g<=5 else 4) if full else 3)
    formulas()
    print('width change',sorted(D.items()),examples)
    print(dict(C))
    print(H.hexdigest())

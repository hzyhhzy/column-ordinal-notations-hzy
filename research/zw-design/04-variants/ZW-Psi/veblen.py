"""ZW-Psi. Veblen sums with Gamma and its fixed points, no use of the expansion engine for valuation."""
from collections import Counter
from functools import lru_cache,wraps
from support import one,counts,fs,read,view,case
from zpsi import step

bound=(1,3,6,8,9,11,14)

def cmp(a,b):
    for x,y in zip(a,b):
        if x==y:continue
        t,i,u=x
        w,j,v=y
        if t==w=='L':return 1 if (i,u)>(j,v) else -1
        if t==w=='G':return cmp(i,j)
        if t=='L' or t=='G' and w=='F':return 1 if cmp(j,(x,))<0 and cmp(v,(x,))<0 else -1
        if w=='L' or w=='G' and t=='F':return -1 if cmp(i,(y,))<0 and cmp(u,(y,))<0 else 1
        c=cmp(i,j)
        s=cmp(u,(y,)) if c<0 else cmp((x,),v) if c>0 else cmp(u,v)
        if s:return s
    return (len(a)>len(b))-(len(a)<len(b))

def add(a,b):
    if not b:return a
    while a and cmp(a[-1:],b[:1])<0:a=a[:-1]
    return a+b

def lam(k=0,w=0):
    return (('L',w,k),)

def gamma(i=()):
    if len(i)==1 and i[0][0]=='L':return i
    return (('G',i,()),)

def phi(i,x=()):
    if not x and len(i)==1 and i[0][0] in 'GL':return i
    if len(x)==1:
        if x[0][0] in 'GL':
            if cmp(i,x)<0:return x
        elif cmp(i,x[0][1])<0:return x
    return (('F',i,x),)

unit=phi(())
om=phi((),unit)
eps=phi(unit)
def V(i,x=()):return phi(add(unit,i),x)
def f(i):return V(i)
def L1(x):
    return f(x+unit) if x[0][0] in 'GL' else f(x)

def pair(x,t):
    return V(x,gamma(V(x,t+unit))+unit)

def active(x):
    return [w for w in x[2] if w[3]]

def level(x):
    i=1
    while True:
        assert x[0]==2*one
        w=active(x)
        assert w and w[0][3]==2
        if len(w)==1:return i
        assert len(w)==2 and w[1][3]==3
        x=w[1]
        i+=1

def shape(x):
    a=x[0]
    w=active(x)
    if a==3*one:
        if not w:return 'T',1,0
        assert len(w)==1 and w[0][3] in (1,2)
        return ('Z',0,0) if w[0][3]==2 else ('T',level(w[0])+1,0)
    assert a==2*one
    if w and w[0][0]==3*one:
        assert w[0][3]==3 and len(w)<=2
        if len(w)==2 and w[1][3]==3:return 'U',1,0
        return 'B',level(w[1])+1 if len(w)>1 else 1,0
    if w and w[0][3]==2:return 'C',level(x),0
    k=0
    while w and w[-1][3]==3:
        w=active(w[-1])
        k+=1
    if not w:return 'J',0,k
    assert len(w)==1 and w[0][3]==1
    return 'D',level(w[0]),k

@lru_cache(maxsize=2048)
def rank(t,i=0,k=0):
    if t=='J':
        a=eps
        for _ in range(k):a=f(a)
        return a
    if t=='T':return gamma() if i==1 else lam(i-2)
    if t=='Z':return lam(0,1)
    if t=='B':
        return L1(gamma()) if i==1 else pair(rank('C',i-1),L1(lam(i-2)))
    if t=='C':
        return f(rank('B',1)) if i==1 else pair(rank('C',i-1),f(rank('B',i)))
    if t=='U':return pair(rank('B',1),L1(lam(0,1)))
    assert t=='D'
    a=b=f(rank('C',i))
    for _ in range(k):a=pair(a,b)
    return a

def memo(fn):
    """Bound the cache by live entries. Use identity because wires carry unhashable batches."""
    table={}
    @wraps(fn)
    def save(t):
        k=id(t)
        if k in table:return table[k][1]
        a=fn(t)
        if len(table)>=4096:table.clear()
        table[k]=t,a
        return a
    return save

@memo
def head(t):
    if not t:return ()
    d,r,B,K=t
    if d<0:return rank(*shape(K))
    if d==0:return gamma(value(B))
    assert d==r==1
    return V(value(K),value(B))

@memo
def value(X):
    stack=[()]
    for h,t in X:
        while len(stack)>h+1:
            last=stack.pop()
            stack[-1]=add(stack[-1],phi((),last))
        assert len(stack)==h+1
        stack.append(head(t))
    while len(stack)>1:
        last=stack.pop()
        stack[-1]=add(stack[-1],phi((),last))
    return stack[0]

def fmt(a):
    if not a:return '0'
    if all((x,)==unit for x in a):return str(len(a))
    def part(t,i,b):
        if t=='G':return 'G['+fmt(i)+']'
        if t=='L':return 'L['+(str(b) if not i else 'w+'+str(b) if b else 'w')+']'
        if not i:return '1' if not b else 'w' if b==unit else 'w^('+fmt(b)+')'
        if i==unit:return 'e('+fmt(b)+')'
        if i==unit+unit:return 'z('+fmt(b)+')'
        return 'v['+fmt(i)+']('+fmt(b)+')'
    out=[]
    for x,n in Counter(a).items():
        a0=part(*x)
        out.append(a0 if n==1 else str(n) if a0=='1' else a0+'*'+str(n))
    return '+'.join(out)

def local(t,n):
    return value(fs(((0,t),),n))

def context(X):
    h,t=X[-1]
    C=[()]
    for depth,u in X[:-1]:
        while len(C)>depth+1:
            z=C.pop()
            C[-1]=add(C[-1],phi((),z))
        C.append(head(u))
    while len(C)>h+1:
        z=C.pop()
        C[-1]=add(C[-1],phi((),z))
    if t:
        x=head(t)
        y=local(t,1)
    else:
        b=C.pop()
        x=phi((),add(b,phi(())))
        q=phi((),b)
        y=q+q
    special=False
    for j,c in enumerate(reversed(C)):
        a,b=add(c,x),add(c,y)
        if (a==x)!=(b==y):
            assert not t and j==0 and c==q,(view(X),j,fmt(c),fmt(x),fmt(y))
            special=True
        assert a in (x,c+x) and b in (y,c+y),(view(X),j,fmt(c),fmt(x),fmt(y))
        x,y=phi((),a),phi((),b)
    assert a==value(X) and b==value(fs(X,1)),view(X)
    return len(C),special

def gen(w,top):
    """All nonempty standard words <= top through width w in dictionary order."""
    def visit(A,available):
        yield A
        if len(A)==w or len(available)==len(A): return
        opts=[]
        h=available[len(A)]
        while True:
            opts.append((A+(h,),available))
            if h==one[0]: break
            available=fs(A+(h,),w-len(A))
            h=available[len(A)]
        for Y,S in reversed(opts): yield from visit(Y,S)
    yield from visit(one,read(top))

def check(w=7):
    for code,result in [((1,3),eps),((1,3,5),V(unit)),((1,3,5,7),V(om)),
                ((1,3,6),f(eps)),((1,3,6,8),gamma()),(bound,f(rank('U',1)))]:
        assert value(read(code))==result,(code,fmt(value(read(code))))
    k=Counter()
    prev=()
    for X in gen(w,bound):
        a=value(X)
        assert cmp(prev,a)<0,(view(X),fmt(prev),fmt(a))
        prev=a
        k['words']+=1
        h,t=X[-1]
        if X[-1]==one[0]:
            assert value(X[:-1])+unit==a
            continue
        first=value(X[:-1])
        b=first
        for n in (1,2,3,4,5):
            v=value(fs(X,n))
            assert cmp(b,v)<0 and cmp(v,a)<0,(view(X),n,fmt(b),fmt(v),fmt(a))
            b=v
            k['edges']+=1
        levels,special=context(X)
        k['contexts']+=levels
        if special:k['equal unit']+=1
        if not t:continue
        y=head(t)
        k['active']+=1
        z=()
        for u in step(t,5):
            if not u:break
            v=head(u)
            if z and cmp(z,v)<0:
                k['siblings']+=1
                assert cmp(local(u,1),z)>0,(view(X),fmt(z),fmt(v),fmt(local(u,1)))
            z=v
        if a==y:
            assert cmp(value(t[2]),y)<0,(view(X),'fixed argument',fmt(y))
            i=add(unit,value(t[3]))
            assert (y[0][0] in 'GL' and i==y) or (y[0][0]=='F' and y[0][1]==i)
            k['principal']+=1
            r=local(t,1)
            if case(X[-1])=='eps':
                k['towers']+=1
                for _ in range(h):r=phi((),r)
            assert r==value(fs(X,1)),(view(X),fmt(first),fmt(r))
    print('width',w,dict(k))

if __name__=='__main__':
    import sys
    if len(sys.argv)>1 and ',' in sys.argv[1]:
        X=read(tuple(map(int,sys.argv[1].split(','))))
        if counts(X)>bound: raise SystemExit('Maximum supported count is '+','.join(map(str,bound)))
        print(view(X),'=',fmt(value(X)))
        for i in range(6):print(f'[{i}]',view(fs(X,i)),'=',fmt(value(fs(X,i))))
    else: check(int(sys.argv[1]) if len(sys.argv)>1 else 7)

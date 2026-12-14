"""Exact interval checks for ZW-Theta. No calls to the return algorithm to evaluate a rank.
Exact on the closed interval through X in polynomial.zh-CN.md.
"""
from collections import Counter
from support import one,counts,fs,read,view,case
from zw_theta import step

def cmp(a,b):
    for u,v in zip(a,b):
        if u!=v:
            i,x=u
            j,y=v
            s=cmp(x,(v,)) if i<j else cmp((u,),y) if i>j else cmp(x,y)
            if s: return s
    return (len(a)>len(b))-(len(a)<len(b))

def add(a,b):
    if not b: return a
    while a and cmp(a[-1:],b[:1])<0: a=a[:-1]
    return a+b

def phi(i,x=()):
    if len(x)==1 and x[0][0]>i: return x
    return ((i,x),)

from tiers import degree,plus_power,INF

# V_p,I = phi_(1+I) in the first row p=(1,1).
def index(K):
    I=((),)
    for S in K:
        g=degree(S)
        I=plus_power(I,g)
    return I

def head(t):
    if not t: return ()
    d,r,B,K=t
    assert d==r==1
    return phi(index(K),value(B))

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

def fmtpow(X):
    def part(x):
        if x==INF:return 'w'
        if not isinstance(x,tuple):return str(x)
        if not x:return '0'
        if all(not a for a in x):return str(len(x))
        result=[]
        for a,k in Counter(x).items():
            b=part(a)
            z=str(k) if not a else ('w' if b=='1' else 'w^'+('('+b+')' if len(b)>1 else b))
            if a and k>1: z+='*'+str(k)
            result.append(z)
        return '+'.join(result)
    return part(X)

def fmt(x):
    if not x: return '0'
    if all(t==((),()) for t in x): return str(len(x))
    def part(t):
        i,b=t
        if not i: return '1' if not b else 'w' if b==phi(()) else f'w^({fmt(b)})'
        if i==((),):return f'e({fmt(b)})'
        if i==((),()):return f'z({fmt(b)})'
        return f'v[{fmtpow(i)}]({fmt(b)})'
    return '+'.join(map(part,x))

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

small=(1,3,5,7,9)
bound=(1,3,5,7,9,10,12,13,15,17)
def check(w=7):
    for code,result in [((1,3),((),)),((1,3,4,6),((),())),((1,3,5),(((),),)),
                        ((1,3,5,7),(((0,),),)),(small,(((1,),),)),
                        (bound,(((INF,),),))]:
        assert value(read(code))==phi(result),code
    k=Counter()
    prev=()
    for X in gen(w,bound):
        a=value(X)
        assert cmp(prev,a)<0,(view(X),fmt(prev),fmt(a))
        prev=a
        k['words']+=1
        h,t=X[-1]
        if X[-1]==one[0]:
            assert value(X[:-1])+phi(())==a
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
        if special:
            if not k['equal unit']: print('equal unit',view(X))
            k['equal unit']+=1
        if not t:continue
        y=head(t)
        k['program']+=1
        z=()
        for u in step(t,5):
            if not u:break
            v=head(u)
            if z and cmp(z,v)<0:
                k['siblings']+=1
                assert cmp(local(u,1),z)>0,(view(X),fmt(z),fmt(v),fmt(local(u,1)))
            z=v
        if t[3] and t[3][-1] and (not t[2] or t[2][-1]==one[0]):
            from polynomial import check_index
            check_index(t,5,k)
        if a==y:
            assert cmp(value(t[2]),y)<0,(view(X),'fixed argument',fmt(y))
            assert y[0][0]==index(t[3])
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

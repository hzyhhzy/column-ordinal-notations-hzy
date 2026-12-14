"""Bounds on individual frozen-line depth and number of ordinary [1] steps."""
from collections import Counter
from support import fs,one,counts,read,words,view

def measure(X):
    """Each control and each parameter is scanned afresh, without linking across words."""
    c=0
    states,terms,seen={},set(),set()
    def visit(A,V,W):
        nonlocal c
        key=(id(A),id(V),id(W))
        if key in states:return states[key]
        word(A)
        d=max((1+visit(Y,P,L) for Y,P,L,s,f in W),default=0)
        c=max(c,d)
        states[key]=d
        return d
    def word(U):
        if id(U) in seen:return
        seen.add(id(U))
        for h,t in U:
            if not t or id(t) in terms:continue
            terms.add(id(t))
            d,r,B,K=t
            if d<0: visit(*K)
            else:
                word(B)
                word(K)
    word(X)
    return c

def check_edge(X,n):
    c=measure(X)
    Y=fs(X,n)
    m=len(X)-1
    for j in range(len(Y)-m):
        assert measure(Y[m+j:m+j+1])<=c+j,(counts(X),n,j)
    assert c<len(X) and measure(Y)<=max(0,len(Y)-1)
    return measure(Y)

def binary(X):
    """Ordinary forests only. Avoid constructing very large integers."""
    stack=[0]
    def up():
        a=stack.pop()
        if a>4096:raise OverflowError('Exponent exceeds this test budget.')
        stack[-1]+=1<<a
    for h,t in X:
        assert not t
        while len(stack)>h+1:up()
        stack.append(0)
    while len(stack)>1:up()
    return stack[0]

def size(X):
    return len(X)+sum(i+1==len(X) or X[i+1][0]<=h for i,(h,t) in enumerate(X))

def slow(X):
    w=binary(X)
    upper=3*w-size(X)
    if w>100000:raise OverflowError('Use the analytic bound.')
    t=0
    while X:
        Y=fs(X,1)
        if X[-1]==one[0]:
            assert binary(Y)+1==binary(X) and size(Y)+2==size(X)
        else:
            assert binary(Y)==binary(X) and size(Y)>size(X)
        X=Y
        t+=1
    assert w<=t<=upper
    return w,t,upper

def check(w=6,d=3,extra=()):
    c=Counter()
    max1=max2=0
    def run(X):
        nonlocal max1,max2
        c['words']+=1
        max1=max(max1,measure(X))
        max2=max(max2,check_edge(X,5))
        if counts(X)<(1,3):
            try:
                if binary(X)>2000:raise OverflowError
                slow(X);c['slow']+=1
            except OverflowError:c['slow skipped']+=1
    for X in words(w,d):run(X)
    for a in extra:run(read(a))
    print('bounds',dict(c),'depth',max1,'after [5]',max2)
    for k in range(1,6):
        X=read(tuple(range(1,k+1)))
        print(view(X),slow(X))

if __name__=='__main__':
    import sys
    from verify import examples
    check(*map(int,sys.argv[1:]),extra=examples())

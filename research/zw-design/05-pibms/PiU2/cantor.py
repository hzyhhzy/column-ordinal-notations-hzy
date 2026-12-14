"""Read Pi-U II in Cantor normal form up to 3 = epsilon_(omega^omega).
A nonzero level (1,n,q) names epsilon with the polynomial index q in
descending coefficients of omega, n=len(q). The outer ordering is the
native tuple order. An empty exponent with a positive level is an epsilon.
"""
import re
from functools import lru_cache
from support import state,addresses,parent_child,key,code,read,view,parse,fs,depth

class Above(Exception):pass
class TooLarge(ValueError):pass
LOW=()
END=(((2,0,()),(),1),)

def eps(q=()):
    q=tuple(q)
    if q and not q[0] or any(type(i)!=int or i<0 for i in q):raise ValueError(q)
    return (((1,len(q),q),(),1),)

def inc(q):
    return q[:-1]+(q[-1]+1,) if q else (1,)

def jump(q,r):
    """Add omega^r on the right."""
    k=len(q)-r
    return inc(q[:k] if k>0 else ())+(0,)*r

def level(x):
    t=x[0][0] if x else LOW
    if t and t[0]>1:raise Above()
    return inc(t[-1]) if t else ()
def peak(x,r):
    q=level(x)
    return eps(jump(q,r) if r else q)

def num(n):return ((LOW,(),n),) if n else ()

def is_eps(X):return len(X)==1 and X[0][0]!=LOW and X[0][1:]==((),1)
def is_num(X):return not X or len(X)==1 and X[0][:2]==(LOW,())
def exponent(t):return t[1] if t[1] or t[0]==LOW else ((t[0],(),1),)
def exp(X):return X if is_eps(X) else ((X[0][0] if X else LOW,X,1),)
ONE=num(1)
W=exp(ONE)
WW=exp(W)

def times(X,c):
    if len(X)!=1 or c<0:raise ValueError('one term and a finite multiplier required')
    a,b,k=X[0]
    return ((a,b,k*c),) if c else ()

def plus(X,Y):
    if not Y:return X
    a,b,c=Y[0]
    while X and X[-1][:2]<(a,b):X=X[:-1]
    if X and X[-1][:2]==(a,b):
        return X[:-1]+((a,b,X[-1][2]+c),)+Y[1:]
    return X+Y

def total(values):
    X=()
    for Y in values:X=plus(X,Y)
    return X


@lru_cache(maxsize=16384)
def count_layers(x):
    if x.g!=1:raise Above()
    high=[(y,s) for y,s,f in x.W if y.g]
    if not high:return 0
    if len(high)!=1 or high[0][1]!=3:raise Above()
    return 1+count_layers(high[0][0])

@lru_cache(maxsize=32768)
def item_value(x):
    if type(x) is tuple:return exp(rank(x))
    if x.g>1:
        if x.g==2 and not x.W:return END
        raise Above()
    y=next((y for y,s,f in reversed(x.W) if s and not y.g),None)
    p=next((y for y,s,f in x.W if y.g),None)
    z=item_value(y) if y else ()
    if x.g:return peak(z,count_layers(x))
    if not p:return plus(z,exp(z)) if y else ()
    if not y:return times(item_value(p),2)
    return peak(z,count_layers(p))

def rank(S):
    return total(map(item_value,S))

@lru_cache(maxsize=8192)
def power_at(h):
    if key(h)>key((2,)):raise Above('above epsilon_(omega^omega)')
    return exp(rank(state(h)))

@lru_cache(maxsize=8192)
def cnf_path(h):
    if key(h)>key((2,)):raise Above('use the count word or its address')
    return total(power_at(p) for p in addresses(h))

@lru_cache(maxsize=2048)
def from_cnf(X):
    if not X:return ()
    if X==ONE:return (0,)
    if X>END:raise Above('above epsilon_(omega^omega)')
    if X<=eps():h,L=(1,),()
    else:h,L=(2,),()
    if X==eps() or X==END:return h
    while True:
        for i in range(1025):
            if len(h)>10000 or sum(h[1:])>1024:raise TooLarge("optional CNF reader limit")
            v=parent_child(h,i)
            Y=plus(L,power_at(v))
            if Y==X:return v
            if Y>X:break
            L=Y
        else:raise TooLarge('optional CNF reader: more than 1024 siblings')
        if not depth(state(v)):raise ValueError('missing endpoint')
        h=v

def norm(X):
    n=0
    for t,p,k in X:
        n=max(n,k)
        if p:n=max(n,1+norm(p))
        elif t:n=max(n,1+t[1],max(t[2],default=0)+1)
    return n

def index_name(tag):
    if tag[0]==2:return 'w^w'
    def term(k,c):
        if not k:return str(c)
        return ('w' if k==1 else 'w^'+str(k))+('' if c==1 else '*'+str(c))
    return '+'.join(term(k,c) for k,c in reversed(list(enumerate(tag[2][::-1]))) if c) or '0'

def show_cnf(X):
    def term(t):
        a,k,n=t
        if not k and not a:return str(n)
        if not k:
            s=index_name(a)
            z='e'+s if s.isdecimal() else 'e('+s+')'
        elif k==ONE:z='w'
        else:
            s=show_cnf(k)
            z='w^'+(s if is_num(k) or is_eps(k) or k==W else '('+s+')')
        return z+('*'+str(n) if n!=1 else '')
    return '+'.join(term(t) for t in X) or '0'

def read_cnf(s):
    s=''.join(s.split()).replace('ω','w').replace('ε','e').replace('·','*')
    if s=='0':return ()
    if not s or len(s)>4096:raise ValueError('expression length')
    p=0
    def peek():return s[p:p+1]
    def take(ch):
        nonlocal p
        if peek()!=ch:raise ValueError(('expected '+ch,p))
        p+=1
    def integer():
        nonlocal p
        q=p
        while peek().isdecimal():p+=1
        if p==q or p-q>12:raise ValueError(('expected small integer',q))
        return int(s[q:p])
    def atom(d):
        nonlocal p
        if d>160:raise TooLarge('CNF depth')
        if peek()=='w':
            p+=1
            if peek()=='^':
                p+=1
                return exp(atom(d+1))
            return W
        if peek()=='e':
            p+=1
            if peek()!='(':
                n=integer()
                return eps((n,)) if n else eps()
            p+=1
            if s[p:p+4]=='w^w)':p+=4;return END
            v={}
            while True:
                if peek()!='w':
                    c=integer();i=0
                    if not c and not v:take(')');return eps()
                else:
                    p+=1
                    i,c=1,1
                    if peek()=='^':
                        p+=1;i=integer()
                        if not i or i>1024:raise TooLarge('epsilon index degree')
                    if peek()=='*':p+=1;c=integer()
                if not c or i>=min(v,default=1025):raise ValueError('nonstandard epsilon index')
                v[i]=c
                if peek()!= '+':break
                p+=1
            take(')')
            return eps(tuple(v.get(j,0) for j in range(max(v),-1,-1)))
        if peek()=='(':
            p+=1;z=expr(d+1);take(')')
            return z
        return num(integer())
    def expr(d):
        nonlocal p
        H=()
        while True:
            z=atom(d)
            if peek()=='*':
                p+=1;z=times(z,integer())
            if not z or H and H[-1][:2]<=z[0][:2]:
                raise ValueError('strictly descending terms and positive coefficients required')
            H+=z
            if peek()!='+':return H
            p+=1
    X=expr(0)
    if p!=len(s):raise ValueError(('unexpected input',p))
    return X

def name(h):
    if h is None:return 'TOP'
    try:return show_cnf(cnf_path(h))
    except Above:return '@'+'.'.join(map(str,h))

def locate(s):
    if s.upper()=='TOP':return None
    if s.startswith('@'):
        from support import check
        return check(tuple(map(int,s[1:].split('.'))))
    if ',' in s or '，' in s:return read(parse(s))
    return from_cnf(read_cnf(s))

if __name__=='__main__':
    import sys
    for s in sys.argv[1:] or ['e0','e1','e2','e(w)','e(w*2)','e(w^2)','e(w^2+w+1)','e(w^3)','e(w^w)']:
        h=locate(s)
        print(view(code(h)),'=',name(h),h)
        if not h or depth(state(h)):
            for n in range(1,6):
                v=fs(h,n)
                print('  [%d]'%n,view(code(v)),'=',name(v))

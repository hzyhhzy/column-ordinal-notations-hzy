"""An optional, independent Cantor reader for Pi-U through epsilon_(omega^2)."""
import re
from functools import lru_cache
from support import state,addresses,parent_child,key,code,read,view,parse,fs,depth

# Optional Cantor arithmetic through epsilon_(omega^2).  An ordinal is a
# decreasing tuple of (level, exponent, coefficient). Level (0,0,0)
# means below epsilon_0.  A nonzero level L with empty exponent is epsilon
# L itself.  Otherwise L is the greatest epsilon atom in the exponent.
# On valid terms Python's native tuple comparison is ordinal comparison.
class Above(Exception):pass
class TooLarge(ValueError):pass
LOW=(0,0,0)

def eps(a=0,b=0):return (((1,a,b),(),1),)
END=(((2,0,0),(),1),)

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

def monomial(a,b,c=1):return times(exp(plus(times(W,a),num(b))),c)

def envelope(X,s=1):
    """First epsilon above X, or its index rounded up to the next omega block."""
    tag,a,b=X[0][0] if X else LOW
    if tag>1:raise Above()
    if s==3:return END
    if s==2:return eps(a+1,0)
    return eps(a,b+1 if tag else 0)

def rank(S):
    """Evaluate a stack below or at (2,1) by the closed return formulas.
    No matrix operations, ordinal search or enumeration of all responses."""
    memo={}
    def R(x):
        if id(x) in memo:return memo[id(x)]
        if type(x)==tuple:v=exp(total(R(y) for y in x))
        else:
            g,V,L=x.g,x.V,x.W
            hi=[s for y,s,f in L if y.g==1]
            if len(hi)>1 or g>1 or any(y.g>1 or y.g==1 and (y.V or y.W) for y,s,f in L):raise Above()
            a=hi[0] if hi else 0
            lo=[R(y) for y,s,f in reversed(L) if y.g==0 and s]
            if g==1:
                if not a:
                    if lo:raise ValueError('outside first high branch')
                    v=eps()
                else:v=envelope(lo[0] if lo else (),a)
            elif not a:
                if len(lo)>1:raise ValueError('unexpected silent call')
                v=plus(lo[0],exp(lo[0])) if lo else ()
            elif not lo:v=times(eps(),2)
            elif a>1:v=envelope(lo[0],a-1)
            else:v=plus(lo[0],exp(plus(eps(),lo[0])))
        memo[id(x)]=v
        return v
    return total(R(x) for x in S)

@lru_cache(maxsize=8192)
def power_at(h):
    if key(h)>key((2,1)):raise Above('outside the first high branch')
    return exp(rank(state(h)))

@lru_cache(maxsize=8192)
def cnf_path(h):
    if key(h)>key((2,1)):raise Above('use the count word or its address')
    return total(power_at(p) for p in addresses(h))

@lru_cache(maxsize=2048)
def from_cnf(X):
    if not X:return ()
    if X==ONE:return (0,)
    if X>END:raise Above('outside the first high branch')
    if X<=eps():h,L=(1,),()
    else:h,L=(2,1),eps()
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
    """CNF norm independent of the address, for X up to END."""
    m=0
    for (tag,a,b),p,c in X:
        m=max(m,c)
        if p:m=max(m,norm(p)+1)
        elif tag==1:m=max(m,a+1,b+2)
        elif tag==2:m=max(m,3)
    return m

def show_cnf(X):
    def term(t):
        (tag,a,b),k,n=t
        if not k and not tag:return str(n)
        if not k:
            if tag==2:z='e(w^2)'
            elif a==0:z='e'+str(b)
            else:z='e(w'+('*'+str(a) if a>1 else '')+('+'+str(b) if b else '')+')'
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
            if peek()!='(':return eps(0,integer())
            p+=1
            if peek()!='w':
                k=integer();take(')');return eps(0,k)
            p+=1
            if peek()=='^':
                p+=1;take('2');take(')');return END
            a=1;b=0
            if peek()=='*':
                p+=1;a=integer()
            if peek()=='+':
                p+=1;b=integer()
            take(')')
            return eps(a,b)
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
    for s in sys.argv[1:] or ['w','w^w','w^(w^w)','e0','e0*2','e1','e2','e(w)','e(w*2)','e(w^2)','2,4,6']:
        h=locate(s)
        print(view(code(h)),'=',name(h),h)
        if not h or depth(state(h)):
            for n in range(1,6):
                v=fs(h,n)
                print('  [%d]'%n,view(code(v)),'=',name(v))

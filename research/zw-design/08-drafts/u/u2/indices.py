"""An ordinal index tree independent of parent matrices.

Every nonempty node is an endpoint. The first leaf has index zero.
CNF is optional. All calculations can use the addresses alone.
"""
from functools import lru_cache
import re
from rule import child,prev,key
from support import index_zero,index_batch

class Index(tuple):
    """Nonfinite fixed-point index; distinct from a matrix by the integer root."""
    def __repr__(self):return 'U'+'.'.join(map(str,self))

def token(a):return type(a) in (int,Index)

def address(a):
    if type(a)==Index:return tuple(a)
    if type(a)!=int or a<0:raise ValueError('index')
    return (3,1,a-1) if a else (2,)

def at(h):
    if h==(2,):return 0
    if h[:2]==(3,1) and len(h)==3:return h[-1]+1
    return Index(h)

def checked(h):
    if not h or h[0]<2 or (len(h)>1 and not h[1]) or any(type(k)!=int or k<0 for k in h):
        raise ValueError('invalid index address')
    if len(h)>1 and h[0]==2:raise ValueError('the first index is a leaf')
    if index_zero(h)<0:raise ValueError('past an index leaf')
    return at(h)

def ordkey(a):return key(address(a))

def limit(a):return type(a)==Index and index_zero(tuple(a))>0

def lower(a):
    if a==0 or limit(a):raise ValueError('not a successor')
    return at(prev(address(a)))

def next_index(a):
    h=address(a)
    z=(h[0]+1,1) if len(h)==1 else h[:-1]+(h[-1]+1,)
    return at(z+(0,)*index_zero(z))

def item(a,i):
    if type(i)!=int or i<0 or not limit(a):raise ValueError('limit index required')
    return at(child(address(a),i))

def path_cost(a):
    return 2+max(address(a)[1:],default=0)


def right(h):
    return (h[0]+1,1) if len(h)==1 else h[:-1]+(h[-1]+1,)

def next_block(h):
    """If alpha has final exponent gamma, add omega^gamma. Zero uses gamma=0."""
    v=right(h)
    return v+(0,)*(index_zero(v)-index_zero(h))

def next_power(h):
    """Add omega^(gamma+1) at arbitrary height. Also see powers.zh-CN.md."""
    v=right(h)
    k=index_zero(v)-index_zero(h)
    if k==0:return h[:-1]
    y=v+(0,)*(k-1)
    z=y+(1,)
    j=index_zero(z)-index_zero(h)
    return y if j==0 else z+(0,)*(j-1)

def code(h):
    """The standard table for F at the given index endpoint."""
    a=[]
    while h:
        a.append(((h,0),))
        h=prev(h)
    return ((),)+tuple(reversed(a))

def width(h):return 2+sum(h[1:])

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

def low_cnf(h):
    if h==(2,):return ()
    if h==(3,):return WW
    j=h[1]
    if len(h)==2:return monomial(0,j)
    if j==1:return num(h[2]+1)
    z=monomial(0,j-1)
    for i,k in enumerate(h[2:],1):z=plus(z,monomial(0,j-i,k))
    return plus(z,monomial(0,j-len(h)+2))

def low_address(X):
    if not X:return (2,)
    if X==WW:return (3,)
    if X>WW:raise Above()
    def finite(x):return x[0][2] if x else 0
    b=finite(X[0][1]);c=X[0][2]
    if b==0:return address(c)
    if len(X)==1 and c==1:return (3,b)
    if b>5000:raise TooLarge('index degree')
    co={finite(k):i for _,k,i in X}
    p=[co.get(k,0) for k in range(b,finite(X[-1][1])-1,-1)]
    p[0]-=1
    p[-1]-=1
    return (3,b+1,*p)

def rank(S):
    """Evaluate a stack below or at (4,1) by the closed return formulas.
    No matrix operations, ordinal search or enumeration of all responses."""
    memo={}
    def R(x):
        if id(x) in memo:return memo[id(x)]
        if type(x)==list:v=exp(total(R(y) for y in x))
        else:
            g,V,L=x
            hi=[s for y,s,f in L if y[0]==3]
            if len(hi)>1 or g>3 or any(y[0]>3 or y[0]==3 and (y[1] or y[2]) for y,s,f in L):raise Above()
            a=hi[0] if hi else 0
            lo=[R(y) for y,s,f in reversed(L) if y[0]==2 and s]
            if g==3:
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

@lru_cache(maxsize=4096)
def power_at(h):
    if key(h)>key((4,1)):raise Above()
    return exp(rank(index_batch(h)))

@lru_cache(maxsize=4096)
def cnf_path(h):
    if len(h)==1:return ONE if h==(2,) else eps()
    if key(h)>key((4,1)):raise Above()
    if len(h)>256 or sum(h[1:])>64 or max(h[1:])>48:
        raise TooLarge('optional CNF address limit')
    X=()
    for j in range(1,len(h)):
        for k in range(h[j]):X=plus(X,power_at(child(h[:j],k)))
    return plus(X,power_at(h))

def cnf(a):return cnf_path(address(a))

@lru_cache(maxsize=1024)
def from_cnf(X):
    if X<=WW:return checked(low_address(X))
    if X>END:raise TooLarge('use a tree address at this index')
    h=(4,1)
    if X==END:return at(h)
    while True:
        if not index_zero(h):raise ValueError('missing CNF endpoint')
        for j in range(49):
            v=h+(j,)
            z=cnf_path(v)
            if z==X:return checked(v)
            if z>X:break
        else:raise TooLarge('optional CNF sibling limit')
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
    if not s or len(s)>4096:raise ValueError('index length')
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

def display(a,expand=False):
    if type(a)==int:return 'F'+str(a)
    h=address(a)
    if h[0]<=3 or h==(4,1) or expand and key(h)<key((4,1)):
        t=show_cnf(cnf(a))
        if re.fullmatch(r'w(?:\+[1-9][0-9]*)?',t):return 'F'+t
        return 'F{'+t+'}'
    return 'F@'+'.'.join(map(str,h))

def parse(s):
    s=s.replace('ω','w').replace('·','*').replace('ε','e').replace('f','F')
    if re.fullmatch('F[0-9]+',s):return int(s[1:])
    if s.startswith('F@'):return checked(tuple(map(int,s[2:].split('.'))))
    if s.startswith('F{') and s.endswith('}'):return from_cnf(read_cnf(s[2:-1]))
    if s.startswith('Fw') or s.startswith('Fe'):return from_cnf(read_cnf(s[1:]))
    raise ValueError('invalid F index')

if __name__=='__main__':
    from support import counts,view,read,fs
    import sys
    for raw in sys.argv[1:] or ['F{w^(w+2)}','F{e0}','F{e1}','F{e(w)}','F{e(w*2)}','F@4.1','F@6.1.2']:
        a=parse(raw) if raw[0] in 'Ff' else at(read(tuple(map(int,raw.split(','))))[-1][-1][0])
        h=address(a);A=code(h)
        if raw[0] not in 'Ff' and view(A)!=raw:raise ValueError('not a fixed point')
        print(view(A),'=',display(a,True),h,flush=True)
        if limit(a):
            for i in range(5):
                print('  ['+str(i+1)+']',view(fs(A,i+1)),'=',display(item(a,i),True),flush=True)

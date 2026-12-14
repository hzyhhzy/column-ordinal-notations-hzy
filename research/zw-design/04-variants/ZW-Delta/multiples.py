"""Coefficients at a seed M of ZW-r or either ZW-Delta.
exponents=[4,3,3,1,0] means M*(omega^4 + omega^3*2 + omega + 1).
The two seed heights need not coincide. Check the mathematical assumptions in
multiples.zh-CN.md before interpreting relative coordinates as equal ordinals.
"""
import math, sys

def seed(h):
    if type(h)!=int or h<3:raise ValueError('h >= 3 required')
    return list(range(1,h+1))

def triangular(p):return 1+p*(p+1)//2

def index(j):
    if type(j)!=int or j<1:raise ValueError('positive integer needed')
    p=(math.isqrt(8*(j-1)+1)-1)//2
    return p+(triangular(p)<j)

def old_power(h,j):
    s=seed(h)
    if j==0:return s
    p=index(j)
    if triangular(p)==j:return s+[h]+[2]*(p+1)
    i=j-triangular(p-1)
    return s+[h]+[2]*p+[1,h]+[2]*(i+1)

def old_double(h,j):
    v=old_power(h,j)
    if j==0:return v+[h]
    if j==1:return v+[1,h,2]
    p=index(j)
    if triangular(p)==j:return v+[1,h,2,1,h,2,h]+[2]*(p+1)
    i=j-triangular(p-1)
    return v+[1,h]+[2]*(i+1)

def old_multiple(h,j,c):
    """c finite copies of M*omega^j in ZW-r."""
    if type(c)!=int or c<1:raise ValueError('positive integer needed')
    v=old_power(h,j)
    if c==1:return v
    if j==0:return v+[h]+[1,h]*(c-2)
    if j==1:return v+[1,h,2]*(c-1)
    p=index(j)
    if triangular(p)==j:return v+[1,h,2]+[1,h,2,h,*([2]*(p+1))]*(c-1)
    i=j-triangular(p-1)
    unit=[1,h]+[2]*(i+1)
    if i==p-1:return v+unit*(c-1)
    half=[h]+[2]*(i+1)
    block=unit+half+[2]*(p-i-1)
    return v+block*((c-2)//2)+unit+(half if c%2 else [])

def delta_power(h,j):
    s=seed(h)
    if type(j)!=int or j<0:raise ValueError('nonnegative integer needed')
    return s+([h]+list(range(2,j+2)) if j else [])

def polynomial(h,exponents):
    """Write M times a nonzero ordinal below omega^omega. Delta/Delta0."""
    s=seed(h)
    e=list(exponents)
    if not e or any(type(t)!=int or t<0 for t in e) or e!=sorted(e,reverse=True):
        raise ValueError('need nonempty, decreasing (ties allowed) integers >=0')
    if e[0]==0:
        return s if len(e)==1 else s+[h]+[1,h]*(len(e)-2)
    out=delta_power(h,e[0])
    c=e.count(0)
    pos=e[1:len(e)-c]
    for j in pos:out.extend([j+1,h])
    if pos:
        if c==0:return out[:-1]
        c-=1
    return out+[1,h]*c

def parse_delta(h,word):
    """Decode only pure relative coefficients, with no search or control tables."""
    s=seed(h)
    if word==s:return [0]
    if word[:h+1]!=s+[h]:raise ValueError('expected seed with duplicate last digit')
    i=h+1
    while i<len(word) and word[i]==i-h+1:i+=1
    m=i-h-1
    e=[m] if m else [0,0]
    while i<len(word):
        c=word[i]
        if c==1:
            if i+1>=len(word) or word[i+1]!=h:raise ValueError('incomplete unit')
            e.append(0)
        else:
            e.append(c-1)
            if i+1<len(word):
                if word[i+1]!=h:raise ValueError('missing separator')
                if i+2==len(word) or word[i+2]==1:e.append(0)
        i+=2
    if polynomial(h,e)!=word:raise ValueError('outside polynomial codes')
    return e

def compact(h,exponents):
    """Relative coordinates under the 32-line ZW-Delta1."""
    e=list(exponents)
    if not e or any(type(t)!=int or t<0 for t in e) or e!=sorted(e,reverse=True):
        raise ValueError('expected nonempty nonincreasing exponents')
    if e[0]==0:return polynomial(h,e)
    return delta_power(h,e[0])+[j+1 for j in e[1:] if j]+[1,h]*e.count(0)

def parse_compact(h,word):
    s=seed(h)
    if word==s:return [0]
    if word[:h+1]!=s+[h]:raise ValueError('expected duplicate last seed digit')
    i=h+1
    while i<len(word) and word[i]==i-h+1:i+=1
    m=i-h-1
    e=[m] if m else [0,0]
    while i<len(word) and word[i]!=1:
        e.append(word[i]-1); i+=1
    e+=[0]*((len(word)-i)//2)
    if compact(h,e)!=word:raise ValueError('not a relative polynomial')
    return e

def parse_old_power(h,word):
    s=seed(h)
    if s==word:return 0
    if word[:h+1]!=s+[h]:raise ValueError('incorrect prefix')
    rest=word[h+1:]
    if not rest:raise ValueError('coefficient 2')
    if 1 not in rest:j=triangular(len(rest)-1)
    else:
        p=rest.index(1)
        i=len(rest)-p-3
        j=triangular(p-1)+i
    if j<1 or old_power(h,j)!=word:raise ValueError('outside old powers')
    return j

if __name__=='__main__':
    if len(sys.argv)<4 or sys.argv[1] not in ('r','d','read-r','read-d','times','d1','read-d1'):
        raise SystemExit('multiples.py r 6 10  or  d 7 4,3,3,1,0  or  read-d 7 COUNT')
    mode,h=sys.argv[1],int(sys.argv[2])
    v=[int(i) for i in ' '.join(sys.argv[3:]).replace(',',' ').split()]
    if mode=='r':
        j,=v
        out=old_power(h,j)
    elif mode=='times':out=old_multiple(h,*v)
    elif mode=='d1':out=compact(h,v)
    elif mode=='read-d1':out=parse_compact(h,v)
    elif mode=='d':out=polynomial(h,v)
    elif mode=='read-r':out=[parse_old_power(h,v)]
    else:out=parse_delta(h,v)
    print(','.join(map(str,out)))

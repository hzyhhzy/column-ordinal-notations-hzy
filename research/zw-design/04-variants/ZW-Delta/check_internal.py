"""Intrinsic indexing tests using the matrices alone. Python 3.10+.
The only imported rule is bm(A,n,frozen). No translation or ordinal decoder.
"""
from check_examples import bm
import time,sys
Z=(0,0,0)
A=(1,1,0)
T=(1,0,0)
B=(2,1,0)
H=(1,1,1)
N=(2,0,0)

def U(a,d=1):return tuple((x+d,y,z) for x,y,z in a)
def C(m):return (Z,)+(A,)*m
def Q(m):return C(m-1)+(T,) if m else ()
def P(m):return (Z,H)+(A,B)*m
def unit(x):
    return x[:x.index(Z,1)] if len(x)>1 and Z in x[1:] else x

def principal(x,plus):
    if not plus:return (Z,)+U(x)
    m=0
    while Q(m+1)<=x:m+=1
    if m and unit(x)==Q(m):x=x[m+1:]
    return C(m)+U(x)

def index(y,plus):
    assert y and unit(y)==y
    m=0
    if plus:
        while y[m+1:m+2]==(A,):m+=1
    b=U(y[m+1:],-1)
    return Q(m)+b if m and unit(b)<=Q(m) else b

def fixed_word(x,plus):
    if not x or unit(x)!=x:return False
    if not plus:
        return x[:2]==(Z,A) and T not in x
    if x[:2]!=(Z,H):return False
    j=2
    while x[j:j+2]==(A,B):j+=2
    while x[j:j+2]==(A,N):
        j+=1
        while j<len(x) and x[j][0]>=2:j+=1
    return j==len(x)

def fixed_enum(x,plus):
    assert fixed_word(x,plus)
    if not plus:return (Z,A)+U(x,2)
    k=0
    while P(k)<x:k+=1
    return P(k)+(A,)+U(x,2)

def enumerate_below(root,plus,cap):
    a=root
    while a:
        a=tuple(bm(a,cap+1-len(a),plus)[:cap])
        yield a

def accessible(root,target,plus):
    a=root
    n=len(target)
    for i in range(n):
        assert len(a)>i
        while a[i]!=target[i]:
            assert a[i]>target[i]
            b=a[:i+1]
            m=len(bm(b,1,plus))-i
            assert m>0
            a=tuple(bm(b,(n-i+m-1)//m,plus)[:n])
    assert a==target or a[:n]==target

def check(plus,cap):
    top=(Z,H) if plus else (Z,A)
    higher=(Z,H,A,B,N) if plus else (Z,A,B)
    widths=[set() for _ in range(cap+1)]
    tall=[set() for _ in range(cap+1)]
    n=r=count=0
    then=time.monotonic()
    prev=top
    for x in enumerate_below(top,plus,cap):
        n+=1
        y=principal(x,plus)
        assert y<prev and index(y,plus)==x
        prev=y
        assert y and unit(y)==y
        accessible(top,y,plus)
        widths[len(x)].add(len(y))
        if x and unit(x)==x:
            r+=1
            assert principal(index(x,plus),plus)==x
        if n%512==0:assert time.monotonic()-then<180
    prev=higher
    for x in enumerate_below(higher,plus,cap):
        if fixed_word(x,plus):
            count+=1
            y=fixed_enum(x,plus)
            assert y<prev and fixed_word(y,plus)
            accessible(higher,y,plus)
            prev=y
            tall[len(x)].add(len(y)-len(x))
        if count%128==0:assert time.monotonic()-then<180
    for w in range(2,cap+1):
        assert widths[w]==(set(range(w,2*w+1)) if plus else {w+1})
        a={3} if w==2 else set(range(5,2*((w-2)//2)+4,2))
        assert tall[w]==(a if plus else {2}), (w,tall[w],a)
    print('plus',plus,'words incl. empty',n,'single-root',r,'fixed',count)
    print('at width',cap,sorted(widths[-1]),'fixed costs',sorted(tall[-1]),flush=True)

if __name__=='__main__':
    cap=int(sys.argv[1]) if len(sys.argv)>1 else 8
    assert 5<=cap<=10
    for flag in (False,True):check(flag,cap)

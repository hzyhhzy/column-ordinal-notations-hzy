"""Readers and writers for the independent 60-line zw_v.py.
Top is None; lists are sums. E(x) abbreviates phi(1,x).
"""
from zw_v import raw,key,cmp,one,phi,fs,code

def read_r(digits):
    n=len(digits)
    a=raw(None,n)
    for k,v in enumerate(digits):
        while v!=a[k][0]:
            if not 0<v<a[k][0]:raise ValueError('invalid ZW-r digit')
            a=raw(a[:k+1],n-k)[:n]
    return a[:n]

def from_code(seq,reader=read_r):
    data=tuple(seq)
    i=0
    def take(d,k):
        nonlocal i
        x=[]
        while i<len(data) and data[i] in (3*k+1,3*k+2):
            h=data[i]
            i+=1
            if h==3*k+2:
                start=i
                while i<len(data) and data[i]%3==0:i+=1
                t=(None,reader([j//3 for j in data[start:i]]))
            else:
                a=take(d+1,2*d+1)
                b=take(d+1,2*d+2)
                t=(a,b)
                if phi(a,b)!=[t]:raise ValueError('reducible constructor')
            if x and cmp([x[-1]],[t])<0:raise ValueError('increasing summands')
            x.append(t)
        return x
    x=take(0,0)
    if i!=len(data):raise ValueError('unexpected tag')
    return x

def text(x):
    if x is None:return 'TOP'
    s=[]
    for a,b in x:
        if a is None:
            seq=key(b)[1]
            v=('S'+str(len(seq)) if seq==list(range(1,len(seq)+1))
                else ','.join(map(str,seq)))
            s.append('G('+v+')')
        elif not a and not b:s.append('1')
        elif not a:s.append('W('+text(b)+')')
        elif a==one:s.append('E('+text(b)+')')
        else:s.append('V('+text(a)+','+text(b)+')')
    return '+'.join(s) or '0'

def size(x):
    return sum(1+(len(b) if a is None else size(a)+size(b)) for a,b in x)

def islim(x):return x is None or bool(x and x[-1]!=one[0])
def G(n):return [(None,raw(None,n))]
def E(x):return phi(one,x)
def W(x):return phi([],x)
def plus1(x):return x+one

def examples():
    L=G(5)
    O=W(one)
    return {
      'Lambda':L,
      'Lambda^2':W(L+L),
      'Lambda^Lambda':W(W(L+L)),
      'eps(Lambda+1)':E(L+one),
      'eps(Lambda+omega)':E(L+O),
      'eps(Lambda+eps(0))':E(L+E([])),
      'eps(Lambda+eps(omega))':E(L+E(O)),
      'eps(Lambda+eps(omega+1))':E(L+E(O+one)),
      'eps(Lambda+Lambda)':E(L+L),
      'phi(Lambda+1,0)':phi(L+one,[]),
      'phi(Lambda+1,Lambda+1)':phi(L+one,L+one),
      'Gamma(Lambda+1)':[(None,L[0][1]+[(1,[])])],
      'next stage':G(6),
    }

if __name__=='__main__':
    for name,x in examples().items():
        assert code(from_code(code(x)))==code(x)
        print(name,text(x),size(x),','.join(map(str,code(x))))

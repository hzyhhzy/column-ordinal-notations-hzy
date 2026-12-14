"""Exact counts on the common fragment, using GWC-PhiR and ZW-V.
Atoms are eps_(L+eta) for eta<eps0, L=lim(BMS). The operations are
canonical sums and omega-powers. The top of the fragment is also recognized.
See gwc.zh-CN.md for the assumptions on the anchor and the proof.
"""
from support import W,E,G,one,phi,cmp,from_code,code,text
import sys
L=G(5)
TOP=E(L+E([]))
END=[1,3,3,5]

def demand(ok,msg="outside the common normal forms"):
    if not ok:raise ValueError(msg)

def plus(x,y):
    if not y:return x
    k=len(x)
    while k and cmp(x[k-1:k],y[:1])<0:k-=1
    return x[:k]+y

def normal(terms):
    demand(all(cmp([u],[v])>=0 for u,v in zip(terms,terms[1:])),
           "summands are out of order")
    return terms

def tree(x,level=1):
    out=[]
    for a,b in x:
        demand(a==[],"eta must lie below epsilon-zero")
        out.append(level)
        out+=tree(b,level+1)
    return out

def branches(seq):
    if not seq:return
    demand(seq[0]==1 and min(seq)>=1)
    start=0
    for i in range(1,len(seq)):
        if seq[i]==1:
            yield seq[start:i]
            start=i
    yield seq[start:]

def untree(seq):
    return normal([([],untree([k-1 for k in v[1:]])) for v in branches(seq)])

def anchor(eta):
    return E(L+eta) if eta else L

def prefix(a):
    if a==L:return [1,3]
    demand(len(a)==1)
    z,b=a[0]
    demand(z==one and b[:1]==L and len(b)>1)
    return [1,3]+tree(b[1:],3)

def lower_anchor(x):
    while x:
        if x[0][0]!=[]:
            prefix(x[:1])
            return x[:1]
        x=x[0][1]
    return []

def to_g(x):
    if x==TOP:return END.copy()
    out=[]
    for t in normal(x):
        a,b=t
        if a!=[]:
            out+=prefix([t])
            continue
        p=lower_anchor(b)
        if not p:
            out+=[1]+tree(b,2)
        else:
            demand(p!=b,"fixed point must be contracted")
            rest=b[1:] if b[:1]==p else b
            out+=prefix(p)+[k+1 for k in to_g(rest)]
    return out

def parse_g(seq):
    result=[]
    for w in branches(seq):
        if len(w)==1 or w[1]==2:
            q=W(untree([k-1 for k in w[1:]]))
        else:
            demand(w[1]==3)
            i=2
            while i<len(w) and w[i]>=3:i+=1
            p=anchor(untree([k-2 for k in w[2:i]]))
            q=W(plus(p,parse_g([k-1 for k in w[i:]])))
        result+=q
    return normal(result)

def from_g(seq):
    w=list(seq)
    if w==END:return TOP
    x=parse_g(w)
    demand(to_g(x)==w,"not a canonical common GWC count word")
    return x

def main():
    if len(sys.argv)<3 or sys.argv[1] not in ('g','v'):
        raise SystemExit('gwc_bridge.py g 1,3,3,4,3  or  gwc_bridge.py v 1,4,8,3,6,9,12,15,7')
    w=[int(z) for z in ' '.join(sys.argv[2:]).replace(',',' ').split()]
    if w==[0]:w=[]
    x=from_g(w) if sys.argv[1]=='g' else from_code(w)
    g=to_g(x)
    demand(from_g(g)==x)
    print('GWC-PhiR',','.join(map(str,g)) or '0')
    print('ZW-V',text(x))
    print('ZW-V code',','.join(map(str,code(x))) or '0')

if __name__=='__main__':main()

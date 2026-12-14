"""Translate between the two ZW-V controls on the documented common labels.
The seed rule is conditional on the ZW-r seed theorem. To add a different
epsilon anchor, pass its *raw count word* on the source side to trusted.
No recognition of arbitrary epsilon points is claimed.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'ZW-Delta'))
from bridge import to_delta,to_r
from zw_delta import fs as step_delta,key as delta_key
from check_delta import read as parse_delta
from support import read_r,from_code,text,size,examples,G,W,E
from zw_v import fs,raw,phi,cmp,code,one

def read_d(w):
    return list(zip(w,parse_delta(w)))
def delta(a,n):
    z=step_delta(None if a is None else [c for _,c in a],n)
    return list(zip(delta_key(z)[1],z))
def digits(z):return [t[0] for t in z]

def translate(x,reverse=False,trusted=()):
    if x is None:raise ValueError('external TOP is not an ordinary ordinal')
    result=[]
    for a,b in x:
        if a is not None:
            result.append((translate(a,reverse,trusted),translate(b,reverse,trusted)))
            continue
        w=digits(b)
        k=len(w)
        while k and w[k-1]==1:k-=1
        r=w[:k]
        if k and tuple(r) not in trusted and not (
                r==list(range(1,k+1)) and k>=(6 if reverse else 5)):
            raise ValueError('a certificate that the label is an epsilon point is needed: '+str(r))
        changed=(to_r if reverse else to_delta)(r) if k else []
        q=changed+w[k:]
        target=(read_r if reverse else read_d)(q)
        result.append((None,target))
    return result

def occurrences(x):
    return sum((int(any(v!=1 for v in digits(b))) if a is None else
                occurrences(a)+occurrences(b)) for a,b in x)

def check():
    pairs=[]
    for h in range(5,15):
        z=G(h)
        u=z+one
        for _ in range(15):
            pairs.extend((u,W(u),E(u),phi(u,u)))
            u=phi(u,[])
    pairs+=list(examples().values())
    pairs.append(G(0))
    n=0
    for x in pairs:
        y=translate(x)
        assert size(y)==size(x)+occurrences(x)
        assert code(translate(y,True))==code(x)
        assert code(from_code(code(y),read_d))==code(y)
        n+=1
    # The two fundamental sequences agree on the displayed cofinal stem.
    for h in range(5,15):
        r=G(h)[0][1]
        a=[(None,r+[(1,[])])]
        b=translate(a)
        for j in range(1,33):
            u=fs(a,j)
            v=fs(b,j,delta)
            assert code(translate(u))==code(v)
            assert size(u)==2*(h+1)+j and size(v)==2*(h+2)+j
    for k in range(0,len(pairs)-1):
        x,y=pairs[k:k+2]
        assert cmp(x,y)==cmp(translate(x),translate(y))
    for bad in (G(2),G(3),G(4)):
        try:translate(bad)
        except ValueError:pass
        else:raise AssertionError('unsupported point was accepted')
    print('round trips',n,'cofinal terms',320,'unknown labels rejected')

if __name__=='__main__':
    if len(sys.argv)==1:check()
    else:
        if sys.argv[1] not in ('r','d'):raise SystemExit('transfer.py r|d CODE')
        reverse=sys.argv[1]=='d'
        seq=[int(v) for v in ' '.join(sys.argv[2:]).replace(',',' ').split()]
        x=from_code(seq,read_d if reverse else read_r)
        y=translate(x,reverse)
        print('input',text(x))
        print('output',text(y))
        print(','.join(map(str,code(y))))

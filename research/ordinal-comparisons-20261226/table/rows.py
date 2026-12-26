"""Generate lower calibration rows from actual SRPD paths and the two ARD engines."""
import json
from pathlib import Path
import sys

path = Path(__file__).resolve().parent
for n in ('SRPD', 'ARD', 'ARD2'):
    sys.path.insert(0, str(path.parents[2] / 'notations' / n))
import srpd
import ard
import ard2

P = [1,2,4,8,4,1,2,9,38,4]
targets = {
    'beta':P[:5],
    'beta^w':P+[3],
    'eps':P+[4],
    'sib':P+[5,12,41,42],
    'plus1':P+[5,12,42],
    'plus2':P+[5,12,43],
    'plus3':P+[5,12,44],
    'plusw1':P+[5,12,45],
    'twice':P+[5,12,45,7],
    'cube':P+[6],
    'd44':P+[12,42,44],
    'E':P[:5]+[2],
    'E1':P[:-1]+[9],
}

def address(t):
    s = srpd.expand(srpd.INITIAL,5)
    indices=[5]
    while srpd.counts(s)!=t:
        for i in range(0,20):
            y=srpd.expand(s,i)
            if srpd.counts(y)>=t:
                assert y!=s
                indices.append(i)
                s=y
                break
        else:
            raise ValueError((t,s,indices))
        assert len(indices)<300, (t,indices)
    return s,indices

def rows(g):
    return [[(p,k) for k,p in enumerate(c,1) if k==len(c) or p!=c[k]] for c in g]

def mn(g):
    return ''.join('('+';'.join(f'{p}:{k}' for p,k in c)+')' for c in rows(g))

def cols(g):
    return ((),)+tuple(tuple((0,p,k-1) for p,k in c) for c in rows(g))

def emit(t):
    g,idx=address(t)
    assert srpd.valid(g) and srpd.counts(g)==t
    c= ((),(),((0,1,1),))
    a=ard.AnchoredRows(c)
    b=ard2.ARD2(c)
    x=srpd.INITIAL
    history=[]
    for j,k in enumerate(idx):
        x=srpd.expand(x,k)
        i= k if j else k-1
        a=a.fs(i)
        b=b.fs(i)
        assert a.columns==b.columns==cols(x)
        history.append([i,mn(x)])
    assert g==x and str(a)==str(b)
    return dict(counts=','.join(map(str,t)),srpd=srpd.display(g),address=idx,ard=str(a),mn=mn(g),history=history)

if __name__=='__main__':
    d={key:emit(t) for key,t in targets.items()}
    assert srpd.display(srpd.expand(address(targets['E'])[0],1))==d['E1']['srpd']
    for k,v in d.items():
        print(k,len(v['address']),v['mn'])
    (path/'rows.json').write_text(json.dumps(d,ensure_ascii=False,indent=1)+'\n',encoding='utf8')

"""Independent original GWC-PhiR expansion vs the proposed transfer.
python -B -S check_gwc.py 8
"""
from gwc_bridge import L,TOP,END,tree,untree,anchor,plus,to_g,from_g
from support import E,W,one,code,size,cmp,fs
from reference.gwc_phi import counts,expand,via
import random,sys,time

root=via(4,2,2)
assert list(counts(root))==END

def reach(q):
    x=root
    for i,c in enumerate(q):
        assert len(x)>i
        while counts(x)[i]!=c:
            assert 1<=c<counts(x)[i],q
            x=expand(x[:i+1],len(q)-i)[:len(q)]
            assert len(x)>i
    assert list(counts(x[:len(q)]))==q
    return x[:len(q)]

def examine(x,grid=0):
    v=to_g(x)
    assert from_g(v)==x
    a=reach(v)
    if x==TOP:return
    g,s=len(v),size(x)
    assert 2*s<=7*g and 4*g<=4*s+s*s
    if grid:
        assert x==L or x[0][0]==one
        eta=[] if x==L else x[0][1][1:]
        assert v==[1,3]+tree(eta,3)
        b=reach(to_g(E(L+eta+one)))
        for j in range(grid):
            p=expand(b,j)
            want=fs(E(L+eta+one),j)
            assert list(counts(p))==to_g(want)
            assert from_g(counts(p))==want
            assert len(p)==(len(v))*(1+j)
            assert size(want)==(s if j==0 else 2*s+j)
        if eta and eta[-1]!=one[0]:
            for j in range(5):
                assert list(counts(expand(a,j)))==to_g(fs(x,j))

def sweeps(n):
    a=root
    found=passed=0
    prev=TOP
    while a:
        a=expand(a,n-len(a)+1)[:n]
        v=list(counts(a))
        found+=1
        try:x=from_g(v)
        except ValueError:continue
        assert x!=TOP and cmp(prev,x)>0 and to_g(x)==v
        prev=x
        passed+=1
        if not found%128:assert time.monotonic()-start<120
    print('reached below endpoint incl zero',found,'in common fragment',passed)
    return passed

def main(n):
    examine(TOP)
    for j in range(14):
        assert list(counts(expand(root,j)))==to_g(fs(TOP,j))
    # Translation of a value need not commute with every fundamental sequence.
    u=W(W(L+one))
    assert to_g(u)==[1,3,2,4,3]
    assert from_g(counts(expand(reach(to_g(u)),0)))==W(L+L)
    assert fs(u,0)==L
    reached=sweeps(n)
    assert reached>=n
    r=random.Random(4365)
    low=[[],one]
    for i in range(1200):
        p=r.choice(low)
        v=W(p) if r.randrange(2) else plus(p,r.choice(low))
        if size(v)<10:low.append(v)
    unique={tuple(tree(t)):t for t in low}
    bank=[one,L]
    for t in unique.values():
        assert untree(tree(t))==t
        p=anchor(t)
        examine(p,9)
        bank.append(p)
    print('different eta',len(unique),'paired terms',len(unique)*9)
    cnt=0
    for i in range(1000):
        v=r.choice(bank)
        x=W(v) if r.randrange(2) else plus(v,r.choice(bank))
        if size(x)<=55 and len(to_g(x))<=64:
            examine(x)
            bank.append(x)
            cnt+=1
        assert time.monotonic()-start<150
    print('random sums and powers',cnt)
    for k in range(0,25):
        p=anchor(one*k)
        examine(p,15)
        assert list(counts(expand(via(4,2,2,1),k)))==to_g(E(L+one*(k+1)))
    print('OK',round(time.monotonic()-start,3),'seconds')
if __name__=='__main__':
    start=time.monotonic()
    n=int(sys.argv[1]) if len(sys.argv)>1 else 7
    assert 5<=n<=9
    main(n)

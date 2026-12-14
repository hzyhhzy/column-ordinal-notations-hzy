"""Independent checks of the two-way BMS translation. python -B check_bridge.py [--full].
No third-party packages, files, subprocesses or network."""
import sys,hashlib,json
from collections import Counter
from bridge import (pi_to_bms,bms_to_pi,numeric,recover,dense,sparse,shorten_bms,expand_bms,
                    extra,cc,pi_word,bms_fs,projected_child,bms_read,show,parse_matrix)
from support import counts,gen,read,fs

if not __debug__:raise RuntimeError('Run without -O')
full='--full' in sys.argv
stats=Counter()
H=hashlib.sha256()

def numeric_fs(M,n):
    """Numeric BMS, computed by deciding ancestry and adding i times each row lift."""
    if not M or not M[-1] or n==0:return M[:-1]
    R=recover(M)
    r=len(M[-1])-1
    p=R[-1][-1]
    def get(j,t):
        return M[j][t] if t<len(M[j]) else 0
    def above(j,t):
        while j>p and t<len(R[j]):j=R[j][t]
        return j==p
    delta=tuple(M[-1][t]-get(p,t) for t in range(r))
    assert all(d>0 for d in delta)
    out=list(M[:-1])
    for k in range(1,n+1):
        for j in range(p,len(M)-1):
            v=[get(j,t)+(delta[t]*k if t<r and above(j,t) else 0)
               for t in range(max(r,len(M[j])))]
            while v and not v[-1]:v.pop()
            assert 0 not in v
            out.append(tuple(v))
    return tuple(out)

def ordinary(maxwidth,rows):
    """Generate *from the numeric side*, using its own expansion routine."""
    def go(j,S):
        while j<len(S):
            y=S[:j+1]
            yield y
            if len(y)<maxwidth:yield from go(j+1,S)
            if not y[-1]:break
            S=numeric_fs(y,maxwidth-j)[:maxwidth]
    yield ()
    yield ((),)
    if maxwidth>=2:yield from go(1,((),(1,)*rows))

def adj(B):
    used={p for x in B for p in x}
    for j,y in enumerate(B[1:],1):
        x=B[j-1]
        if y and y[0]==j-1:continue
        assert j-1 not in used,(B,j)
        assert x>y or (x==y and j not in used),(B,j)

def verify(P,origin,checkmore=False):
    A=dense(P)
    B,k=shorten_bms(A)
    M=numeric(B)
    assert expand_bms(B)==A and sparse(A)==P,(A,B)
    assert recover(M)==B
    assert bms_read(cc(B))==B
    C=pi_word(B)
    assert tuple(C[i] for i in k)==cc(B)
    assert len(B)<=len(C)<=len(B)+sum(map(len,B))
    assert C==cc(A)
    if checkmore:
        assert read(C)==P and counts(P)==C
        assert pi_to_bms(C)==M and bms_to_pi(M)==C
        assert parse_matrix(show(M))==M
    adj(B)
    H.update(json.dumps([C,M],separators=(',',':')).encode('ascii')+b'\n')
    stats[origin]+=1
    for n in ((0,1,2,3,5,9) if checkmore else (0,1,2)):
        T=fs(P,n)
        Y=dense(T)
        D,v=shorten_bms(Y)
        L=bms_fs(B,n)
        R=bms_fs(B,n+1)
        assert D==projected_child(B,n),(B,n,L,D,R)
        assert expand_bms(D)==Y
        assert D[:len(L)]==L and len(L)<=len(D)<=len(L)+1
        Z=expand_bms(L)
        assert Y[:len(Z)]==Z
        if D==L:stats['same']+=1
        elif D==R:stats['next']+=1
        else:
            assert len(R)>len(L) and D[-1]==R[len(L)][:len(D[-1])]
            assert cc(L)<cc(D)<cc(R)
            stats['between']+=1
        if checkmore or n==2:
            assert numeric(L)==numeric_fs(M,n)
            assert recover(numeric(D))==D
            if checkmore:
                assert bms_read(cc(D))==D
                assert numeric(Y)==numeric_fs(numeric(A),n)
                assert counts(T)==pi_word(D)
                assert read(counts(T))==T
            stats['numeric']+=1

def anchors():
    assert pi_to_bms(())==()
    for s in ('(0)(1)(2)','(0)(1,1)(2,2)','(0)(1,1)(2,1)(3,1)','(0)(1,1,1)(1,1)(2,1)(1,1)(2,1)'):
        M=parse_matrix(s)
        assert pi_to_bms(bms_to_pi(M))==M
    q=(1,2,3,4,3,4,5,3,4,5)
    assert show(pi_to_bms(q))=='(0)(1,1,1)(1,1)(2,1)(1,1)(2,1)'
    assert show(pi_to_bms((1,2,3,3,4,6)))=='(0)(1,1)(2,2)'
    for h in (2,3,4,7,10,15):
        for m in (1,2,4):
            for w in (2,3):
                C=tuple(range(1,h+2))+tuple(range(3,3+2*w-1))*m
                M=(((),(1,)*h) if h>=3 else ((),))+tuple((i,1) for i in range(1,w+1))*m
                assert bms_to_pi(M)==C and pi_to_bms(C)==M
                verify(read(C),'family',True)
    for s in ('(1)','(0)(2)','(0)(1)(1,1)','(0)(0)(1)','(0)(1,0,1)','(0)(1,1)(3,1)'):
        try:bms_to_pi(parse_matrix(s))
        except ValueError:continue
        raise AssertionError(s)
    for C in ((1,3),(1,4),(1,2,4),(1,1,2)):
        try:pi_to_bms(C)
        except ValueError:continue
        raise AssertionError(C)
    print('families and parsing passed',flush=True)

anchors()
for i,P in enumerate(gen(12 if full else 8,2)):
    if P==((),(((1,),0),)):continue  # top endpoint lambda itself
    verify(P,'Pi',i%101==0 or len(P)<=5)
    if i%20000==19999:print('from Pi',i+1,flush=True)
for j,M in enumerate(ordinary(7 if full else 5,5 if full else 4)):
    B=recover(M)
    P=sparse(expand_bms(B))
    assert read(pi_word(B))==P
    assert shorten_bms(dense(P))[0]==B
    verify(P,'BMS',j%37==0 or len(M)<=4)
    if j%20000==19999:print('from BMS',j+1,flush=True)
print(json.dumps(dict(stats),sort_keys=True))
print(H.hexdigest())

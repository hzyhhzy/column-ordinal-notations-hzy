"""Finite cross-checks for single.md and witness.md, using the raw rule only."""
from collections import Counter
from fold_p4 import gate, focus, fs
from reader import counts, decode

rows=Counter()

def path(a,*tail):
    W=fs(None,a)
    for k in tail: W=fs(W,k)
    return W

def expose(W):
    D=W[-1][0][2][0]
    assert len(D)==1
    (h,E),=D
    return focus(h,*E)

def profile(E):
    P,A=E
    d={i:set() for i,a in enumerate(P) if a>0}
    for g,(Q,F),f,b in A:
        for i in d:
            if i<b and Q[i]>0 and f[i]==i:
                # one entry per original save, not per transported alias
                d[i].add((g,len(F)))
    return list(d.values())

def follow(W,letter,m):
    out=expose(W)
    if letter=='end':
        assert not out
        rows['end']+=1
        return
    assert len(out)==1
    h,E=out[0]
    assert h==1
    levels=tuple(x for x in E[0] if x>0)
    d=profile(E)
    r,s=(1,1),(1,2)
    if letter=='X':
        assert levels==(2,) and d==[set()]
    elif letter=='Z':
        assert levels==(2,1) and d==[{r},{s}]
    elif letter=='J':
        assert levels==(2,1,1) and d==[{r,s},{s},set()]
    else:
        assert levels==(2,1) and not d[1]
        p={k for g,k in d[0] if not g}
        assert {(g,j) for g,j in d[0] if g}==({r,s} if letter=='V' else {r})
        assert len(p)==m
        if p: assert max(p)-min(p)==m-1
        i,S=gate(*E)
        assert i==0 and S[-1][0]==(m==0)
        if m: assert len(S[-1][1][1])==max(p)
    rows[letter]+=1

def checkJ(n,k):
    W=path(5,2,3)
    follow(W,'J',0)
    W=fs(W,n)
    for m in reversed(range(n)):
        follow(W,'V',m)
        W=fs(W,1+(n+k+m)%3)
    follow(W,'Z',0)
    W=fs(W,k)
    for t in reversed(range(k)):
        follow(W,'Y',t)
        W=fs(W,1+(n+k+t)%3)
    follow(W,'X',0)
    follow(fs(W,k),'end',0)
    rows['J paths']+=1

def check4(n,k,l):
    W=path(4,4,n,k,l)
    c=(3,)*3+(2,)*(n-1)+(1,)+(2,)*(k-1)+(1,)+(2,)*l
    assert counts(W)==c
    # Each positive return represents a successor exponent until the end.
    for i in reversed(range(n)):
        (h,E),=expose(W)
        assert h==1 and gate(*E)[0]<=0
        W=fs(W,1)
        rows['single links']+=1
    assert not expose(W)
    rows['single paths']+=1

def checkA(n):
    W=path(5,2,3,2,1,1,1)
    assert counts(W)==(4,3,3,2,1,1,1,2)
    follow(W,'Y',0)
    W=fs(W,n)
    c=(4,3,3,2,1,1,1,1)+(2,)*n
    assert counts(W)==c
    follow(W,'X',0)
    follow(decode(c),'X',0)
    follow(fs(W,1),'end',0)
    rows['A paths']+=1

if __name__=='__main__':
    for n in range(1,13):
        checkA(n)
        for k in range(1,11):
            checkJ(n,k)
            for l in (1,2,5): check4(n,k,l)
    print(dict(rows))

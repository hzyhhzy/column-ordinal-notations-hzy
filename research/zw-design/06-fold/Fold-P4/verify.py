"""Single-process cross-check for Fold-P4. Run: python -B -S verify.py [file.jsonl].
Optional JSON lines are test vectors for verify.cjs. The finite tests are not proofs.
"""
import itertools
import json
import random
import sys
from collections import Counter as Stats

import fold_p4 as R
from reader import O, fs, same, counts, decode, down, Counter, expand

stats=Stats()
class Large(Exception): pass

# Deterministic cap on the number of traversed inner-word edges per test.
rawlower=Counter.lower
fuel=0
def bounded(self,w):
    global fuel
    fuel+=1
    if fuel>30000: raise Large
    return rawlower(self,w)
Counter.lower=bounded


def ensure(E):
    P,A=E
    if len(P)>500 or len(A)>500 or len(A)*len(P)>12000:
        raise Large

# Independent returns, including the upper bound b for eligible positions.
def active(E):
    P,A=E
    return [(x,[j for j,(_, (Q,_),f,b) in enumerate(A)
                if x<b and Q[x]>0 and f[x]==x]) for x,p in enumerate(P) if p>0]

def move(E,i,j):
    P,A=E
    h,(Q,F),f,b=A[j]
    assert i<b and Q[i]==P[i]>0 and f[i]==i and P[:i]==Q[:i]
    L=list(Q)
    u=[]
    for x,a in enumerate(P):
        if x<i: u.append(x)
        elif abs(a)<P[i] and x in f: u.append(f.index(x))
        else:
            u.append(len(L))
            L.append(-abs(a))
    assert len(set(u))==len(P)
    assert all(abs(L[u[x]])==abs(p) for x,p in enumerate(P))
    E2=tuple(L),F+tuple((g,B,tuple(u[x] for x in t),k) for g,B,t,k in A)
    return h,E2

original=R.focus
work=0
def limited(h,P,A,wide=False):
    global work
    ensure((P,A))
    work+=len(A)*max(1,len(P))+1
    if work>1500000: raise Large
    H=original(h,P,A,wide)
    if len(H)>180: raise Large
    return H
R.focus=limited

def steps(h,E,wide=False,prev=-1):
    ensure(E)
    if h: return [(h,E,[])]
    P,A=E
    i,J=next(((x,y) for x,y in reversed(active(E)) if y),(-1,[]))
    if i<0:
        assert len(active(E))<=1
        return []
    assert i>prev
    assert any(A[j][0]>0 for j in J)
    wide=wide or i==0
    choices=J[-1:]
    if wide and len(J)>1:
        if len(J)>90: raise Large
        def same_args(a,d):
            g,C,m,_=A[a]
            z,B,f,_=A[d]
            return C is B and g==z and all(m[k]==f[k] for k,x in enumerate(C[0]) if abs(x)<P[i])
        def smaller(r,s):
            g,C,m,_=A[r]
            _,(_,L),f,_=A[s]
            if len(L)<=len(C[1]): return False
            return any(T is C and a==g and i<b and t[i]==i and
                all(m[k]==f[t[k]] for k,x in enumerate(C[0]) if abs(x)<P[i]) for a,T,t,b in L)
        reps=[]
        for r in J:
            if any(same_args(r,s) for s in reps): continue
            reps.append(r)
            if same_args(r,J[-1]) or any(smaller(r,s) for s in J):continue
            choices.append(r)
    if len(choices)>1:stats['multiple cuts']+=1
    out=[]
    for t in choices:
        g,F=move(E,i,t)
        if not g:
            assert A[t][3]>i
            stats['bounded returns']+=1
        for z,B,route in steps(g,F,wide,i):
            out.append((z,B,[str(i)]+route))
            if len(out)>180:raise Large
    assert out
    return out

def details(X,last):
    D,Z=X
    h,E=D[0]
    ensure(E)
    P,A=E
    for g,(Q,F),f,b in A:
        assert len(f)==len(set(f))==len(Q)
        assert b<=len(Q)
        for j,x in enumerate(f):
            assert abs(Q[j])==abs(P[x])
            if Q[j]>0 and P[x]>0:
                assert x==j
    pairs=active(E)
    i,J=next(((x,y) for x,y in reversed(pairs) if y),(None,[]))
    q=dict(h=h,width=len(D),base=bool(Z),levels=[P[x] for x,_ in pairs],slots=str(len(P)),saved=str(len(A)),
           cut=None if i is None else str(i),candidates=str(len(J)),choices=str(len(J)),
           live=[dict(i=str(x),layer=P[x],active=str(len(y))) for x,y in pairs])
    states=[]
    idx=-1
    for j,(g,T) in enumerate(D):
        branches=steps(g,T)
        if branches and idx==-1:idx=j
        states+=branches
        if len(states)>180:raise Large
    v=[s[:2] for s in states]
    assert same(v,[r for g,F in D for r in R.focus(g,*F)])
    stats['positive endpoints']+=len(v)
    if len(v)>1:stats['multi-state']+=1
    if len(set(s[0] for s in v))>1: stats['mixed heights']+=1
    if last:
        q['paths']=[dict(g=g,levels=[x for x in F[0] if x>0],
            cut=next((str(x) for x,y in reversed(active(F)) if y),None),saved=str(len(F[1]))) for g,F in v]
    g,F,route=states[0] if states else (0,E,[])
    stats['longest route']=max(stats['longest route'],len(route))
    q.update(target=g,steps=len(route),route=route,which=idx,targetLive=[x for x in F[0] if x>0],
        targetSaved=str(len(F[1])),targetSlots=str(len(F[0])),targetChoices=next((str(len(y)) for x,y in reversed(active(F)) if y),'0'))
    return q

def packed(c):
    if c is None: return c
    return [v if v<2**53 else str(v) for v in c]

def sample(A,c,idx,check_all=False):
    assert same(A,decode(c)),('decode',c)
    extra=[]
    if A is not None:
        for j,C in enumerate(A):
            if C and len(C[0])==3:
                p,_,X=C[0]
                extra.append(dict(j=j,p=p,**details(X,j==len(A)-1)))
    z={'c':packed(c),'arms':extra,'fs':[]}
    prev=None
    for n in idx:
        B=fs(A,n)
        if B is not None and len(B)>140: raise Large
        b=counts(B)
        if A:
            assert b<c
            assert b[:len(c)-1]==c[:-1]
            if A[-1] and n: assert b[len(c)-1]==c[-1]-1
            if prev is not None:
                if A[-1]: assert len(b)>len(prev) and prev==b[:len(prev)]
                else: assert b==prev
        if check_all or (len(b)<24 and n<=2):
            assert same(B,decode(b)),('recover',c,n,b)
            stats['decodes']+=1
        z['fs'].append([n,packed(b)])
        prev=b
    return z

def brute(A):
    c=counts(A)
    if not A or c[-1]>110: return
    j=len(A)-1
    ct=Counter(A)
    B=A
    for z in range(c[-1],0,-1):
        assert same(ct.pick(j,z),B[-1]),('pick',c,z)
        stats['same width']+=1
        if z>1:
            B=fs(B,1)[:j+1]
            assert counts(B)==c[:-1]+(z-1,)
    assert B[-1]==O

def series():
    yield None
    yield ()
    for h in range(1,12):
        yield fs(None,h)
    for c in [(1,2,4),(1,2,4,6),(1,2,4,6,7),(1,2,4,6,8),(1,2,4,7),(1,2,4,8),
              (1,3,2,4,4),(1,3,2,4,4,5,6),(1,3,2,4,4,5,6,8),
              (2,1,6,2,7,4),(3,1,6,2,7,4)]:
        yield decode(c)
    for k in range(3,9):
        yield decode((1,k))
    for h,d in ((3,4),(4,5),(5,5),(6,5),(7,5),(8,6)):
        for path in itertools.product((1,2,3),repeat=d):
            A=fs(None,h)
            try:
                for i in path:
                    A=fs(A,i)
                    yield A
            except Large:
                stats['capped paths']+=1
    for path in [(5,2,3,2,1,1,1,9,1,1),(5,2,3,1,1,8,1,1,1,1),
                 (6,2,3,1,1,2,1,1,1,1,1),(6,2,2,3,1,1,1,1,1,1,1),
                 (5,3,2,3,1,1,1,1),(7,2,2,2,3,1,1,2,1,1,1,1,1)]:
        A=None
        for n in path:
            A=fs(A,n)
            yield A
    randomizer=random.Random(20261214)
    for _ in range(720):
        h=randomizer.randrange(2,10)
        A=fs(None,h)
        try:
            for i in range(randomizer.randrange(5,18)):
                n=randomizer.choice((0,1,1,1,1,2,2,3,4))
                if not A or len(A)>34: break
                A=fs(A,n)
                if len(A)<=40: yield A
        except Large:
            stats['capped paths']+=1

def special():
    for n in range(1,28):
        assert expand((1,3),n)==tuple(2**i for i in range(n+1))
        assert expand((3,),n)==(2,)*n
        x=expand((2,),n)
        assert x[1::2]==tuple(8*i+3*i*(i-1)//2 for i in range(1,n+1))
        if n<10:
            A=fs(fs(None,2),n)
            for _ in range(5): A=fs(A,1)
            assert counts(A)==x[:-1]+(x[-1]-5,)
        stats['families']+=1
    for n in range(1,7):
        for base in [(2,)*n,(3,)]:
            A=decode(base+(1,6,2,7,4))
            for m in range(6):
                b=counts(fs(A,m))
                assert b==base+(1,6,2,7)+sum(((j+2,j+7) for j in range(1,m+1)),())
                stats['epsilon']+=1
    for bad in [(0,),(2,3),(1,1,3),(1,2,9),(3,4),(1,3,2,8),(-1,3)]:
        try: decode(bad)
        except ValueError: continue
        raise AssertionError(('accepted',bad))

def verify(out):
    global fuel,work
    special()
    seen=set()
    for A in series():
        fuel=work=0
        try:
            c=counts(A)
            if c in seen: continue
            seen.add(c)
            if c is not None and (len(c)>48 or max(c,default=0)>10**35): continue
            row=sample(A,c,(0,1,2,3,5) if len(seen)<=80 else (0,1,2,4),len(seen)<=55)
            if A and len(c)<=14 and len(seen)%3==0: brute(A)
        except Large:
            stats['capped samples']+=1
            continue
        if out: print(json.dumps(row,separators=(',',':')),file=out,flush=True)
        stats['cases']+=1
        stats['steps']+=len(row['fs'])
        stats['arms']+=len(row['arms'])
    print(dict(sorted(stats.items())))
    assert stats['cases']>=1000

if __name__=='__main__':
    if len(sys.argv)>1:
        with open(sys.argv[1],'w',encoding='utf8') as file: verify(file)
    else: verify(None)

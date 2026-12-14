"""Single-process cross-check for Fold-P2. Run: python -B -S verify.py [file.jsonl].
Optional JSON lines are test vectors for verify.cjs. The finite tests are not proofs.
"""
import itertools
import json
import random
import sys
from collections import Counter as Stats

import fold_p2 as R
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

# Slow, separate implementation using the two coordinate clauses as written.
def active(E):
    P,A=E
    return [(x,[j for j,(_, (Q,_),f) in enumerate(A)
                if x<len(Q) and Q[x]>0 and f[x]==x]) for x,p in enumerate(P) if p>0]

def move(E,i,j):
    P,A=E
    h,(Q,F),f=A[j]
    assert Q[i]==P[i]>0 and f[i]==i and P[:i]==Q[:i]
    u={x:x for x in range(i)}
    for y,x in enumerate(f):
        if abs(Q[y])<P[i]:
            assert u.setdefault(x,y)==y
    L=list(Q)
    for x in range(len(P)):
        if x not in u:
            u[x]=len(L)
            L.append(-abs(P[x]))
    assert len(set(u.values()))==len(P)
    assert all(abs(L[u[x]])==abs(p) for x,p in enumerate(P))
    E2=tuple(L),F+tuple((g,B,tuple(u[x] for x in t)) for g,B,t in A)
    return h,E2

original=R.joins
def limited(E):
    ensure(E)
    for t in original(E):
        ensure(t[1])
        yield t
R.joins=limited

def details(E):
    ensure(E)
    P,A=E
    for _,(Q,_),f in A:
        assert len(f)==len(set(f))==len(Q)
        for j,x in enumerate(f):
            assert abs(Q[j])==abs(P[x])
            if Q[j]>0 and P[x]>0:
                assert x==j
    pairs=active(E)
    i,J=next(((x,y) for x,y in reversed(pairs) if y),(None,[]))
    q=dict(levels=[P[x] for x,_ in pairs],slots=str(len(P)),saved=str(len(A)),
           cut=None if i is None else str(i),candidates=str(len(J)),choices=str(len(J) or int(bool(A))),
           live=[dict(i=str(x),layer=P[x],active=str(len(y))) for x,y in pairs])
    if len(J)<15 and len(A)*len(P)*len(J)<16000:
        got=tuple(R.joins(E))
        assert same(got,tuple(move(E,i,j) for j in reversed(J)))
        stats['joins']+=len(got)
    return q

def follow(E):
    route=[]
    g=0
    while not g:
        ensure(E)
        i,J=next(((x,y) for x,y in reversed(active(E)) if y),(None,[]))
        if not J: break
        route.append(str(i))
        g,E=move(E,i,J[-1])
    q=details(E)
    stats['longest focus']=max(stats['longest focus'],len(route))
    stats['joins in focus']+=len(route)
    return dict(target=g,steps=len(route),route=route[:64],targetLive=q['levels'],
                targetSaved=q['saved'],targetChoices=q['choices'])

def packed(c):
    if c is None: return c
    return [v if v<2**53 else str(v) for v in c]

def sample(A,c,idx,check_all=False):
    assert same(A,decode(c)),('decode',c)
    extra=[]
    if A is not None:
        for j,C in enumerate(A):
            if C and len(C[0])==4:
                p,_,h,E=C[0]
                q=details(E)
                if not h: q.update(follow(E))
                extra.append(dict(j=j,p=p,h=h,**q))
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
    randomizer=random.Random(20261214)
    for _ in range(260):
        h=randomizer.randrange(2,10)
        A=fs(None,h)
        try:
            for i in range(randomizer.randrange(4,12)):
                n=randomizer.choice((0,1,1,2,3,4))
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
    global fuel
    special()
    seen=set()
    for A in series():
        fuel=0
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

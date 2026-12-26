"""Experiments on low rows, external owners, and cuts in a single arm."""
from birth import init,high_case,root
from cold import stack
from grade import owners,ancestors
from check_y import linked
import packets as p
from fan import trace
from random import Random
from collections import Counter
import sys
rng=Random(593631)
freq=Counter()
known={}
def table(T,i=3,j=10**6):
    (G,F,L,B),K=T
    print("blocks",B)
    for x,(P,H) in enumerate(G[:j]):
        if x>=i:print(x,"K",K[x],"D",F.get(x,"-"),P,H,owners(G,x))

def note(T,tag,*detail):
    freq[tag]+=1
    if tag not in known:
        known[tag]=T,detail

def h_check(G,F,K,x,k):
    P=G[x][0]
    for q,y in enumerate(P[1:k],1):
        assert K[y]>q or (K[y]==q and F[y] is None)
        if len(P)>k:
            if K[y]!=k or F[y] is None or root(G,y,k)!=root(G,x,k):
                note(((G,F,[],[]),K),'split',x,q,y)
            if q==k-1:assert K[y]==k and F[y] is not None and root(G,y,k)==root(G,x,k)
    return True

def check(T):
    S,K=T
    G,F,_,B=S
    note(T,'steps')
    for x,D in F.items():
        P=G[x][0];k=K[x]
        assert h_check(G,F,K,x,k)
        if D is None or D==-1:continue
        note(T,('D','frozen' if F[D] is None else 'open',(K[D]>k)-(K[D]<k)),x,D)
        for q,y in enumerate(P[1:],1):
            if q>=k:
                assert K[y]==k and F[x]==F[y] and root(G,x,k)==root(G,y,k)
            elif K[y]<q:note(T,'lowtohot',x,q,y)
            elif K[y]==q and F[y] is not None:note(T,'lowtoopen',x,q,y)
            elif K[y]>=k and F[y] is not None and root(G,x,k)!=root(G,y,K[y]):
                note(T,('lowtouphigh',(K[y]>k)),x,q,y)
    for y,(P,H) in enumerate(G):
        for q,x in enumerate(P[1:],1):
            for c in ancestors(G,y,q-1):
                if c<=x:break
                if not linked(G,x,c,q):
                    note(T,'sweep',y,q,x,c)
                    if c in F:note(T,'rootfails',y,q,x,c)
                    if q==1 and c in F:note(T,'lowfails',y,q,x,c)
    for l,r,v,cap in B:
        k=K[v]
        for y in range(l,r):
            P,H=G[y]
            for q,x in enumerate(P[1:],1):
                if x>=l:continue
                assert H is None and x in F
                note(T,('cross',q>=K[y],F[x] is None,(K[x]>k)-(K[x]<k)),v,l,y,q,x)
                if q>=K[y]:
                    if x not in owners(G,y):note(T,'notown',v,l,y,q,x)
                    if x>=v:note(T,'later',v,l,y,q,x)
                    if K[x]<=k:note(T,'kless',v,l,y,q,x)
                if x>=v:note(T,'inbody',v,l,y,q,x)
                if q<K[y] and q>K[x]:note(T,'donor',v,l,y,q,x)
    return T
def go(T,n=1,w=None):
    S,K=T
    W=p.move(S,n)
    assert W is not None
    J=trace(S.G,K,n)
    if w and w<len(J):
        W=p.clip(W,w)
        J=J[:w]
    return W,J

def survey(runs):
    hub=high_case()
    for i in range(runs):
        T=hub if i%7==0 else init(rng.randint(1,6))
        for h in range(52):
            w=len(T[1])
            if w<7:break
            check(T)
            if rng.random()<.11 or w>78:
                T=go(T,0,rng.randint(max(7,w//2),w))
                continue
            z=rng.random()
            T=go(T,rng.choice([1,1,1,2]) if z>.14 else 0,w if z<.68 else w+rng.randint(1,9) if z<.93 else 96)
    for k,v in freq.items():print(k,v,known[k][-1])
    for tag in sys.argv[2:]:
        if tag in known:print(tag,known[tag][1]);table(known[tag][0])
if __name__=='__main__':survey(int(sys.argv[1]))

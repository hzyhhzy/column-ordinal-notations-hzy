"""Check the mixed family using the actual records, row states and parent strips.
The ordinal comparisons in mixed.zh-CN.md are proved on paper, not decided here.
"""
from rule import seed,choices,branch,leaf
from support import counts,read,walk,fs,collect
import sys,hashlib
from collections import Counter
if not __debug__:raise RuntimeError('Run without -O')
full='--full' in sys.argv
H=hashlib.sha256()
stat=Counter()

def state(h):
    D=[[(h[0],[],[])]]
    for k in h[1:]:D=branch(D,k)
    return D

def ext(a,b):
    """a begins with the same data as b, and has only negative extra positions."""
    g,V,W=a; h,P,J=b
    return g==h and V[:len(P)]==P and all(x<0 for x in V[len(P):]) and W[:len(J)]==J

def pick(x,n=0):return choices(*x,n)[0]

def follow(x):return (2,x[1],x[2])

def tower(T,k):
    for _ in range(k):T=[(seed(-1),T)]
    return T

def shift(S,j):
    return [z for x in S if j>=0 or x[0]==2 for z in choices(*x,j)]

def anchor(B,h,D):
    assert B[-1]==((h,0),) and state(h)==D
    assert all(not x or len(x)==1 and x[0][1]==0 for x in B)
    c=counts(B)
    assert read(c)==B
    H.update((repr(c)+'\n').encode('ascii'))
    stat['round trips']+=1
    return c

def family(g,t,K):
    x=(g,[],[])
    p=pick(x,t-1)
    z=pick(x,t)
    base=(g,t)+(0,)*(g-4)
    for _ in range(g-4):z=pick(z)
    u,v=pick(z),pick(z,1)
    assert u[0]==2 and choices(*u,0)==[p]
    S=choices(*v,0)
    assert len(S)==2 and S[0]==u
    G=S[1]
    assert ext(G,p) and G[2][-2][0]==p and G[2][-1][0]==u
    assert G[2][-2][1]==G[2][-1][1]==2
    T=[S,S]
    root=base+(1,1)
    B=walk((g+1,t+1)+(1,)*(g-4)+(2,2))
    P=counts(walk((g+1,t)))
    c=P[-1];l=2+(g-2)*t
    C=anchor(B,root,[[u],((),T)])
    assert C==P+tuple(c+(l+1)*i for i in (1,2))+(c+3*l+4,)
    E=fs(B,1);a=anchor(E,root+(0,),[[u]])
    assert a[-1]==c+3*(l+1)
    assert counts(fs(B,0))==C[:-1]
    for i in range(K+1):
        A=fs(B,i+2)
        cur=root+(i+1,)
        U=seed(-1)[:1]+((((-1,i),0),),)
        a=anchor(A,cur,[[u],(U,T)])
        assert a[-1]-a[-2]==l+1+2*(i+1)+i*(i+1)//2
        assert fs(A,0)==fs(B,i+1)
        active=branch(T,i)
        assert active[0]==S and len(active)==i+1
        assert shift(S,-1)==[p]
        for k in range(i):
            y=pick(G,k)
            assert shift(S,k)==[p,y]
            d=choices(*follow(y),0)
            assert any(ext(vv,u) and any(ext(w,p) for w in choices(*vv,0)) for vv in d)
            if k:assert d[0]==pick(G,k-1)
            pair=[shift(S,k-1),shift(S,k)]
            assert active[k+1]==((),tower(pair,k))
            stat['ordered pairs']+=1
        for m in range(1,K+3):
            F=fs(A,m)
            Z=seed(-1)[:1]+((((-1,i,m-1),0),),)
            v0=anchor(F,cur+(m-1,),[[u],(Z,T)])
            if m==1:assert v0[-1]==a[-1]-1
            if not i:
                if m>=2:assert v0[-1]-v0[-2]==l+1+m*(m+1)//2
                assert branch(active,m-1)==branch([S],m-1)
            if i and m>=2:
                j=i-1
                D,E0=shift(S,j-1),shift(S,j)
                V=tower([D,E0],j)
                bx=branch(active,m-1)[-1]
                assert bx==(seed(-1)[:1]+((((-1,m-2),0),),),V),(g,t,i,m)
                V0=V
                for _ in range(j):
                    L0=branch(V0,m-2)[0]
                    assert L0[0][-1]==(((-1,m-2),0),)
                    V0=L0[1]
                assert V0==[D,E0]
                L0=branch(V0,m-2)
                assert L0[0]==D and len(L0)==m-1
                for k0 in range(m-2):
                    q,r=shift(E0,k0-1),shift(E0,k0)
                    if g==4:
                        assert q and r[0]==pick(p,k0) and r[1:]==choices(*E0[1],0)
                    else:
                        assert len(r)==2 and r==[pick(p,k0),pick(E0[1],k0)]
                        if not k0:assert not q
                    assert L0[k0+1]==((),tower([q,r] if q else [r],k0))
                    for b in (k0-1,k0):
                        assert list(collect(E0,b))==shift(E0,b)
                    stat['inner pairs']+=1
            stat['second steps']+=1
    stat['families']+=1

if __name__=='__main__':
    for g in range(4,11 if full else 7):
        for t in range(1,7 if full else 4):family(g,t,9 if full else 5)
        print('g',g,dict(stat),flush=True)
    print(H.hexdigest())

"""Verify the insertion-to-packet construction in cover.md on true Y graphs."""
from __future__ import annotations
from collections import Counter
from random import Random
import sys
from check_y import linked, step
from grade import owners
from packet_owners import begin, move, trim, second, p

stats=Counter()
rng=Random(203213)
p.wide=p.inside=p.allow_external=True


def induced(G,H,f):
    """All selected parent paths compress exactly to G, including absence."""
    inverse={v:i for i,v in enumerate(f)}
    assert f==sorted(inverse) and len(f)==len(G) and f[-1]==len(H)-1
    for a,(P,U) in enumerate(G):
        b=f[a]
        R,V=H[b]
        assert len(R)==len(P) and V==(None if U is None else f[U])
        for q,x in enumerate(P):
            z=R[q]
            while z not in inverse:
                assert len(H[z][0])>q
                z=H[z][0][q]
                stats['skips']+=1
            assert z==f[x],(q,x,z,f[x],a,b)
            stats['rows']+=1
    stats['induced']+=1


def initial(m):
    # Leave m V's in the first arm, one to act and m-1 to use later.
    T=begin(1)
    for _ in range(4):T=trim(move(T,1),15)
    assert T.S.G[-1]==((13,),None)
    T=move(T,m)
    s=2*(m-1)
    T=trim(move(T,2),18+s)
    for _ in range(6):T=trim(move(T,1),18+s)
    for w in [21,21,22]:T=trim(move(T,1),w+s)
    assert T.Q[20+s,11]>0 and T.Q[21+s,11]>0
    for _ in range(82):T=trim(move(T,1),22+s)
    assert T.S.G[-1]==((12,),None)
    T=trim(move(T,1),22+s+m)
    G=T.S.G
    assert second(G,len(G)-1) and G[-1][1]==11
    assert T.S.B[-1].l==20+s and T.Q[20+s,11]>0
    return G,11,20+s,T


def raw(G):
    P,H=G[-1]
    if H is not None:return G[:-1]+[(P,None)]
    c=P[-1]
    return G[:-1]+[(P[:-1]+G[c][0][len(P)-1:],G[c][1])]


def uncover(G,c,r,bound):
    assert linked(G,c,len(G)-1,r)
    R=G[-1][0][:r]+(c,),None
    T=G
    for _ in range(bound):
        if T[-1]==R:
            stats['literal exposures']+=1
            break
        if r>0:assert len(T[-1][0])>=2
        if len(T)<150 and stats['full D']<1500:
            assert raw(T)==step(T,1)[:len(T)]
            stats['full D']+=1
        T=raw(T)
        stats['D']+=1
    else:stats['accelerated exposures']+=1
    return G[:-1]+[R]


def payment(G,H,f,x,y,n,i,j,bound=1500):
    """Fold the extra last copy onto the desired copies i+1..n."""
    assert 0<=i<j<=n
    assert second(G,len(G)-1) and G[-1][1]==x and x in owners(G,y)
    assert second(H,len(H)-1) and H[-1][1]==f[x] and f[x] in owners(H,f[y])
    d=len(G)-1-x
    D=len(H)-1-f[x]
    g=step(G,n)
    b=f+[f[a]+k*D for k in range(1,n+1) for a in range(x,len(G)-1)]
    b=b[:len(f)-1]+b[len(f):]
    B=step(H,n+1)
    assert len(g)==len(b) and b[-1]<len(B)-1
    z=f[y]+(n+1)*D
    c=f[x]+(i+1)*D
    p0=len(B[c][0])
    assert p0==len(H[f[x]][0])+i+1>=2
    assert linked(B,c,z,p0)
    W=uncover(B[:z+1],c,p0,bound)
    M=step(W,1)
    f1=[a if a<c else a+z-c for a in b]
    M=M[:f1[-1]+1]
    induced(g,M,f1)
    a=x+i*d
    u=y+j*d
    assert a in owners(g,u)
    assert f1[a]<z<=f1[u]
    assert f1[a] in owners(M,f1[u])
    stats['depth of payment '+str(p0)]+=1
    stats['payments']+=1
    return g,M,f1,a,u,z


def replay(T,x,y,n,i,j,z,expected):
    """Independent direct packet geometry for a single edge."""
    G=T.S.G
    d=len(G)-1-x
    c=x+(i+1)*d
    w=y+(n+1)*d
    assert z==w
    A=p.clip(p.move(T.S,n+1),w+1)
    old=max(a.l for a in A.B if a.l<=w<a.r)
    assert old>c
    r=len(A.G[c][0])
    W=uncover(A.G,c,r,0)
    # Directly compute the final exposure. The non-escaping prefix of
    # the old block is unchanged. New intermediate nested blocks may exist.
    S=A._replace(G=W)
    p.inspect(S)
    c0,through,v,k=p.info(S,1)
    assert c0==c and v is not False and k>0 and any(a.l==old for a in through)
    R=p.clip(p.move(S,1),len(expected))
    assert R.G==expected and any(a.l==z and a.r==len(expected) and a.k>0 for a in R.B)
    stats['packet replays']+=1


def next_tip(g,H,f,a,y,rem):
    # Make a later first tip using a literal bottom exposure below a.
    # Its shortened list of second tips still contains rem tips.
    v=y+1
    first=next(x for x in range(a+1,y) if g[x][1]==a and linked(g,x,y,0))
    assert first<y<v<len(g)
    G=uncover(g[:v+1],first,0,110)
    W=uncover(H[:f[v]+1],f[first],0,110)
    l=v+rem+1
    u=step(G,1)[:l]
    f1=f[:v]+[f[p0]+f[v]-f[first] for p0 in range(first,first+rem+1)]
    J=step(W,1)[:f1[-1]+1]
    assert second(u,len(u)-1) and u[-1][1]==a
    induced(u,J,f1)
    return u,J,f1,a,y


def multi(m,indices):
    G,x,y,_=initial(m)
    H=G
    f=list(range(len(G)))
    for k,(n,i,j) in enumerate(indices):
        g,H,b,x,y,z=payment(G,H,f,x,y,n,i,j,115)
        if k+1<len(indices):
            G,H,f,x,y=next_tip(g,H,b,x,y,m-k-1)
    stats['chains of '+str(len(indices))]+=1


def follow(G,H,f,count):
    for t in range(count):
        if len(G)<5:break
        P,U=G[-1]
        n=0 if len(H)>530 else rng.choice([0,1,1,2])
        if not P or not n:
            G=G[:-1]
            f=f[:-1]
            H=H[:f[-1]+1]
            stats['deletion']+=1
        else:
            c=U if U is not None else P[-1]
            if U is None:
                H=uncover(H,f[c],len(P)-1,24)
                stats['ordinary']+=1
            else:stats['high']+=1
            D=len(H)-1-f[c]
            f=f[:-1]+[i+k*D for k in range(1,n+1) for i in f[c:-1]]
            G=step(G,n)
            H=step(H,n)[:f[-1]+1]
        induced(G,H,f)


def main(reps):
    for m in range(1,6):
        G,x,y,T=initial(m)
        for n in range(1,6):
            for j in range(1,n+1):
                for i in range(j):
                    g,H,f,a,u,z=payment(G,G,list(range(len(G))),x,y,n,i,j)
                    replay(T,x,y,n,i,j,z,H)
                    if n<=3:follow(g,H,f,20)
    multi(4,[(1,0,1)]*4)
    for k in range(reps):
        m=2+k%2
        choices=[]
        for _ in range(m):
            n=rng.randrange(1,4)
            j=rng.randint(1,n)
            choices.append((n,rng.randrange(j),j))
        multi(m,choices)
    print(dict(sorted(stats.items())))


if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 50)

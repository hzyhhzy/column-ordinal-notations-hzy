"""Cost certificate for original 02200 descendants (paper proof in 02200.md)."""
from check_021 import Line, stats, chain, ladder, audit, cut, inf, slots, native
from random import Random
from collections import Counter
import sys

def root(m):
    path=[0,2,2,0,0,m+1]
    a=native.reconstruct_pattern_list(path,True)[1][-1]
    F=[None]+[Line(tuple(r),l,0,0 if i%4==0 else -1) for i,(r,l) in enumerate(zip(a.rows[1:],a.rows[0]),1)]
    assert len(F)==4*m+6
    for i in range(m+1):
        r=4*i
        if i==0:assert F[1].pts==(0,1)
        assert F[r+2:r+6]==[Line((r,r+1,r+2),1),Line((r,r+1,r+2,r+3),2),
                              Line((r+2,r+3,r+4),1,0,0),Line((r,r+1,r+2,r+4,r+5),3)]
    return F,a

def project(F):
    return [None]+[Line((v.q,i),1) if v.hot>=0 else v for i,v in enumerate(F[1:],1)]

def profile(F,D=None):
    """Identify groups, fully grown external rows and spare sites."""
    G=project(F)
    hot=set(i for i,x in enumerate(F[1:],1) if x.hot>=0)
    for i,r in enumerate(G[1:],1):
        assert not hot.intersection(r.pts[1:r.d+2]+r.V[1:])-{i}, (i,r,'used hot')
    sockets={}
    grows={}
    for i in sorted(hot):
        v=F[i]; b=v.q;k=v.hot;s=chain(F,b,k)
        assert v.pts==(s[-2],b,i) and v.step==1
        assert F[b:b+k+1]==ladder(s[:-1],b,0)
        sockets[b]=k
        for j in range(b+k+1,i):
            if G[j].q==b:assert F[j].hot==k
        for j in range(i+1,len(G)):
            r=G[j]
            if r.q<i:break
            if not any(s[0]<x<i for x in r.pts):continue
            d=r.d
            assert 0<d<=k+1 and r.step==d+2 and list(r.pts[:d+2])==s[:d+2] and r.V[0]>=i,('bad gate',i,j,r,s)
            if D is not None:
                assert D[b,j]==inf,('no infinite visit',b,j,r,D[b,j])
            if d==k+1:
                assert j not in grows
                grows[j]=b
    return sockets,grows

def aux(F,sockets):
    # A single additional staircase before the first special branch.
    shifts={b+k:(b,k) for b,k in sockets.items()}
    pos=[0]; index={0:0}; G=[None]
    for i,v in enumerate(project(F)[1:],1):
        index[i]=len(G);G.append(v.mapped(index.__getitem__,0));pos.append(i)
        if i in shifts:
            b,k=shifts[i];s=chain(F,b,k)
            T=ladder([index[x] for x in s],len(G),0)
            G+=T;pos.extend([i+.5]*len(T))
    return G,pos

def pts(F):
    sockets,grows=profile(F)
    return set(range(len(F)))|{b+k+.5 for b,k in sockets.items()}|{v+.25 for v in grows}

def initial(F):
    p=pts(F)
    return {(x,y):inf for x in p for y in p if x<=y}

def verify(F,D,a=None):
    if a:
        assert [list(r.pts) for r in F[1:]]==a.rows[1:]
        assert [r.step for r in F[1:]]==a.rows[0]
        stats['states']+=1;stats['max_rows']=max(stats['max_rows'],len(F)-1)
    sockets,grows=profile(F,D)
    audit(*aux(F,sockets),D)
    for b,k in sockets.items():
        for j in range(1,k+1):
            assert D[b,b+j]>k+2, ("ladder",b,j,D[b,b+j],k)
    for i,r in enumerate(F[1:],1):
        if r.hot<0:continue
        b=r.q;z=b+r.hot+.5
        assert D[b,z]==D[z,i]==inf,(b,z,i)
    for v,b in grows.items():
        assert D[b,v]==D[v,v+.25]==inf,('bad reserve',b,v,D[b,v],D[v,v+.25])

def plain(F,D):
    n=len(F)-1;t=F[n];c=t.p
    def f(x):
        if x>=c:return x+n-c
        return x if x<t.pts[0] else t.V[t.U.index(x)]
    B=F[:-1]+[v.mapped(f,0) for v in F[c:]]
    p=slots(D)
    # Reserve after temporary terminal, if present, also moves.
    E=cut(D,c,n,t.d,{x:x for x in p if x<n},{f(x):x for x in p if x>=c})
    stats['plain']+=1
    if F[c].hot>=0:stats['clone']+=1
    return B,E

def hot(F,D,k0):
    n=len(F)-1;t=F[n];k=t.hot;c=t.q;s=chain(F,c,k)
    soc,gr=profile(F)
    B=F[:-1]+ladder(s,n,0)
    shift={i:i for i in range(c)}
    shift[c]=n
    z=c+k+.5;z1=n+k+1+.5;shift[z]=z1
    add=[]; keys=Dkeys(D)
    for j in range(c+k+1,n+1):
        v=F[j]
        i=len(B)
        shift[j]=i
        if v.q==c:
            assert v.hot==k
            B.append(Line((c,n,i),1,0,k+1))
        else:B.append(v.mapped(shift.__getitem__,0))
        if j+.25 in keys:
            shift[j+.25]=i+.25
        if j+.5 in keys:
            shift[j+.5]=i+.5
        if gr.get(j)==c:
            B.append(Line(tuple(s)+B[i].V+(i+1,),k+4))
            add.append(i)
    p=slots(D)
    E=cut(D,c,n,k0+1,{x:x for x in p if x<n},{shift[x]:x for x in p if x>=c and x in shift})
    top=len(B)-1
    for i in range(1,k+2):
        p=slots(E);L={x:x for x in p if x<z1}
        L[n+i]=z1
        E=cut(E,z1,top,k0,L,{x:x for x in p if x>=z1})
    for x in add:
        p=slots(E);R={j:j for j in p if j>x+.25}
        R[x+1]=x;R[x+1.25]=x+.25
        E=cut(E,x,x+.25,max(k0,len(B)*3),{j:j for j in p if j<=x},R)
        stats['growing_gate']+=1
    stats['hot']+=1
    return B,E

def Dkeys(D):return {x for x,y in D if x==y}

def move(F,D,n):
    N=len(F)-1
    if F[-1].p and n:
        m=max(1,n-1);k=F[-1].hot
        for _ in range(m):
            F,D=plain(F,D) if k<0 else hot(F,D,k+m+7)
            verify(F,D)
        F=F[:N+1] if n==1 else F[:-1]
    else:F=F[:-1]
    p=pts(F);D={(x,y):w for (x,y),w in D.items() if x in p and y in p}
    return F,D

def trial(m,path):
    F,a=root(m);D=initial(F);P=[]
    verify(F,D,a)
    try:
        for n in path:
            if len(F)<=1:break
            if len(F)>72:n=0
            P.append(n)
            a=native._apply_number(a,n,True)[0]
            F,D=move(F,D,n)
            verify(F,D,a)
    except:
        print('error at',m,''.join(map(str,P)))
        for i,r in enumerate(F[1:],1):print(i,r.pts,r.step,r.hot)
        raise

if __name__=='__main__':
    for h in [1,2,3,4]:
        trial(1,list(map(int,"000202102"))+[h])
        trial(4,list(map(int,"00000000000020000002300000004100000040002120"))+[h,h,2,0,2])
    rng=Random(327)
    for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 120):
        m=rng.randint(1,5)
        trial(m,[0]*rng.randrange(7)+rng.choices(range(5),[9,7,6,3,1],k=30))
    print(stats)

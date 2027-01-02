"""Tests for 0221-upper.md; local ranks compared by their native row keys."""
from check_02200 import Line,slots,chain,ladder,aux,audit,stats,native
from check_0220 import label,dmshow
from random import Random
from collections import defaultdict
import sys

# A finitely represented ordinal is (tier, tuple of exponents, finite tail).
# Tier 0 for ordinary prices, tier 3 for the split reserve.
# Each exponent is a tuple of local graph keys representing a sum of omega powers.
zero=(0,(),0)
M=(2,(),0)
BUILD=(5,(),0)
HIGH=(5,(),1)
inf=(8,(),0)
def after(i,j):return i+j/8

def mono(A,x):
    while A and A[-1]<x:A=A[:-1]
    return A+(x,)

def payload(F,h,u):
    # The closed chain is followed by an attached graph at its first point.
    y=F[u].V[1]
    k=u+1
    rows=[]
    while k<len(F) and F[k].q>=y:
        r=F[k]
        assert all(x==y or x>u for x in r.pts),('not a graft',h,u,k,r)
        v=r.pts if r.step<=1 else (r.pts[0],)+r.V
        rows.append(tuple(0 if x==y else x-u for x in v[::-1]))
        k+=1
    return tuple(rows)

def cut(D,c,u,l,left,right):
    assert D[c,u]>l>=zero,(c,u,D[c,u],l)
    s={}
    for x,a in left.items():
        for y,b in left.items():
            if x<=y:s[x,y]=D[a,b]
        for y,b in right.items():
            s[x,y]=D[a,b] if a<c else min(l,D[a,u],D[c,b])
    for x,a in right.items():
        for y,b in right.items():
            if x<=y:s[x,y]=D[a,b]
    stats['preparations']+=1
    return s

class View:
    def __init__(self,D):self.D=D
    def __getitem__(self,p):
        t,a,n=self.D[p]
        return 10**9 if t or a else n

def inventory(F,D=None):
    sockets={r.q:r.hot for r in F[1:] if r.hot>=0}
    G,pos=aux(F,sockets)
    I={x:i for i,x in enumerate(pos)}
    H={I[i]:(I[r.pts[0]],r.hot,r.q) for i,r in enumerate(F[1:],1) if r.hot>=0}
    contacts={};closed={};cost={x:() for x in H}
    for i,v in enumerate(F[1:],1):
        if v.hot<0:continue
        b=v.q;k=v.hot;s=chain(F,b,k)
        assert F[b:b+k+1]==ladder(s[:-1],b,0)
        assert v.pts==(s[-2],b,i)
        for j in range(b+k+1,i):
            if F[j].q==b:assert F[j].hot==k
        for j in range(i+1,len(F)):
            r=G[I[j]]
            if r.q<I[i]:break
            if any(I[s[0]]<x<I[i] for x in r.pts):
                d=r.d
                if d==k+3:
                    assert r.step==d+1 and r.V[0]==I[i] and [pos[x] for x in r.pts[:d+1]]==s,('closure',i,j,r)
                    assert F[j].V[1:]==tuple(range(j-d+1,j+1))
                    for z in range(1,d):
                        y=F[j].V[z]
                        assert F[y].V==F[j].V[:z+1] and F[y].pts[:z+2]==tuple(s[:z+2]) and F[y].step==z+2,('chain',j,y)
                    closed[I[j]]=I[i]
                    cost[I[i]]=mono(cost[I[i]],payload(F,i,j))
                else:assert 1<=d<=k+2 and r.step==d+2 and [pos[x] for x in r.pts[:d+2]]==s[:d+2] and r.V[0]>=I[i],('gate',i,j,k,r)
                assert j not in contacts
                contacts[j]=b
                if D is not None:assert D[i,j]>=M,('mark',i,j,D[i,j])
    suffix={}
    for h in sorted(H,reverse=True):
        b=H[h][2]
        cost[h]=suffix[b]=max(cost[h],suffix.get(b,()))
    def plus(P,L):
        a,x,r=P
        if not L:return a,x,r+1
        for h in sorted(L):x=mono(x,cost[h])
        return a,x,0
    used=set(H)
    anc=[set()]
    live=[set()]
    heat=[set()]
    cells=[[0]]
    bridges=defaultdict(set)
    grades={}
    for i,r in enumerate(G[1:],1):
        assert not used.intersection(r.pts[1:r.d+2]+r.V[1:])-{i,closed.get(i)}
        an=anc[r.q]|{i}
        anc.append(an)
        z=r.pts[r.d+1]
        origin={h for h in H.keys()&anc[r.q] if H[h][0]==r.p}
        C={h for h in H.keys()&anc[r.q] if H[h][0]==z}
        sig=live[r.p]|origin if r.d>1 else set()
        live.append(sig)
        heat.append(live[z]|C if z<i else set())
        assert r.step in ({1} if r.d==0 else {1,2,3} if r.d==1 else {r.d+1,r.d+2})
        assert not origin or r.d>1
        assert sig<=heat[r.q], ('heat',i,r,sig,heat[r.q])
        assert sorted(sig)==sorted(heat[r.q])[:len(sig)],('prefix',i,r,sig,heat[r.q])
        for e in sig:
            assert H[e][1]+2==r.d,('dim',i,r,e,H[e])
        for e in heat[-1]:
            assert H[e][1]+1==r.d,('dheat',i,r,e,H[e])
        for j in range(1,r.d):
            assert live[r.U[j]]|({closed[i]} if i in closed and j==r.d-1 else set())==live[r.V[j]],('align',i,r,j,live[r.U[j]],live[r.V[j]])
        for j,x in enumerate(r.pts[1:r.d+2],1):
            if i in closed and j==r.d+1:continue
            assert grades.setdefault(x,j)==j,('grade',i,r,x,j,G[x],grades[x])
            if G[x].d>=2:assert G[x].d==j,('dimx',i,r,x,j,G[x])
        W=[zero]
        for x in r.pts[1:r.d+2]:
            W.append(plus(W[-1],live[x]))
        cells.append(W)
        if D is not None:
            for j in [r.d,r.d+1]:
                if j and live[r.pts[j]]:
                    assert D[pos[r.pts[j-1]],pos[i]]>=W[j],('src_shift',i,r,j,W[j],D[pos[r.pts[j-1]],pos[i]])
            for T in (r.pts[:r.d+2],r.V):
                for j in range(1,len(T)-1):
                    bridges[j,T[j]].update(T[j+1:])
            for j in range(r.d):
                assert D[pos[r.V[j]],pos[i]]>W[j], ('end',i,r,j,W[j],D[pos[r.V[j]],pos[i]])
                if live[r.V[j+1]]:
                    required=plus(W[j],live[r.V[j+1]])
                    assert D[pos[r.V[j]],pos[i]]>=required,('end_shift',i,r,j,required,D[pos[r.V[j]],pos[i]])
    pts=set(range(len(F))) | {b+k+.5 for b,k in sockets.items()}
    num={}; paints={}; masks={};budget={}
    for i in range(1,len(F)):
        x=I[i]
        h=len(heat[x])
        num[i]=int(h>0)*(1+int(F[i].d==1))
        budget[i]=plus((3,(),0),heat[x]) if h else (3,(),0)
        paints[i]={H[w][2] for w in heat[x]}
        masks[i]={H[w][2] for w in live[x]}
        if h:
            w=after(i,2);s=after(i,num[i]-1)
            pts.update([s,w])
            if D is not None:
                assert D[i,s]==inf and D[s,w]>=budget[i],('reserve',i,s,w,D[i,s],D[s,w],budget[i])
    if D is not None:
        assert pts<=set(slots(D)),('missing',pts-set(slots(D)))
        audit(G,pos,View(D))
        for i in range(1,len(F)):
            if num[i]==2:
                s=after(i,1)
                for x in pts:
                    if x>s:assert D[s,x]>=min(M,D[i,x]),('screen',i,s,x,D[s,x],D[i,x])
        for ii,hh in closed.items():
            i=pos[ii];b=H[hh][2];z=b+H[hh][1]+.5
            assert D[z,i]==inf,('Z',z,i,D[z,i])
            for y in F[i].V[:-1]:assert D[y,i]>=M,('stamp',y,i,D[y,i])
        for h,(a,k,b) in H.items():
            z=b+k+.5
            assert D[b,z]==D[z,pos[h]]==inf, ('socket',b,k,pos[h])
            for x in pts:
                if x>z:assert D[z,x]>=min(M,D[b,x]),('Zscreen',b,z,x,D[z,x],D[b,x])
            for j in range(1,k+1):
                assert D[b,b+j]>cells[I[b+j]][j+2],('spine',b,j)
        for j,b in contacts.items():
            assert D[b,j]==inf,('contact',b,j)
        for i,r in enumerate(G[1:],1):
            for j in [r.d,r.d+1]:
                p=r.pts[j]
                assert D[pos[p],pos[i]]>cells[i][j],('price',i,j,p,r,cells[i],D[pos[p],pos[i]])
                if j and i<len(G)-1:
                    for x in bridges[j,p]:
                        if x<i and x in anc[i]:
                            assert D[pos[x],pos[i]]>cells[i][j],('bridge',i,j,x,r,cells[i],D[pos[x],pos[i]])
        stats['closures']+=len(closed)
        stats['max_heat']=max(stats['max_heat'],max(map(len,heat)))
    return pts,num,paints,masks,budget,len(G)-1 in closed,cells[-1][-2] if len(F)>1 else zero

def root(m):
    a=native.reconstruct_pattern_list([0,2,2,1,m+1],True)[1][-1]
    F=[None]+[Line(tuple(r),l,0,0 if i%7==4 else -1) for i,(r,l) in enumerate(zip(a.rows[1:],a.rows[0]),1)]
    assert len(F)==7*m+8
    pts=inventory(F)[0]
    return F,{(x,y):inf for x in pts for y in pts if x<=y},a


def rebuild(F,D,B,c,shift,add):
    # Rebuild the real staircase. Old and new auxiliary Z are the same site
    # in the right block of the expensive preparation.
    p=slots(D);n=len(F)-1;top=len(B)-1
    k=0
    while F[c+k].step==k+3:k+=1
    z=c+k+.5;z1=shift[z]
    pts,num,_,_,budget,_,_=inventory(B)
    R={shift[x]:x for x in p if x==c or x>=z}
    E=cut(D,c,n,HIGH,{x:x for x in p if x<n},R)
    for x in sorted(r for r in pts if n<r<z1):
        now=slots(E)
        L={v:v for v in now if v<z1}
        L[x]=z1
        E=cut(E,z1,top,BUILD,L,{v:v for v in now if v>=z1})
    for j,x in add:
        start=after(x,int(F[j].d==1))
        w=after(x,2)
        p=slots(E);l=budget[x]
        L={y:y for y in p if y<w}
        R={y:y for y in p if y>w}
        R[x+1]=start;R[after(x+1,2)]=w
        E=cut(E,start,w,(l[0],l[1],1),L,R)
        if num[x]:
            p=slots(E)
            L={y:y for y in p if y<=start}
            R={y:y for y in p if y>start}
            R[after(x,2)]=start
            E=cut(E,start,x+1,l,L,R)
            stats['split_twice']+=1
    return {(x,y):w for (x,y),w in E.items() if x in pts and y in pts}

def plain(F,D):
    n=len(F)-1;t=F[n];c=t.p
    def f(x):
        if x>=c:return x+n-c
        return x if x<t.pts[0] else t.V[t.U.index(x)]
    B=F[:-1]+[v.mapped(f,0) for v in F[c:]]
    p=slots(D)
    full,price=inventory(F)[-2:]
    if full:
        stats['full']+=1
        return B,rebuild(F,D,B,c,{x:f(x) for x in p if x>=c},[])
    E=cut(D,c,n,price,{x:x for x in p if x<n},{f(x):x for x in p if x>=c})
    stats['plain']+=1
    if F[c].hot>=0:stats['clone']+=1
    return B,E

def hot(F,D):
    n=len(F)-1;t=F[n];k=t.hot;c=t.q;s=chain(F,c,k)
    p,num,paints,masks,_,_,_=inventory(F)
    B=F[:-1]+ladder(s,n,0)
    shift={i:i for i in range(c)}
    for j in range(k+1):
        shift[c+j]=n+j
        for r in range(1,num[c+j]+1):
            shift[after(c+j,r)]=after(n+j,r)
    z=c+k+.5;z1=n+k+1+.5;shift[z]=z1
    add=[]
    def ins(x):
        if x==s[-2]:return x
        assert c in masks[x],('expect activated',x)
        return shift[F[x].q]+1
    for j in range(c+k+1,n+1):
        v=F[j]
        i=len(B)
        shift[j]=i
        if v.q==c:
            assert v.hot==k
            B.append(Line((c,n,i),1,0,k+1))
        elif v.hot>=0:
            B.append(v.mapped(shift.__getitem__,0))
        else:
            y=v.pts[v.d+1]
            src=tuple(c if x==s[-2] else shift[x] for x in v.pts)
            if c in paints[j]:
                mid=ins(y)
                out=tuple(sorted(set(src+(mid,))))
                front=out if v.step==v.d+1 else out[:k+3]+out[k+4:]
                B.append(Line(front,k+3))
                B.append(Line(out+(i+1,),v.step+1))
                add.append((j,i))
                if y!=s[-2]:stats['inner_extend']+=1
                stats['split']+=1
            elif v.d>=k+2 and (v.U[k+2]==s[-2] or c in masks[v.U[k+2]]):
                x,y=v.U[k+2],v.V[k+2]
                out=tuple(sorted(set(src+(ins(x),ins(y)))))
                B.append(Line(out,v.step+1))
                stats['upper_extend']+=1
            else:
                B.append(Line(src,v.step))
        for w in range(3-num[j],3):
            shift[after(j,w)]=after(i,w)
        if j+.5 in p:shift[j+.5]=len(B)-1+.5
    label(B)
    stats['hot']+=1
    return B,rebuild(F,D,B,c,shift,add)

def move(F,D,n):
    N=len(F)-1
    if F[-1].p and n:
        m=max(1,n-1);k=F[-1].hot
        for _ in range(m):
            F,D=plain(F,D) if k<0 else hot(F,D)
            try:inventory(F,D)
            except:
                dmshow(F);raise
        F=F[:N+1] if n==1 else F[:-1]
    else:F=F[:-1]
    p=inventory(F)[0]
    D={(x,y):w for (x,y),w in D.items() if x in p and y in p}
    return F,D

def trial(m,path):
    F,D,a=root(m);P=[]
    try:
        for n in path:
            if len(F)<=1:break
            if len(F)>105:n=0
            P.append(n)
            a=native._apply_number(a,n,True)[0]
            F,D=move(F,D,n)
            if [list(r.pts) for r in F[1:]]!=a.rows[1:] or [r.step for r in F[1:]]!=a.rows[0]:
                print('native',a.rows)
                dmshow(F);raise AssertionError('disagrees with native')
            inventory(F,D)
            stats['states']+=1;stats['max_rows']=max(stats['max_rows'],len(F)-1)
    except:
        print('error at',m,''.join(map(str,P)))
        dmshow(F)
        raise

def focused(m,h,mode):
    F,D,a=root(m)
    i=len(F)-1
    k=0
    while a.rows[-1]!=[h,i]:
        a=native._apply_number(a,1,True)[0]
        k+=1
        assert len(a.rows)==i+1 and k<8000
    if mode==1:
        return [1]*k+[2]+[0]*(i-h-1)+[3]
    if mode==2:  # clone y1, pay closure
        return [1]*k+[2]+[0]*(i-h-3)+[3,2,2,1]
    return [1]*k+[3,1,2,2,1]

if __name__=='__main__':
    for m in (1,2,3,4):
        for h in range(4,m*7,7):
            trial(m,focused(m,h,1))
            trial(m,focused(m,h+1,2))
    for x in (4,11,18):
        code=[0]*6+[2,3]+[0]*3
        a=native.reconstruct_pattern_list([0,2,2,1,2]+code,True)[1][-1]
        n=len(a.rows)-1
        while a.rows[-1]!=[x,n]:
            a=native._apply_number(a,1,True)[0]
            code.append(1)
            assert len(code)<700
        trial(1,code+[2]+[0]*(n-x-1)+[3])
    rng=Random(441)
    for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 100):
        m=rng.randint(1,4)
        trial(m,[0]*rng.randrange(7)+rng.choices(range(5),[10,7,6,3,1],k=35))
    print(dict(stats))

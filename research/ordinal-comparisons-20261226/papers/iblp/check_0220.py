"""Finite tests for the full ordinal-valued cost conditions in 0220.md."""
from check_02200 import Line,project,slots,chain,ladder,aux,audit,cut,stats,inf,native
from random import Random
from collections import defaultdict
import sys

# For these finite trials, encode w*n+r with a large radix.
BASE=10**6
BIG=10**12
def after(i,j): return i+j/4096

def label(F):
    for i in range(1,len(F)):
        v=F[i]
        if v.hot<0: continue
        b=v.q;k=0
        while F[b+k].step==k+3:k+=1
        assert b+k<i and F[b+k].step==k+2
        if v.hot!=k: F[i]=Line(v.pts,v.step,0,k)

def inventory(F,D=None):
    sockets={r.q:r.hot for r in F[1:] if r.hot>=0}
    G,pos=aux(F,sockets)
    I={x:i for i,x in enumerate(pos)}
    H={I[i]:(I[r.pts[0]],r.hot,r.q) for i,r in enumerate(F[1:],1) if r.hot>=0}
    contacts={}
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
                assert 1<=d<=k+2 and r.step==d+2 and [pos[x] for x in r.pts[:d+2]]==s[:d+2] and r.V[0]>=I[i],('gate',i,j,k,r)
                assert j not in contacts
                contacts[j]=b
    used=set(H)
    anc=[set()]
    live=[set()]
    heat=[set()]
    cells=[[0]]
    bridges=defaultdict(set)
    grades={}
    for i,r in enumerate(G[1:],1):
        assert not used.intersection(r.pts[1:r.d+2]+r.V[1:])-{i}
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
            assert live[r.U[j]]==live[r.V[j]],('align',i,r,j,live[r.U[j]],live[r.V[j]])
        for j,x in enumerate(r.pts[1:r.d+2],1):
            assert grades.setdefault(x,j)==j,('grade',i,r,x,j,G[x],grades[x])
            if G[x].d>=2:assert G[x].d==j,('dimx',i,r,x,j,G[x])
        W=[0]
        for x in r.pts[1:r.d+2]:
            a=W[-1]; W.append((a//BASE+len(live[x]))*BASE if live[x] else a+1)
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
                    required=(W[j]//BASE+len(live[r.V[j+1]]))*BASE
                    assert D[pos[r.V[j]],pos[i]]>=required,('end_shift',i,r,j,required,D[pos[r.V[j]],pos[i]])
    pts=set(range(len(F))) | {b+k+.5 for b,k in sockets.items()}
    num={}; paints={}; masks={}
    for i in range(1,len(F)):
        x=I[i]
        h=len(heat[x])
        num[i]=h+int(h>0 and F[i].d==1)
        paints[i]={H[w][2] for w in heat[x]}
        masks[i]={H[w][2] for w in live[x]}
        for j in range(1,num[i]+1):
            pts.add(after(i,j))
            if D is not None: assert D[i,after(i,j)]==inf,('nest',i,j)
    if D is not None:
        for i in range(1,len(F)):
            if num[i] and F[i].d==1:
                z=after(i,1)
                for x in pts:
                    if x>z:assert D[z,x]>=min(BIG,D[i,x]),('screen',i,z,x)
        assert pts<=set(slots(D)),('missing',pts-set(slots(D)))
        audit(G,pos,D)
        for h,(a,k,b) in H.items():
            z=b+k+.5
            assert D[b,z]==D[z,pos[h]]==inf, ('socket',b,k,pos[h])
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
        stats['max_price']=max(stats['max_price'],max((w[-2] for w in cells[1:]),default=0))
        stats['max_heat']=max(stats['max_heat'],max(map(len,heat)))
    return pts,num,paints,masks,cells[-1][-2] if len(F)>1 else 0

def root(m):
    a=native.reconstruct_pattern_list([0,2,2,0,m+1],True)[1][-1]
    F=[None]+[Line(tuple(r),l,0,0 if i%4==0 else -1) for i,(r,l) in enumerate(zip(a.rows[1:],a.rows[0]),1)]
    assert len(F)==4*m+7
    pts=inventory(F)[0]
    return F,{(x,y):inf for x in pts for y in pts if x<=y},a

def plain(F,D):
    n=len(F)-1;t=F[n];c=t.p
    def f(x):
        if x>=c:return x+n-c
        return x if x<t.pts[0] else t.V[t.U.index(x)]
    B=F[:-1]+[v.mapped(f,0) for v in F[c:]]
    p=slots(D)
    price=inventory(F)[-1]
    E=cut(D,c,n,price,{x:x for x in p if x<n},{f(x):x for x in p if x>=c})
    stats['plain']+=1
    if F[c].hot>=0:stats['clone']+=1
    return B,E

def hot(F,D):
    n=len(F)-1;t=F[n];k=t.hot;c=t.q;s=chain(F,c,k)
    p,num,paints,masks,_=inventory(F)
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
        for w in range(1,num[j]+1):
            shift[after(j,w)]=after(i,w)
        if j+.5 in p:shift[j+.5]=len(B)-1+.5
    label(B)
    E=cut(D,c,n,BIG+1,{x:x for x in p if x<n},{shift[x]:x for x in p if x>=c and x in shift})
    top=len(B)-1
    pp=slots(E);L={x:x for x in pp if x<z1}
    L[n+k+1]=z1
    E=cut(E,z1,top,BIG,L,{x:x for x in pp if x>=z1})
    for j,x in add:
        e=num[j]
        start=1 if F[j].d==1 else 0
        c1=after(x,start);u=after(x,e)
        pp=slots(E)
        L={r:r for r in pp if r<u}
        R={r:r for r in pp if r>u}
        for w in range(e-start+1):
            R[after(x+1,w)]=after(x,w+start)
        E=cut(E,c1,u,BIG,L,R)
    stats['hot']+=1
    return B,E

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

def dmshow(F):
    for i,r in enumerate(F[1:],1):print(i,r.pts,r.step,r.hot)

def trial(m,path):
    F,D,a=root(m);P=[]
    try:
        for n in path:
            if len(F)<=1:break
            if len(F)>72:n=0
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

def long_path(m,h,n):
    # Bring a specified earlier mark up to the terminal point, clone,
    # then expand the copy. Other active marks stay below it.
    F,D,a=root(m)
    u=len(F)-1
    k=0
    while a.rows[-1]!=[h,u]:
        a=native._apply_number(a,1,True)[0]
        k+=1
        assert len(a.rows)==u+1 and k<5000
    return [1]*k+[2]+[0]*(u-h-1)+[n]

if __name__=='__main__':
    for m in [2,3,4,5]:
        for h in [4,8]:
            trial(m,long_path(m,h,3)+[0,1,2,0,2,1,2])
    for j in [2,3,4]:
        for m in [3,7,11,15]:
            for i in [2,3]:
                trial(1,[1]*21+[2]+[0]*5+[j]+[0]*m+[i]*2+[0])
    rng=Random(467)
    for i in range(int(sys.argv[1]) if len(sys.argv)>1 else 120):
        m=rng.randint(1,5)
        trial(m,[0]*rng.randrange(7)+rng.choices(range(5),[9,7,6,3,1],k=30))
    print(stats)

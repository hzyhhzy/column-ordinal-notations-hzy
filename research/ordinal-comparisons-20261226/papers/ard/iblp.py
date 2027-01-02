"""Finite tests of the tree-to-iBLP construction in IBLP.md.

Use python -B papers/ard/iblp.py.  No external modules are needed.
The optional --compare checks the unmarked outputs against the original
full starred Python interpreter from hzyhhzy/laver-table-results.
"""
from __future__ import annotations

from bisect import bisect_left
from collections import Counter
from typing import NamedTuple
from argparse import ArgumentParser
from pathlib import Path
import json
import sys

stats=Counter()
raw=None
interpreter=None

class Line(NamedTuple):
    p: int
    pts: tuple[int,...]

    def src(self):
        return self.pts[:-self.p]

    def imgs(self):
        return self.pts[self.p:]

    def cut(self):
        return self.pts[-1-self.p]

    def center(self):
        return self.pts[-self.p]

    def father(self):
        return self.pts[-2]

def triple(a,b,c):
    return Line(1,(a,b,c))

def pair(a,b):
    return Line(1,(a,b))

def sibling(a,b,c,d):
    return Line(2,(a,b,c,d))

def seed(k):
    global raw
    x=[None,pair(0,1),triple(0,1,2),sibling(0,1,2,3),
            triple(2,3,4)]+[sibling(2,3,4,5+i) for i in range(k)]
    if interpreter:
        raw=interpreter.Pattern([[r.p for r in x[1:]]]+[r.pts for r in x[1:]])
    return x

def chain(x,v):
    a=[v]
    while v:
        v=x[v].father()
        a.append(v)
    return a[::-1]

def inner(x,a,b):
    w=[]
    while b>a:
        b=x[b].father()
        w.append(b)
    assert b==a, (a,b)
    return w[-2::-1] if len(w)>1 else []

# Geometric scan of a block. Exact.fill and the parent theorem remove all
# star bookkeeping on a reachable diagram; the comparison mode checks this.
def step(x,index,stop=None,sites=None):
    global raw
    y,phi=scan(x,index,stop,sites)
    if interpreter:
        while len(raw.rows)>len(x):
            assert raw.cut()
        assert len(raw.rows)==len(x)
        assert raw.rows[-1]==list(x[-1].pts)
        raw,actual=interpreter._apply_number(raw,index)
        assert actual==index
        assert len(raw.rows)>=len(y)
        assert raw.rows[0][:len(y)-1]==[r.p for r in y[1:]]
        assert raw.rows[1:len(y)]==[list(r.pts) for r in y[1:]]
        stats["original_steps"]+=1
        stats["original_rows"]+=len(y)-1
    return y,phi

def scan(x,index,stop=None,sites=None):
    n=len(x)-1
    ctrl=x[-1]
    cut=ctrl.cut()
    assert index>0 and 0<cut<n
    y=x[:-1]
    lo=ctrl.pts[0]
    old={v:v for v in range(n)}
    for k in range(max(1,index-1)):
        phi={v:v for v in range(lo)}
        phi.update((v,old[t]) for v,t in zip(ctrl.src()[:-1],ctrl.imgs()[:-1]))
        for v in range(cut,n):
            base=len(y)
            phi[v]=base
            r=x[v]
            p=r.p
            pts=[phi[u] for u in r.pts]
            if p==1:
                y.append(Line(1,tuple(pts)))
            else:
                for a,b,h in zip(r.src(),r.src()[1:],r.imgs()):
                    left=inner(y,phi[a],phi[b])
                    if left:
                        pts+=left+list(range(phi[h]+1,phi[h]+1+len(left)))
                        p+=len(left)
                pts.sort()
                gap=inner(y,phi[r.cut()],phi[r.center()])
                for i in range(len(gap)+1):
                    middle=i<len(gap)
                    short=len(pts)<2*p
                    fixed=pts[:-p]+pts[p:] if middle and short else pts
                    new=sorted(fixed+gap[:i+1]+list(range(base+1,base+i+1)))
                    y.append(Line(p+i+int(middle and not short),tuple(new)))
            if index==1:
                return y[:n+1],phi
            if stop is not None and k==max(1,index-1)-1 and v==stop:
                return y[:base+1],phi
        if sites is not None:
            sites.append(phi)
        old=phi
    return y,phi

def seek(x,v):
    assert v in chain(x,len(x)-1)[:-1] and v>0
    goal=pair(v,len(x)-1)
    if interpreter or len(x)<250:
        y=x
        while y[-1]!=goal:
            y,_=step(y,1)
            stats['seek_rewinds']+=1
    return x[:-1]+[goal]

def shift(s,d):
    return s[:-d-1]+(s[-d-1]+1,)+(0,)*d

def degree(t):
    return next(i for i,x in enumerate(reversed(t)) if x)

def skip(a,d,s):
    if s<a or s>=shift(a,d+1):
        return s
    # s = a + xi here with xi < omega^(d+1).
    return s[:-d-1]+(s[-d-1]+1,)+(
        s[-d:] if d and s[-d-1]>a[-d-1] else
        sublow(s[-d:],a[-d:]) if d else ())

def sublow(s,a):
    for i,(u,v) in enumerate(zip(s,a)):
        if u!=v:
            assert u>v
            return (0,)*i+(u-v,)+s[i+1:]
    return (0,)*len(s)

class Column(NamedTuple):
    parents: dict
    path: list[int]

    def leaves(self):
        return sorted(self.parents)

    def slot(self,a):
        return 2*self.leaves().index(a)+1

    def node(self,a,side=0):
        return self.path[self.slot(a)+side]

def shoot(cols,c,y,a):
    while y is not None and y>c:
        y=cols[y].parents.get(a)
    return y==c

# This slow definition uses the literal existential definition of extend;
# it does not assume that the maximum direct parent is preserved.
def push(cols,lim,c,a,d):
    assert a in cols[c].parents
    assert shift(a,d+1)<=lim
    assert all(s<=a or shift(a,d+1)<=s for s in cols[c].parents)
    B=[shoot(cols,c,y,a) for y in range(len(cols))]
    def move(y,s):
        return skip(a,d,s) if B[y] else s
    out=[]
    for y,col in enumerate(cols):
        new={move(y,s):None for s in col.parents}
        if B[y]:
            assert a not in new
            new[a]=None
        for x in range(y):
            for s in cols[x].parents:
                if shoot(cols,x,y,s):
                    t=move(x,s)
                    assert t in new
                    new[t]=x
                    if s==a:
                        new[s]=x
        out.append(Column(new,[]))
    return out

def align(cols,lim,c,u,b):
    out=cols
    leaves=cols[u].leaves()
    count=0
    for s,t in zip(leaves,leaves[1:]):
        if t>b:
            break
        if t not in out[c].parents:
            out=push(out,lim,c,s,degree(t))
            count+=1
    stats['largest_alignment']=max(stats['largest_alignment'],count)
    return out

def paste(cols,H,c,u,b):
    out=cols[:u]
    for z in range(c,len(H)):
        y=z+(u-c)
        new={}
        for s,x in H[z].parents.items():
            if z==c and s<b:
                j=cols[u].parents[s]
            elif x is None or x<c:
                j=x
            else:
                j=x+(u-c)
            new[s]=j
        out.append(Column(new,[]))
    # Independently compare the resulting transitive closure to paste.
    for y in range(u,len(out)):
        z=y-(u-c)
        for x in range(y):
            for s in out[x].parents:
                if x<c:
                    truth=shoot(H,x,z,s)
                elif x<u:
                    truth=s<b and shoot(cols,x,u,s) and shoot(H,c,z,s)
                else:
                    truth=shoot(H,x-(u-c),z,s)
                assert truth==shoot(out,x,y,s),(x,y,s)
    return out

def targets(col,parent,a):
    # Actual target sequence up to and including B(a).
    g=[col.path[0]]
    par=parent.leaves()
    own=col.leaves()
    for i,t in enumerate(par):
        g.append(col.node(t))
        if t==a:
            return g+[col.node(t,1)]
        j=bisect_left(own,par[i+1])
        g.append(col.node(own[j-1],1))
    raise ValueError(a)

def check_face(row,src,tgt,i):
    assert row.p>1
    assert tuple(src[:i+1])==row.src(),(i,src,row)
    assert row.center()==src[i+1],(i,src,row)
    assert tuple(tgt[:i+1])==row.imgs(),(i,tgt,row)

class Board(NamedTuple):
    pat:list
    cols:list[Column]
    lim:tuple
    tail:list[int]

    def check(self):
        x,cols,lim,tail=self
        k=len(lim)-1
        all_nodes=[]
        A=set()
        caps={0:set(),1:set()}
        for j,col in enumerate(cols):
            path=col.path
            leaves=col.leaves()
            actual=leaves+[lim]
            if j+1<len(cols):
                actual.append(shift(lim,k))
            assert len(path)==2*len(actual)+1
            assert all(x[t].father()==v for v,t in zip(path,path[1:])),(j,path)
            all_nodes+=path
            newA=set()
            def quiet(v):
                return len(x[v].src())<=2 or x[v].cut() in A
            for i,t in enumerate(actual):
                a,b=path[2*i+1:2*i+3]
                assert quiet(a),(j,t,'A',x[a])
                newA.add(a)
                if t<lim and col.parents[t] is not None:
                    other=cols[col.parents[t]]
                    m=other.slot(t)
                    g=targets(col,other,t)
                    check_face(x[a],other.path,g,m)
                    check_face(x[b],other.path,g,m+1)
                elif i==0 or degree(t)==0:
                    assert quiet(b),(j,t,'B',x[b])
                else:
                    d=degree(t) if t<=lim else 1
                    prev=path[2*i]
                    if t>=lim and x[b].p>1:
                        v=x[b].cut()
                        assert v in caps[int(t>lim)]
                        assert x[b].src()[-3:]==(x[x[v].father()].father(),x[v].father(),v)
                        assert x[b].imgs()[-3:]==(prev,a,b)
                    else:
                        assert x[b]==triple(prev,a,b),(j,t,x[b])
                        for h in range(1,d):
                            assert x[b+h]==sibling(prev,a,b,b+h)
                            assert b+h<(path[2*i+3] if 2*i+3<len(path) else tail[0])
                if t>=lim:
                    caps[int(t>lim)].add(b)
            A|=newA
        all_nodes+=tail
        assert tail and tail[-1]==len(x)-1
        assert all_nodes==sorted(set(all_nodes))
        assert set(all_nodes)<=set(chain(x,len(x)-1))
        stats['checks']+=1
        stats['max_rows']=max(stats['max_rows'],len(x)-1)
        return self

    def push(self,c,a,d):
        x,cols,lim,tail=self
        H=push(cols,lim,c,a,d)
        b=cols[c].path[cols[c].slot(a)+3] # B(t) with t the next leaf
        y=seek(x,b)
        while x[y[-1].cut()].p!=1:
            y,_=step(y,1)
            stats['indirect_trigger']+=1
        assert len(x[y[-1].cut()].pts)==3
        if d:
            y,_=step(y,2,stop=y[-1].cut()+d)
        else:
            y,_=step(y,1)
        base=cols[c].node(a,1)
        p=cols[c].path[cols[c].slot(a)+2]
        n=len(x)-1
        assert y[n]==triple(base,p,n)
        for j in range(1,d+1):
            assert y[n+j]==sibling(base,p,n,n+j)
        z,phi=step(y,2 if d else 3,stop=tail[-2])
        out=cols[:c]
        for j in range(c,len(cols)):
            end=phi[cols[j].path[-1]]
            count=1+2*(len(H[j].parents)+1+(j+1<len(cols)))
            out.append(Column(H[j].parents,chain(z,end)[-count:]))
        stats[f'push_{d}']+=1
        return Board(z,out,lim,[phi[v] for v in tail[:-1]]).check()

    def stroke(self,c,u,b):
        x,cols,lim,tail=self
        assert c<u and shoot(cols,c,u,b)
        H=align(cols,lim,c,u,b)
        out=paste(cols,H,c,u,b)
        v=cols[u].node(b)
        y=seek(x,v)
        while y[-1].cut()!=cols[c].node(b):
            y,_=step(y,1)
            stats['vertical_rewind']+=1
        g=targets(cols[u],cols[c],b)
        i=cols[c].slot(b)
        check_face(y[-1],cols[c].path,g[:i]+[len(y)-1],i)
        z,phi=step(y,2,stop=tail[-2])
        for j in range(c,len(cols)):
            end=phi[cols[j].path[-1]]
            count=1+2*(len(H[j].parents)+1+(j+1<len(cols)))
            out[j+u-c]=Column(out[j+u-c].parents,chain(z,end)[-count:])
        stats['stroke']+=1
        return Board(z,out,lim,[phi[v] for v in tail[:-1]]).check()

    def recharge(self,u,n):
        x,cols,lim,tail=self
        assert u+1<len(cols)
        b=cols[u].path[-1]
        y=x[:b+1]
        while y[-1].p>1:
            y,_=step(y,1)
        assert y[-1]==triple(*cols[u].path[-3:])
        z,_=step(y,n)
        out=cols[:u]+[Column(cols[u].parents,cols[u].path[:-2])]
        reserve=chain(z,len(z)-1)[-n:]
        stats['recharge']+=1
        return Board(z,out,lim,reserve).check()

def start(k,n,w,reserve):
    assert k>=1 and n>=1 and w>=3
    x,_=step(seed(k),n+3)
    q=x[:-k]
    spine=chain(q,len(q)-1)
    L=(len(spine)-2)//2
    assert len(spine)==2*L+2
    assert L==2*n+5
    tracks=[spine[:2*n+5],spine[L+1:L+1+2*n+5]]
    sites=[]
    z,_=step(q,w-1,sites=sites)
    for phi in sites:
        tracks.append([phi[t] for t in tracks[1]])
    labels=[(0,)*k+(1,)]+[(i,)+(0,)*k for i in range(1,n)]
    cols=[Column({a:j-1 if j else None for a in labels},p) for j,p in enumerate(tracks)]
    lim=(n,)+(0,)*k
    # Add a final expendable column, then use the actual last marker to recharge.
    return Board(z,cols+[None],lim,[]).recharge(w-1,reserve)

def stress(examples=80):
    from random import Random
    rng=Random(87211)
    for case in range(examples):
        k,n,w=rng.randrange(1,5),rng.randrange(1,4),rng.randrange(3,6)
        board=start(k,n,w,11)
        for depth in range(8):
            cols=board.cols
            opt=[(i,a,d) for i,col in enumerate(cols)
                 for a,t in zip(col.leaves(),col.leaves()[1:]+[board.lim])
                 for d in range(degree(t))]
            cuts=[(i,j,s) for i,col in enumerate(cols) for j in range(i+1,len(cols))
                  for s in col.parents if shoot(cols,i,j,s)]
            if cuts and (not opt or rng.random()<0.46):
                i,j,s=rng.choice(cuts)
                board=board.stroke(i,j,s)
                if j+1==len(cols) and rng.random()<0.7:
                    board=board.recharge(j,11)
            elif opt:
                board=board.push(*rng.choice(opt))
            if len(board.pat)>10000: break

def cold_start():
    for k in (1,2,3,4):
        board=start(k,5,23,7)
        a=board.cols[0].leaves()[0]
        board=board.push(17,a,k-1)
        board=board.stroke(0,22,board.cols[0].leaves()[1])
        board.recharge(22,9)

def many_gaps():
    for k in (1,2,3):
        board=start(k,3,4,10)
        a,b,c=board.cols[0].leaves()
        # Two omitted labels in the first interval and one in the second.
        board=board.push(1,a,k-1)
        board=board.push(2,shift(a,k-1),0)
        board=board.push(1,b,0)
        board=board.stroke(0,3,c)
        board=board.recharge(3,6)
        board.push(0,b,k-1)

def compared():
    global interpreter
    p=Path(__file__).resolve().parents[2]/'tmp/refs'/'laver-table-results'/'iblp'/'code'
    sys.path.insert(0,str(p))
    import iblp_original
    interpreter=iblp_original
    board=start(2,1,3,5)
    a=board.cols[0].leaves()[0]
    board=board.push(1,a,1)
    board=board.stroke(0,2,a)
    board=board.recharge(2,3)
    board.push(1,a,0)
    board=start(3,2,3,5)
    a,b=board.cols[0].leaves()
    board=board.push(2,a,2)
    board=board.stroke(0,2,b)
    board=board.recharge(2,7)
    interpreter=None

def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--compare',action='store_true')
    ap.add_argument('--save',action='store_true')
    opts=ap.parse_args()
    if opts.compare:
        compared()
    cold_start()
    many_gaps()
    stress()
    s=json.dumps(dict(stats),sort_keys=True,indent=2)
    print(s)
    if opts.save:
        Path(__file__).with_name('iblp-results.json').write_text(s+'\n',encoding='utf8')

if __name__=='__main__':
    main()

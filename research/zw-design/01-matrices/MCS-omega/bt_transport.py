"""Embed the renaming and lane arithmetic of one BTBMS-C2 plan.
All n use the same reachable MCS-omega input. The charts depend on the
plan, so this is NOT an embedding of the whole BTBMS order.
"""
from pathlib import Path
import sys

# Optional comparison. Make btbms_c_minimal available on PYTHONPATH.
import btbms_c_minimal as B
from mcs_omega import expand,seed


def standard(H):
    """Use the proved finite first-cell reductions twice. Only keep H small in tests."""
    a,delta,c,D,R=3*H,6*H,10*H,4*H,2*H
    j=c+D
    b=expand(seed(3),a+delta)
    assert all(b[i][0]==(i-1,((i-1,i),)) for i in range(a+1,a+delta+1))
    b=b[:-1]+(((3,((a,a+delta),)),),)
    b=expand(b,1)[:j+1]
    assert all(b[t][0][1]==((t-1,t),) and b[t][0][0]>=1 for t in range(c+1,j+1))
    b=b[:-1]+(((1,((c,j),)),),)
    b=expand(b,1)[:j+R+1]
    assert b[-1][-1]==(0,tuple((z,z+D) for z in range(c,c+R+1)))
    return b


class Chart:
    def __init__(self, term):
        x=len(term)-1
        self.plan=B.prepare(term[:-1],term[-1])
        if self.plan is None: raise ValueError("a copying move is required")
        C=self.plan
        p,r,u=C.start,C.root,C.binding
        assert 0<=r<=p<x and (u==r or r<u<=x and u>=p)
        if u==x: assert r==p
        w=x-p
        H=2*x+3
        a,c,P,J,D=3*H,10*H,12*H,14*H,4*H
        self.H,self.c,self.D,self.J,self.w=H,c,D,J,w
        self.early={9*H:0}
        self.tags={}
        self.schema=[]
        for i in range(r+1):
            if i<r or u==r: self.early[9*H+1+i]=i+1
        if u!=r: self.tags[c]=r+1
        for i in range(max(p,r+1),x):
            tag=J+i-u if u!=r and i>=u else P+i-p
            self.tags[tag]=i+1
        table={val:t for t,val in (self.early|self.tags).items()}
        assert len(table)==len(self.early)+len(self.tags)
        for i,(lane,q) in enumerate(term[p:x]):
            ell=C.first_lane if not i else lane
            assert 0<=ell<H and q in table
            coord=table[q]
            bank=int(coord>=J)
            t=J-w+i+2*H*bank
            # A marked pair is selected by its fixed (left) source, never by
            # computing the desired value after transport.
            tag_source=coord-6*H-bank*D
            self.schema.append((t,bank,a+H+ell,tag_source))
        self.prefix=term[:-1]

    def read(self,target,n):
        H,c,D,w=self.H,self.c,self.D,self.w
        C=self.plan
        assert len(target)==self.J+2*H+n*D
        result=list(self.prefix)
        tags=dict(self.early)
        for k in range(n+1):
            for tag,addr in self.tags.items():
                if k and tag==c: continue
                tags[tag+k*D]=addr+k*w
        if C.binding==len(self.prefix):
            assert C.start==C.root
            for k in range(1,n+1): tags[c+k*D]=C.root+1+k*w
        for b in range(1,n+1):
            for t,bank,level,pointer in self.schema:
                word=target[t+b*D]
                h,g=word[-1-bank]
                assert h==2
                rows=dict(g)
                k,ell=divmod(rows[level]-c-bank*D,D)
                assert k==b
                result.append((ell+k*C.rise,tags[rows[pointer]]))
        return tuple(result)


if __name__=="__main__":
    from random import Random
    from time import monotonic
    from collections import Counter
    rng=Random(426)
    clock=monotonic()
    stats=Counter()
    seen={}
    for i in range(2000):
        g=B.seed(rng.randint(1,7))
        for _ in range(20):
            if not 1<len(g)<=14:break
            if g[-1][1]:
                ch=Chart(g)
                if len(g)<=13: seen.setdefault(len(g),{})[g]=ch
                stats["plans"]+=1
            g=B.expand(g,rng.choice([0,1,1,1,2,2,3,4]),max_tokens=96)
        if monotonic()-clock>6:break
    g=B.seed(3)
    for n in [1,1,0,1,1,0,2,1,3,1]: g=B.expand(g,n)
    assert any(bank for t,bank,v,q in Chart(g).schema)
    seen.setdefault(len(g),{})[g]=Chart(g)
    for length,pool in sorted(seen.items()):
        H=2*length+1
        m=standard(H)
        for n in range(5):
            a=expand(m,n)
            for g,ch in pool.items():
                p=ch.plan
                assert ch.read(a,n)==B.expand(g,n)
                stats["examples"]+=1
                stats["shift"]+=p.rise>0
                stats["fixed"]+=p.binding==p.root
                stats["old"]+=p.root<p.binding<len(g)-1
                stats["new"]+=p.binding==len(g)-1
                stats["upper_bank"]+=any(u for _,u,_,_ in ch.schema)
        if monotonic()-clock>14:raise TimeoutError("bounded test")
    print(stats,round(monotonic()-clock,3))
    a=B.expand(B.seed(2),2)
    b=B.expand(a,1)
    print("naive cut",a,B.prepare(a[:2],a[2]),b,B.prepare(b[:-1],b[-1]))

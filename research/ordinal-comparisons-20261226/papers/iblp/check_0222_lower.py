"""Simulate default SRPD inside original iBLP, including unit-price refinement.
Only Python 3.9+, see 0222-lower.md. All numbers count actual visible columns,
plus the implicit root 0. One segment starts at each worker and each new split.
"""
from check_0221 import turn,trim,top,expose,activate,dim,chain,face,ib,pattern,ST
from check_sheet import ROOT
import sys,random
sys.path.insert(0,str(ROOT/'../../notations/SRPD'))
import srpd

def step(s,x):return s.rows[0][x-1]
def q(s,x):return s.rows[x][-2]
def p(s,x):return s.rows[x][-1-step(s,x)]
def z(s,x):return s.rows[x][-step(s,x)]
def above(s,x,y):
    while y>x:y=q(s,y)
    assert x==y,(x,y)
def first(s,x,y):
    # starting with x, the source of y is x[0:3]
    assert step(s,y)==3 and s.rows[y]==x[:3]+[q(s,y),y],(x,y,s.rows[y])

class Test:
    def __init__(self,x,start='02220'):
        assert x>=2
        self.own='--own' in sys.argv
        if self.own:
            self.fan=True
            self.init_own(x)
            return
        raised='--raised' in sys.argv
        self.fan=raised or '--fan' in sys.argv
        if raised:
            start='022200'+'1'*8+'2'+'1'*5+'20'
        elif self.fan:
            start='0222001111120'
            assert ib._pattern_equal(pattern(start),pattern('02220101111120'))
        s=turn(pattern(start),x+1)
        h=22 if raised else 4
        for j in range(int(raised),x):
            t=j+2
            assert s.rows[h]==chain(s,h,2) and step(s,h)==1,(x,j,h,[(i,s.rows[i],step(s,i)) for i in range(h-5,min(top(s),h+9))])
            u=top(s)
            s=turn(expose(s,h),2)
            trim(s,u)
            if raised:delta=3*t+2
            elif self.fan:delta=2*t+4+2*j
            else:delta=2*t+3+(j if start=='02220' else 0)
            s,(h,)=activate(s,[h+delta])
        self.s=s
        self.last=q(s,q(s,h))
        trim(s,q(s,h))
        self.work=list(range(x+1))
        self.pal=[list(range(i)) for i in self.work]
        self.weights=[1]*x
        self.arcs=[[i-1]*(i-1) for i in self.work]
        self.true=srpd.expand(srpd.INITIAL,x)
        self.check([top(s)])

    def init_own(self,x):
        # Prices may now be introduced within the paying column itself.
        s=pattern('022200'+'1'*8+'2'+'1'*7)
        assert top(s)==17 and s.rows[-1]==[11,17]
        if x==2:trim(s,16)
        else:s=turn(s,x-1)
        for i in range(1,x):
            t=i+2
            e=top(s);h=e-t-2
            assert s.rows[h]==chain(s,h,2) and step(s,h)==1
            assert q(s,e)==h+1
            prev=e-(t+3)
            s=turn(s,2)
            trim(s,e+1)
            s=turn(expose(s,h+1),2)
            trim(s,e+1+t)
            if i==x-1:
                self.last=top(s)-1
                break
            s,phi=blocks(s,1)
            trim(s,phi[h])
            s,(next_e,)=activate(s,[phi[prev]])
            trim(s,next_e)
        self.s=s
        self.work=list(range(x))
        self.pal=[list(range(i)) for i in self.work]
        self.weights=[1]*(x-1)
        self.arcs=[[i-1]*i for i in self.work]
        self.true=srpd.expand(srpd.INITIAL,x)
        self.check([top(s)])

    def check(self,spares=()):
        s=self.s
        work=self.work;pal=self.pal;ws=self.weights
        assert work==sorted(set(work)) and work[0]==0 and work[-1]==len(ws)==len(pal)-1
        seg=[None]*len(pal);H=[None]*len(ws)
        tau=self.last
        for j in reversed(range(len(pal))):
            seg[j]=chain(s,tau,len(pal[j])+2+2*(j<len(ws)))
            if j:
                h=seg[j][0]
                if j in work and not self.fan:h=q(s,h)
                H[j-1]=h
                tau=q(s,h)
        F=[seg[j] for j in work]
        assert len(work)==len(self.arcs)==len(self.true)+1-int(self.own)
        clr={};P1={}
        i=-1
        for j,(a,X) in enumerate(zip(pal,seg)):
            if j in work:i+=1
            depth=sum(ws[g] for g in a)
            for k,g in enumerate(a):
                assert g<j and pal[g]==a[:k],(j,g,k,a,pal[g])
            if j in work:
                assert depth<=i,(j,a,i,depth,ws)
            else:
                assert a==pal[j-1]+[j-1]
            if j:first(s,seg[j-1],X[1])
            P1[X[1]]=j
            clr[X[1]]=clr[X[2]]=None
            for k,g in enumerate(a,3):
                y=X[k]
                assert dim(s,y)>=2 and dim(s,q(s,y))>=2 and step(s,q(s,y))>1,(j,k,y,s.rows[y])
                assert clr[p(s,y)]==clr[z(s,q(s,y))]==g,(j,k,y,g,p(s,y),z(s,q(s,y)),clr)
                clr[y]=g
            if j<len(ws):
                t=len(a)+3;h=H[j]
                assert s.rows[h]==X[-2:]+[h] and step(s,h)==1
                V=list(range(h,h+t+2))
                for l in range(1,t+1):face(s,X,V,l)
                assert s.rows[V[-1]]==X+V and step(s,V[-1])==t+2
                e=h+t+2
                assert q(s,e)==h+1
                last_price=depth+ws[j]-1
                if self.own and last_price==0:
                    assert s.rows[e]==[h+1,e],(s.rows[e],h,e)
                    idx=None
                else:
                    idx=P1[p(s,e)]
                    first(s,seg[idx],e)
                    assert last_price<=i and work[last_price]-int(self.own)<=idx<=j,(j,last_price,idx,work)
                if j+1 in work and not self.fan:
                    assert seg[j+1][:2]==[h+1,e] and idx==j
                else:
                    assert seg[j+1][0]==h and seg[j+1][1]>e
                    if j+1 not in work:
                        for l in range(1,t+1):face(s,X,seg[j+1],l)
                assert dim(s,X[t])<=1 or clr[p(s,X[t])] is None
                clr[X[t]]=j;clr[X[t+1]]=None
            for u in (X[1],X[2],*(() if j==len(ws) else (X[-1],))):
                assert dim(s,u)<=1 or clr[p(s,u)] is None,(j,u,s.rows[u])
        for i,(a,X,row) in enumerate(zip(work,F,self.arcs)):
            actual=[]
            assert len(row)<=len(pal[a])
            for l,c in enumerate(row):
                g=pal[a][l];b=work[c]
                last=work[c+1]-1
                allowed=pal[last]+[last] if self.own else pal[b]
                assert allowed[:l+1]==pal[a][:l+1],(i,c,l,pal)
                face(s,seg[work[c+1]-1],X,l+2)
                actual.extend([c+int(self.own)]*ws[g])
            assert actual==(self.true if self.own else [[]]+self.true)[i],(i,actual,self.true)
        assert top(s)==(spares[-1] if spares else self.last)
        for u in spares:above(s,F[-1][0],u)
        self.F,self.S,self.H=F,seg,H
        ST['checks']+=1

    def delete(self):
        self.true=srpd.expand(self.true,0)
        if not self.true:return
        self.arcs.pop()
        self.work.pop()
        j=self.work[-1]
        self.weights=self.weights[:j]
        self.pal=self.pal[:j+1]
        self.last=self.F[-2][-3]
        trim(self.s,self.F[-2][-2])
        ST['deletes']+=1
        self.check([top(self.s)])

    def split(self,j,beta,spares):
        # Split one expanded price. S[j] covers positions 0..t+1.
        s=self.s;h=self.H[j];a=self.pal[j]
        t=len(a)+3;w=self.weights[j]
        assert 0<beta<w
        boundary=beta+sum(self.weights[g] for g in a)
        want=self.F[boundary-int(self.own)]
        u=spares.pop()
        assert u==top(s)
        s=turn(expose(s,h),2)
        e=u+t+2
        trim(s,e)
        while p(s,e)!=want[1]:
            assert p(s,e)>want[1]
            s=turn(s,1)
            ST['seeks']+=1
        first(s,want,e)
        s=turn(s,2)
        assert p(s,e)==p(s,want[1])
        trim(s,e+1)
        s=turn(expose(s,u+1),2)
        trim(s,e+1+t)
        assert s.rows[-1]==self.S[j]+[u]+list(range(e+1,e+2+t))
        s,phi=blocks(s,1)
        trim(s,phi[u])
        end=[phi[v] for v in [self.last]+spares]
        self.s,Y=activate(s,end)
        self.last=Y[0]
        spares[:]=Y[1:]
        for k,i in enumerate(self.work):
            if j in self.pal[i]:
                r=self.pal[i].index(j)
                if r<len(self.arcs[k]):
                    self.arcs[k].insert(r,self.arcs[k][r])
                    ST['repetitions']+=1
            self.work[k]+=int(i>j)
        nm=[[z for v in row for z in ([v] if v<j else [j,j+1] if v==j else [v+1])]
            for row in self.pal]
        nm.insert(j+1,a+[j])
        self.pal=nm
        self.weights[j:j+1]=[beta,w-beta]
        if j+2 not in self.work:
            ST['internal']+=1
        if top(self.s)>Y[-1]:trim(self.s,Y[-1])
        self.check(spares)
        ST['splits']+=1

    def ordinary(self,m,order='left'):
        assert m>0 and self.arcs[-1]
        g=self.pal[-1][len(self.arcs[-1])-1]
        if self.weights[g]>1:
            assert order=='lazy' and top(self.s)>self.last
            self.split(g,self.weights[g]-1,[top(self.s)])
            g=self.pal[-1][len(self.arcs[-1])-1]
        assert order=='lazy' or max(self.weights)==1
        s=self.s
        ch=self.arcs[-1];ell=len(ch)+1;c=ch[-1]
        x=len(self.work)-1;span=x-c
        offset=max(self.work[c],g) if self.own else self.work[c]
        ST['delayed']+=int(offset>self.work[c])
        if offset>self.work[c]:
            ST['delayed copies']+=m
            ST['delayed jump']+=int(span>1)
            ST['skipped max']=max(ST['skipped max'],offset-self.work[c])
        width=self.work[x]-offset
        u=self.F[x][ell];v=self.S[offset][ell]
        trim(s,u)
        for g in range(self.work[c+1]-1,offset,-1):
            face(s,self.S[g],self.F[x],ell)
            s=turn(s,1)
            ST['alias']+=1
        face(s,self.S[offset],self.F[x],ell)
        assert p(s,u)==v
        s,phi=blocks(s,m)
        def lift(vv,k):return phi[vv+(k-1)*(u-v)]
        fin=offset if c==x-1 else self.work[x-1]
        self.last=lift(self.S[fin][-3],m)
        end=lift(self.F[x][1],m)
        trim(s,end)
        self.true=srpd.expand(self.true,m)
        row=self.arcs[:-1]
        work=self.work[:-1]
        pal=self.pal[:-1]
        w=self.weights.copy()
        for k in range(1,m+1):
            for j in range(offset,self.work[-1]):
                pal.append([g+k*width if g>=offset else g for g in self.pal[j]])
                if j in self.work or j==offset:
                    i=c if j==offset else self.work.index(j)
                    work.append(j+k*width)
                    a=[]
                    for l in range(max(len(self.arcs[i]),len(ch)-1 if i==c else 0)):
                        if i==c and l<len(ch)-1:t=ch[l];b=k-1
                        else:t=self.arcs[i][l];b=k
                        a.append(t+b*span if t>=c else t)
                    row.append(a)
                if k==m and j==fin:break
                low=sum(self.weights[g] for g in self.pal[j])
                high=low+self.weights[j]
                price=c+int(self.own)
                w.append(self.weights[j]+(k*span if low<=price<high else 0))
                ST['inner price']+=int(low<price<high)
        self.arcs,self.work,self.pal,self.weights=row,work,pal,w
        self.s=s
        self.check([end])
        count=sum(w)-len(w)
        ST['copies']+=m
        if order=='lazy':return
        if not count:
            trim(self.s,self.last)
            self.check()
            return
        s=expose(s,self.F[-1][1])
        delta=end-self.F[-1][1]
        # The first point of each new block has q-parent F_last(0).
        self.s=turn(s,count+1)
        spares=[end+j*delta for j in range(count)]
        trim(self.s,spares[-1])
        self.check(spares)
        while spares:
            choices=[j for j,u in enumerate(self.weights) if u>1]
            j=choices[-1 if order=='right' else 0]
            t=self.weights[j]
            beta=(1 if order=='left' else t//2 if order=='middle' else t-1)
            self.split(j,beta,spares)
        assert all(w==1 for w in self.weights)

def blocks(s,m):
    n=top(s);v=p(s,n)
    B=s
    for i in range(m):B=ib._copy_full(B)
    B.cut()
    phi={};rec={}
    u=n
    while u<=top(B):
        phi[v+len(phi)]=u
        ib._mark_completion(B,u,rec)
        u+=ib._native_completion(B,u,rec)+1
    ac=turn(s,m+1)
    assert ib._pattern_equal(B,ac)
    return ac,phi

def run(parts,order='lazy',verbose=False):
    it=iter(map(int,parts))
    t=Test(next(it))
    for k in it:
        if verbose:print('before',k,top(t.s),t.true,t.pal)
        if not k or not t.arcs[-1]:t.delete()
        else:t.ordinary(k,order)
        if not t.true:break
    if verbose:print('result',top(t.s),t.true,t.pal)

def batch(num):
    import copy
    rng=random.Random(12015)
    for n in range(2,8):
        t=Test(n)
        for i in range(num):
            cur=copy.deepcopy(t)
            for k in range(12):
                if len(cur.arcs)>17 or top(cur.s)>950:break
                if (not cur.arcs[-1]) or rng.randrange(6)==1:
                    cur.delete()
                    if not cur.true:break
                else:
                    cur.ordinary(rng.choice([1,1,1,2,2,3]),'lazy')
    for path in ['5111011020111','61110110111201','4111101111121','51110110201101']:
        run(path)
    run('42111','left')
    run('43','middle')
    run('33','right')

def stress():
    import copy
    assert '--own' in sys.argv
    for prefix in ['51110110201','51110110301','6111011011120','51110110201001']:
        t=Test(int(prefix[0]))
        for k in map(int,prefix[1:]):
            if k and t.arcs[-1]:t.ordinary(k,'lazy')
            else:t.delete()
        for extra in ['111','21','201','31','1011','2010','00121','010211','2101']:
            cur=copy.deepcopy(t)
            for k in map(int,extra):
                if top(cur.s)>1860:break
                if k and cur.arcs[-1]:cur.ordinary(k,'lazy')
                else:cur.delete()

if __name__=='__main__':
    args=[a for a in sys.argv if a not in ('--fan','--raised','--own')]
    if args[1:2]==['--batch']:batch(int(args[2]))
    elif args[1:2]==['--stress']:stress()
    elif len(args)>1:run(args[1],args[2] if len(args)>2 else 'lazy',True)
    else:
        for i in range(2,9):run(str(i)+'0'*i)
    print(ST)

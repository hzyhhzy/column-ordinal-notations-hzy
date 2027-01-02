"""Probe the geometric part of the 0221 projection with nonlocal tails.
No ordinal prices are checked by this file. All displayed graphs use native keys.
"""
from collections import Counter
from random import Random
from types import FunctionType
import sys
import check_0221_upper as base
from check_0221_upper import Line, label, chain, native, aux, audit
D4 = '022200' + '1'*8 + '2' + '1'*7
count = Counter()
seen = {}
env = vars(base).copy()
env['payload'] = lambda *args: ()
inventory = FunctionType(base.inventory.__code__, env, argdefs=(None,))
env['inventory'] = inventory
env['rebuild'] = lambda *args: None
hot = FunctionType(base.hot.__code__, env)
def tip(p):
    return '.'.join(map(str,p.pts)) + '/' + str(p.step)
def brief(F,start=1):
    return '\n'.join(str(i)+' '+tip(r)+(' h'+str(r.hot) if r.hot>=0 else '') for i,r in enumerate(F) if i>=start)
def earlier(F,h,u):
    y=F[u].V[1]
    for k in range(u+1,len(F)):
        r=F[k]
        if r.q<y:break
        hits=[x for x in r.pts if x!=y and x<=u]
        if hits:yield k,r
def observe(key,F,path,*data):
    if key not in seen or len(path)<len(seen[key][0]):
        seen[key]=(path,*data)
    count[key]+=1
def inspect(F,path):
    sockets={r.q:r.hot for r in F[1:] if r.hot>=0}
    G,pos=aux(F,sockets)
    H={i:v for i,v in enumerate(F[1:],1) if v.hot>=0}
    an=[set()]
    ll=[set()]
    for i,r in enumerate(F[1:],1):
        an.append(an[r.q]|{i})
        direct={h for h in an[-2 if r.q==i-1 else r.q]&H.keys() if H[h].pts[0]==r.p}
        ll.append(ll[r.p]|direct if r.d>1 else set())
    # Inspect each terminal closure, including those below changed staircases.
    tails=Counter()
    for u,z in enumerate(F[1:],1):
        if z.d<3 or z.step!=z.d+1:continue
        h=z.V[0]
        if h not in H:continue
        r=F[h]
        s=chain(F,r.q,r.hot)
        if z.p!=r.q:continue
        assert s==list(z.U)
        count['closures']+=1
        xs=list(earlier(F,h,u))
        if not xs:continue
        tails[h]+=1
        data=(h,u,xs[0][0],tip(xs[0][1]))
        observe('external',F,path,*data)
        if tails[h]>1:observe('two_tails',F,path,*data)
        if len(xs)>1:observe('multiple',F,path,*data)
        y=z.V[1]
        if len(F)>u+2 and F[u+2].q>=y:observe('long',F,path,*data)
        if xs[0][0]!=u+1:observe('delayed',F,path,*data)
        for k,t in xs:
            d=(h,u,k,tip(t))
            if t.d>1:observe('high',F,path,*d)
            if t.p>s[1]:observe('late',F,path,*d)
            if t.pts[0]<s[0]:observe('leap',F,path,*d)
            if t.p<=u and t.p!=y and t.d!=1:observe('high_charge',F,path,*d)
            if t.p<=u and t.p!=y and ll[t.p]:observe('priced',F,path,*d)
            if t.p<=u and t.p!=y and h in ll[t.p]:observe('cycle',F,path,*d)
            if t.p<=u and t.p!=y and t.pts[0]==s[0] and t.d>=2:observe('ownhigh',F,path,*d)
            if any(z1 in ll[v] for z1 in (h,) for v in t.pts if v<i):observe('heated',F,path,*d)
            if any(x!=y and h<=x<=u for x in t.pts):observe('interior',F,path,*d)
    return inventory(F)
def plain(F):
    n=len(F)-1;t=F[n];c=t.p
    def f(x):
        if x>=c:return x+n-c
        return x if x<t.pts[0] else t.V[t.U.index(x)]
    return F[:-1]+[v.mapped(f,0) for v in F[c:]]
def start(m):
    path=D4+str(m)
    a=native.reconstruct_pattern_list(list(map(int,path)),True)[1][-1]
    F=[None]+[Line(tuple(r),l,hot=0 if i==4 else 1 if (i-11)%6==0 and i>=11 else -1) for i,(r,l) in enumerate(zip(a.rows[1:],a.rows[0]),1)]
    return F,a
def advance(F,n):
    N=len(F)-1
    if not n or not F[-1].p:return F[:-1]
    for _ in range(max(1,n-1)):
        F=plain(F) if F[-1].hot<0 else hot(F,None)[0]
    return F[:N+1] if n==1 else F[:-1]
def trial(m,path,detail=False):
    F,a=start(m)
    p=str(m)
    try:
        inspect(F,p)
        for n in path:
            if len(F)<=1:break
            if len(F)>120:n=0
            p+=str(n)
            a=native._apply_number(a,n,True)[0]
            F=advance(F,n)
            assert [list(r.pts) for r in F[1:]]==a.rows[1:] and [r.step for r in F[1:]]==a.rows[0]
            inspect(F,p)
            count['states']+=1
    except Exception:
        print('failed',p)
        print(brief(F)[-1360:])
        raise
    if detail:print(p,brief(F),sep='\n')
if __name__=='__main__':
    if len(sys.argv)>2:
        for p in sys.argv[2:]:trial(int(p[0]),map(int,p[1:]),True)
    else:
        rng=Random(9559)
        for p in ['20200002','2000002','20300002','202000020000000011112']:
            trial(int(p[0]),map(int,p[1:]))
        for _ in range(int(sys.argv[1])):
            trial(rng.choice([0,2,3,4]),[rng.choice([0,0,0,0,0,1,1,1,2,2,3]) for _ in range(35)])
    print(count)
    for k,v in seen.items():print(k,*v)

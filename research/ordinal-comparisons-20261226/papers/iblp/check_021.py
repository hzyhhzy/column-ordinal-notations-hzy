"""Finite checks for 021.md. Python 3.9+. No dependencies except the cited clones."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
from math import inf
import random, sys, json
sys.path.insert(0, str(Path(__file__).resolve().parents[2]/'tmp/refs/laver-table-results/iblp/code'))
import iblp_original as native

stats = Counter()

@dataclass(frozen=True)
class Line:
    pts: tuple
    step: int
    root: int = 0
    hot: int = -1

    @property
    def q(self): return self.pts[-2]
    @property
    def p(self): return self.pts[-1-self.step]
    @property
    def d(self): return len(self.pts)-1-self.step
    @property
    def V(self): return self.pts[self.step:]
    @property
    def U(self): return self.pts[:self.d+1]
    def mapped(self, f, root):
        return Line(tuple(map(f, self.pts)), self.step, root, self.hot)

def ladder(s,b,root):
    # Before appending the first point b.
    k = len(s)-3
    assert k >= 0
    return [Line(tuple(s[:j+2]+([s[j+2]] if j<k else [])+[s[-1]]+list(range(b,b+j+1))),
                 j+3-(j==k), root) for j in range(k+1)]

def product(n):
    a = [None]
    for r in range(0,4*n,4):
        a += [Line((r,r+1),1,r),Line((r,r+1,r+2),1,r),
              Line((r,r+1,r+2,r+3),2,r),Line((r+2,r+3,r+4),1,r,0)]
    return a

def chain(a,b,k):
    s = [b]
    for _ in range(k+3): s.append(a[s[-1]].q)
    return s[::-1]

def anchors(a):
    return {v.q+v.hot+0.5 for v in a[1:] if v.hot>=0}

def initial(a):
    pts = sorted(list(range(len(a)))+list(anchors(a)))
    return {(x,y):inf for x in pts for y in pts if x<=y}

def slots(D):
    return sorted(x for x,y in D if x==y)

def cut(D,c,u,l,left,right):
    # The two dictionaries identify the retained points on either side of the seam.
    # left[x] and right[x] are the corresponding coordinates before that cut.
    assert D[c,u]>l>=0
    s = {}
    for x,a in left.items():
        for y,b in left.items():
            if x<=y: s[x,y]=D[a,b]
        for y,b in right.items():
            s[x,y]=D[a,b] if a<c else min(l,D[a,u],D[c,b])
    for x,a in right.items():
        for y,b in right.items():
            if x<=y: s[x,y]=D[a,b]
    stats['preparations']+=1
    return s

def crop(a,D,n):
    a = a[:n+1]
    pts = set(range(n+1)) | anchors(a)
    return a,{(x,y):v for (x,y),v in D.items() if x in pts and y in pts}

def cold(a,D):
    n=len(a)-1
    t=a[-1]; c=t.p
    def F(x): return x if x<c else x+n-c
    def f(x):
        if x>=c: return F(x)
        if x<t.pts[0]: return x
        return t.V[t.U.index(x)]
    b=a[:-1]+[v.mapped(f,F(v.root)) for v in a[c:]]
    points=slots(D)
    L={x:x for x in points if x<n}
    R={F(x):x for x in points if x>=c}
    stats['root_cross' if c==t.root else 'ordinary']+=1
    return b,cut(D,c,n,t.d,L,R)

def hot(a,D,price):
    n=len(a)-1
    t=a[-1]; k=t.hot; c=t.q
    s=chain(a,c,k)
    assert a[c:c+k+1]==ladder(s[:-1],c,t.root)
    z=c+k+0.5
    b=a[:-1]+ladder(s,n,t.root)
    d=len(b)-(c+k+1)
    for v in a[c+k+1:]:
        if v.root == t.root:
            assert v.pts[:2]==(s[-2],c) and v.hot==k
            b.append(Line((c,n,len(b)),1,t.root,k+1))
        else:
            assert v.root>=c+k+1
            b.append(v.mapped(lambda x:x+d,v.root+d))
    q=n+k+1+0.5
    L={x:x for x in slots(D) if x<n}
    R={n:c,q:z}
    R.update({x+d:x for x in slots(D) if x>z})
    E=cut(D,c,n,price+1,L,R)
    for j in range(1,k+2):
        # Retain only one inserted point, the first new copy of the auxiliary.
        L={x:x for x in slots(E) if x<q}
        L[n+j]=q
        R={x:x for x in slots(E) if x>=q}
        E=cut(E,q,len(b)-1,price,L,R)
    stats['hot']+=1
    stats['max_ladder']=max(stats['max_ladder'],k+1)
    stats['with_siblings']+=int(c+k+1<n)
    return b,E

def move(a,D,i):
    n=len(a)-1
    if not i or not a[-1].p:
        return crop(a,D,n-1)
    m=max(i-1,1)
    if a[-1].hot>=0:
        price=a[-1].hot+m+6
        for _ in range(m):
            a,D=hot(a,D,price)
    else:
        for _ in range(m): a,D=cold(a,D)
    return crop(a,D,n if i==1 else len(a)-2)

def resolve(a,root,rng,depth):
    # Expand each unresolved marker into a random ordered forest, flattening
    # it to the corresponding score position. A component root is local 0.
    b=[None]; pos=[root]; tm={root:0}
    def tree(s,h,depth):
        if depth<1: return
        for _ in range(1+int(rng.random()<0.17)):
            j=len(b); group=ladder(s,j,0)
            b.extend(group); pos.extend([h]*len(group))
            if rng.random()<0.73: tree(s+[j],h,depth-1)
    for j,v in enumerate(a[1:],1):
        if v.root!=root: continue
        if v.hot<0:
            tm[j]=len(b); b.append(v.mapped(tm.__getitem__,0)); pos.append(j)
        else:
            s=chain(a,v.q,v.hot)
            tree([tm[x] for x in s],j,depth)
    return b,pos

def audit(a,pos,D):
    anc=[{0}]
    use=[set()]
    heads=defaultdict(list)
    bridges=defaultdict(set)
    for i,v in enumerate(a[1:],1):
        assert v.pts[-1]==i and v.p<i
        anc.append(anc[v.q]|{i})
        assert set(v.pts)<=anc[i]
        assert all(v.q in anc[j] for j in range(v.q+1,i))
        assert all(a[y].q==x for x,y in zip(v.U, v.pts[1:v.d+2]))
        assert all(a[y].q==x for x,y in zip(v.V,v.V[1:]))
        assert v.d in {0,1} or v.step>=v.d+1
        use.append(set(v.pts[1:v.d+2])|set(v.V[1:]))
        if v.d:
            s=a[v.p]
            assert s.d in (0,1,v.d)
            if s.d==v.d: assert s.step>=s.d+2
        for j in range(1,v.d):
            z=a[v.V[j]]
            assert z.d==j and z.step>=j+2
        if v.d>=2:
            assert all(v.V[0] not in use[j] for j in range(v.V[1],i))
            heads[v.V[0]].append(i)
        elif v.q and a[v.q].d>=2:
            assert a[v.q].step>=a[v.q].d+2
        assert D[pos[v.p],pos[i]]>v.d
        for j in range(v.d): assert D[pos[v.V[j]],pos[i]]>j
        for U in (v.U,v.V):
            for j in range(1,v.d):
                bridges[j,U[j]].update(U[j+1:])
    for i,v in enumerate(a[1:],1):
        if v.d:
            for j in range(v.p,len(a)):
                if v.p in anc[j]:
                    assert v.pts[0] not in use[j]
        for x in use[i]:
            for j in heads[x]:
                if j not in anc[i]: continue
                assert v.d>=2 and v.step==v.d+1 and v.V[0]==x
                assert all(j not in anc[l] or i in anc[l] for l in range(i,len(a)))
        if i+1<len(a) and v.d:
            for x in bridges[v.d,v.p]:
                if x<i and x in anc[i]:
                    assert D[pos[x],pos[i]]>v.d
                    stats['bridges']+=1
    stats['component_checks']+=1

def check(a,D,ref,rng,forest=True):
    assert [list(v.pts) for v in a[1:]]==ref.rows[1:]
    assert [v.step for v in a[1:]]==ref.rows[0]
    assert set(slots(D))==set(range(len(a)))|anchors(a)
    for v in a[1:]:
        if v.hot<0: continue
        b=v.q; k=v.hot; h=v.pts[-1]; z=b+k+0.5
        assert D[b,z]==D[z,h]==inf
        assert a[b:b+k+1]==ladder(chain(a,b,k)[:-1],b,v.root)
    for root in {t.root for t in a[1:]}:
        b,pos=resolve(a,root,rng,0)
        audit(b,pos,D)
        if forest and any(t.root==root and t.hot>=0 for t in a[1:]):
            b,pos=resolve(a,root,rng,rng.randint(1,4))
            audit(b,pos,D)
            stats['branched_resolutions']+=1
    cols=slots(D)
    if len(cols)>=3:
        for _ in range(10):
            x,y,z=sorted(rng.sample(cols,3))
            assert min(D[x,y],D[y,z])==min(D[x,z],D[y,z])
    stats['states']+=1
    stats['max_rows']=max(stats['max_rows'],len(a)-1)
    stats['marked_states']+=int(any(ref.mask))

def main():
    rng=random.Random(30134)
    def trial(n,ops):
        a=product(n); D=initial(a)
        path=[0,2,1,n if n>1 else 0]
        ref=native.reconstruct_pattern_list(path)[1][-1]
        check(a,D,ref,rng)
        try:
            for i in ops:
                if len(a)==1: break
                if len(a)>75 and i>1:i=0
                path.append(i)
                ref=native._apply_number(ref,i,True)[0]
                a,D=move(a,D,i)
                check(a,D,ref,rng)
                if len(a)>180: break
        except Exception:
            print('Failure on',path,file=sys.stderr)
            raise
    for s in ['000432302000000024','000433300000303','000640024','000132302000000034','0003330021034','000320234','0023011013040']:
        trial(2,map(int,s))
    for _ in range(160):
        n=rng.randint(1,5)
        ops=[0]*(3 if rng.random()<.38 else 0)+rng.choices(range(5),[8,7,6,3,1],k=26)
        trial(n,ops)
    print(json.dumps(dict(stats),indent=2))

if __name__=='__main__':
    main()

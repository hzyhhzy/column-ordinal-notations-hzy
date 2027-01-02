"""Check actual iBLP / actual 1-Y two-band certificates. See 022.md.
Python 3.9+ and node, no installed packages. The random checks are in addition
to verification of the initial certificates, not an infinite descent proof.
"""
import sys, json, subprocess, random
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'tmp/refs/laver-table-results/iblp/code'))
import iblp_original as ib

def pattern(s):
    ns=list(map(int,s))
    ops,ps,_=ib.reconstruct_pattern_list(ns,True)
    assert ns==ops
    return ps[-1]

def chain(a,v,k):
    f=[v]
    for _ in range(k):
        assert v>0
        v=a.rows[v][-2]
        f.append(v)
    return f[::-1]

def face(a,f,g,l):
    # In the certificates every source and target cell is explicit.
    v=g[l]
    pts=a.rows[v]; period=a.rows[0][v-1]
    assert period>1 and pts[:l+2]==f[:l+2] and pts[period:]==g[:l+1],(v,l,pts,period,f,g)
    assert pts[-period-1]==f[l] and pts[-period]==f[l+1]

class Layout:
    def __init__(self,extra=1,cap=1,base=2):
        self.extra,self.cap,self.base=extra,cap,base
    def B(self,h):return 2*h+self.base
    def H(self,h):return self.B(h+1)+self.extra
    def check(self,a,ends,word):
        down,up,root=word
        assert len(down)==len(up)==len(ends)
        F=[]; inert=set()
        for j,(low,high) in enumerate(zip(down,up)):
            n=len(low)
            assert len(high)<=self.cap
            g=chain(a,ends[j],self.H(n)+self.cap)
            assert not F or F[-1][-1]<g[0]
            F.append(g)
            for t,v in enumerate(g[1:],1):
                pts=a.rows[v]; L=a.rows[0][v-1]
                p=pts[-L-1]
                if t<=self.base or t>self.B(n):
                    assert len(pts)-L<=2 or p<F[0][0] or p in inert or (t>1 and p==g[1]),(j,t,v,p,F)
            for t,i in enumerate(low):
                assert 0<=i<j
                for l in (self.B(t)+1,self.B(t+1)):face(a,F[i],g,l)
            for t,i in enumerate(high):
                assert 0<=i<j
                m=len(down[i])
                assert m<n
                b=self.B(m+1)
                face(a,F[i],g[:b]+g[b+2*(n-m):],self.H(m)+t)
            inert.update(g[1:self.base+1]+g[self.B(n+1)+1:])
        return F

    def step(self,a,ends,word,m,stats):
        F=self.check(a,ends,word)
        down,up,root=word
        if not root:
            stats['drop']+=1
            return ib._apply_number(a,0,True)[0],ends[:-1]
        c,t,r=root['column'],root['row'],root['layer']
        stats['upper' if r else 'lower']+=1
        assert r in (0,1)
        x=F[-1][self.H(len(down[-1]))+t if r else self.B(t)+1]
        b=a.clone()
        while len(b.rows)>x+1:b.cut()
        # Native iBLP first appends all raw blocks, then fills the additional rows.
        p=b.rows[-1][-b.rows[0][-1]-1]
        assert p==F[c][self.H(len(down[c]))+t if r else self.B(t)+1]
        add=x-p
        e=ends[:-1]+[v+k*add for k in range(1,m+1) for v in ends[c:-1]]
        canonical=ib._expand_E(b,m,True)[0]
        for _ in range(m):b=ib._copy_full(b)
        b.cut()
        pos=x
        table={}
        while pos<len(b.rows):
            ib._mark_completion(b,pos,table)
            delta=ib._native_completion(b,pos,table)
            if delta:
                stats['insertions']+=delta
                # The original row maps to the first member of its family.
                # Its incoming width and its outgoing padding are distinct.
                e=[i if i<=pos else i+delta for i in e]
            pos+=delta+1
        assert ib._pattern_equal(canonical,b)
        stats['max_rows']=max(stats['max_rows'],len(b.rows)-1)
        stats['copies']+=m
        return b,e

def profiles(y,paths):
    code=r"""
const Y=require('./tmp/refs/1Y-Well-Ordering-Lean/y1/engine.js');
const {y,paths}=JSON.parse(require('fs').readFileSync(0,'utf8'));
const start=y.map(BigInt);
if (Y.checkStandard(start).status!=='standard') throw Error('nonstandard start');
const out=paths.map(path=>{
 let s=start, ans=[];
 for(let i=0;i<=path.length;i++){
   const {layers,root}=Y.build(s);
   if(layers.length>2)throw Error('third band');
   const band=L=>s.map((_,j)=>Array.from({length:L?L.heights[j]:0},(_,k)=>L.parents[k][j]));
   ans.push([band(layers[0]),band(layers[1]),root]);
   if(i===path.length||!s.length) break;
   s=Y.expand(s,path[i]).result;
 }
 return ans
});
process.stdout.write(JSON.stringify(out));
"""
    return json.loads(subprocess.check_output(['node','-e',code],cwd=ROOT,
        input=json.dumps(dict(y=y,paths=paths)),text=True,encoding='utf8'))

def test(path,height,y,layout,ends,reps=40):
    a=pattern(path)
    while len(a.rows)>height+1:a.cut()
    assert len(a.rows)==height+1
    rnd=random.Random(5201)
    paths=[[1]*14,[2,1,1,1,0,2,1,2],[3,0,0,1,1,1,1,2,0,2]]
    paths+=[[rnd.choice([0,0,1,1,1,2,2,3]) for _ in range(10)] for _ in range(reps)]
    words=profiles(y,paths)
    print(path,height,y,layout.check(a,ends,words[0][0]))
    stats=Counter()
    for steps,trace in zip(paths,words):
        d,e=a,ends
        for i,w in enumerate(trace):
            layout.check(d,e,w)
            if i+1>=len(trace) or len(d.rows)>450: break
            d,e=layout.step(d,e,w,steps[i],stats)
    print(dict(sorted(stats.items())))

if __name__=='__main__':
    test("02231111134",67,[1,3,8],Layout(),[19,40,67])
    test("022411111111134",95,[1,3,9],Layout(1,2),[27,57,95])
